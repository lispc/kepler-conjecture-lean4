# DELIVERY — tmkernel-w1（TM 内核检查器：div2/loa 规则 + 精度标定）

日期：2026-11-14。车道 `tmkernel-w1`。基线 HEAD `13394692`（patch 在 `98414950e` 上
`git apply --check` + `git apply` 亦 PASS）。主仓 tracked **零改动**。
授权：用户令「把 kernel 检查器补齐（div2/loa 规则 + 精度）」；certtm/`bb_arb` 未重跑（本单无需）；
TM3 量产 / Mono\* / D 层未碰。

## 0. 结论（TL;DR）

1. **div2/loa 规则已补齐，sound，标准三公理**：新模块
   `lean/Kepler/Interval/CertTMDiv2.lean`（**813 行，纯新增**）提供 opt-in
   `checkPosTMHullD` / `evalTMHullD3C` + 完整 soundness（`checkPosTMHullD_sound`），
   既有 `checkPosTMHullC` / `evalTMHullD2C` **逐字节未动**。
2. **BIEFJHU 回归 PASS**：`C1965189142aHullT1.lean`（14 条 `decide +kernel`）重编 rc=0/err0，300 s。
3. **叶 0 的 div 失败不存在**：C（旧）与 D（新）镜像在叶 0 上**逐位相同**（loBound
   −0.02393747527508621106、43/79 triple、`salv=0`）。⇒ pilot 的「锁 1」在本叶不成立：
   Lean 的逐节点区间回落已经覆盖 `221@225t` 那个 div。div2 通道本身是活的
   （§3 的镜像可达性实验 `salv=1`），但**本叶不需要它**。
4. **精度：atan rung 不是根级旋钮**（实测推翻 pilot）。N=128→256：叶 0 loBound 前 22 位相同
   （−0.02393747527508621106…），S6 切片只 +4.2%（0.7334→0.7645）。叶 0 的缺口是
   **外层抵消**（单 atn2 项 1.119、S6 项 0.733，真值 ~1.1/~13），需要项级绝对误差收紧，不是更多 Taylor 项。
5. **勘误（用 pilot 自己的日志重算）**：叶 0 的 loBound 是 **−0.0239**（不是 −2^186）；
   S6 切片 N=128 的 loBound 是 **0.7334**（不是 1.4e−48）；「rung 抬 47 个数量级」不成立。

## 1. 规则设计（逐条对表 C 侧 `tm_div2_salvage`）

C 侧：TM 槽携带 `loa ≤ |g(x)|`（`bb_arb.c:743`），注入于 `push_var`/`push_const`/`sqrt`/`abs`
（`:1535-1555`、`:1995-2030`、`:2075-2085`），`neg` 保持、`ite` hull 取 min，其余 op 置 0；
消费于 `tm_div2_salvage`（`:1228-1305`）：`M := 1/loa`，要求 `loa ≠ 0`。

Lean 落点（全部新模块内）：

| 件 | 角色 |
|---|---|
| `DInterval.loaLower` + `loaLower_le_abs` | `I.mem x → loaLower I ≤ |x|`；覆盖 const/var/abs/fallback 四种注入 |
| `LowerAbs box l f` | `loa` 契约（`∀ρ∈box, l ≤ |f ρ|`）+ 点态 `congr` |
| `TaylorM.sqrtL` + `valid_sqrtL` | sqrt 注入：`loa := Jc.lo`（`Jc = sqrtRel c p.sc`，`c = fB.lo − W`，即 sqrt 成功门本身）；模型分量 = `M.sqrt p` 逐字 |
| `valid_div2` | 消费：`Mf.mul (Mg.invCore loa p)`，**直接复用** `valid_invCore`（其 `c` 就是任意认证下界） |
| `divNode` + `divNode_sound` | 单 div 节点三通道：`inv` → `invCore loa` → 区间回落；每条 arm 的 Valid/LowerAbs/y/w 全证 |
| `evalTMHullD3C` + `evalTMHullD3C_sound` | 全表达式求值器（逐节点 loa）+ 归纳 soundness |
| `checkPosTMHullD` + `checkPosTMHullD_sound` | opt-in 判定器 + 主定理 |
| `evalTMHullFill2D` / `tmHullLeafProbeD` | 证书生产镜面（triple 列表 + `salv` 计数；含 `Nat.sqrt`，仅 compiled-run） |

**证书格式零改动**：`TMParams`/`IExpr` 不变；div2 只读已有的 `sqrtCerts`/`invCerts`/`transCerts`
（`p.sc` 就是 sqrt 规则已消费的 mantissa）。emitter 不需要改。

## 2. 净行数与公理面

- 新增 **813 行**（0 删除、0 修改既有文件）；核心 checker+soundness ≈ 460 行，其余为模块头/镜面/冒烟（含两条 `decide +kernel` 内核重放测试）。
- `#print axioms`（`logs/certtmdiv2_compile.log`）：

```
loaLower_le_abs / valid_sqrtL / valid_div2 / divNode_sound /
evalTMHullD3C_sound / checkPosTMHullD_sound
  = [propext, Classical.choice, Quot.sound]      （全部标准三）
exDiv2_fires / exDiv2_fires_kernel / exDiv2_agrees_no_div_kernel = [propext, Quot.sound]
```

零 `sorry`/`axiom`/`admit`/`native_decide`（grep 核查，见 Evidence §E9）。

## 3. 叶 0 / 657 结果与 div2 作用面（实测）

| 件 | 结果 |
|---|---|
| 叶 0 C 镜像（`checkPosTMHullC`） | NEG，loBound **−0.02393747527508621106**，43/79 triple，463.3 s，5.51 GB |
| 叶 0 D 镜像（`checkPosTMHullD`） | **与 C 逐位相同**，`salv=0`，472.2 s，5.51 GB |
| 叶 657 D 镜像（`checkPosTMHullD`） | NEG，loBound **−0.01891693053906524711974**，43/79 triple，`salv=0`；mantissa/指数与 pilot C 日志逐位相同，470.9 s，5.51 GB |
| 叶 0 N=256（C） | NEG，**同一 loBound（前 22 位）**，3.3 s（早退） |
| 叶 0 N=256（D） | FAIL（求值 none，3.3 s；归因未完成，见 §6） |
| 镜像 div2 可达性（合成） | C `none` / D `some(..., salv=1)` —— 通道与计数器均活 |
| S6 切片（leaf 657） | N=128 PASS 0.7334；N=256 PASS 0.7645 |
| atn2 切片 S225（leaf 0，`ip 221` 所在子式） | C=D PASS 1.1190 |

读法：**接受了 C 侧 `--tm-div2` 的证书在 Lean 侧本来就能吃**（区间回落兜底），
本单补的 div2 规则是为"区间回落不可用 / 需要斜率结构"的盒准备的（E7 形态），
并在本盒**不触发**。pilot 的锁 1 归因应予勘误。

## 4. 精度表

见 `CALIB.md`（§1 勘误、§2 叶 0 C/D、§3 切片、§4 N=256 直接检验、§5 可达性）。
要点：叶 0 缺口 **+0.024 绝对值**；rung 翻倍对根级无影响（<1e−20）；S6 项 +0.031/翻倍
且 wall +44%；主因是外层抵消，不是 rung。

## 5. 交付物（全部在快照 `~/c17_backup/lane_snapshots/tmkernel-w1/`）

`patch.diff`（纯新增 813 行，`a/lean…b/lean…`，前向 apply-check PASS；前向验证后临时 worktree 已删）、
`RECON.md`、`CALIB.md`、`DELIVERY.md`、`Evidence.md`、`STATUS.md`、`b/`（基线 `CertTM.lean.orig`、
成品 `CertTMDiv2.final.lean`、探针/切片驱动与源）、`scripts/`（`tk_probeD.py` + 三个 runner）、
`logs/`（编译、BIEFJHU、C/D/N256 镜像、切片、可达性）。

## 6. 残余精确清单（交编排者）

1. **div2 在 TSKAJXY 盒不触发**：54 个 C 侧 div2 事件分布在全树 13,023 次尝试中，叶 0/657 都不是
   失败盒；要演示"某叶 div 失败消失"需要先定位那 3 个盒（C 侧无 per-box 输出的工具，
   需给 `bb_arb` 加打印或逐叶扫描，成本 ~8 min/叶）。本单改以**规则级 + 镜像级**证据替代
   （`exDiv2_fires`、`exDiv2_fallback_fails`、`salv=1` 可达性）。
2. **N=256 的 D 镜像 FAIL 未归因**：C 在 N=256 正常（NEG，同 loBound），D 在早期节点返回 none。
   最可能是某 div2 触发的较肥模型改变了后续 `sqrt`/`trans` 的可求值性；`salv` 计数随 `none`
   丢失（探针设计缺陷）。修法：给镜面加 out-param 计数或返回 `Except`。~0.5 h。
3. **div2 模型可能比区间回落更肥**（`W²/c³` 在 `W ≫ loa` 时；E7 例 loBound 仍为负）。
   建议后续加**逐节点择优**（两个候选模型都有效，取 `loBound` 大者，sound，成本近零）。
4. **精度（叶级 PASS）未达成**：叶 0 差 0.024。可行方向按性价比：
   (a) `mul` err 的 Schwarz/Hessian 收紧（需 Lean 侧新数学，~数天）；
   (b) guard 定号叶证书切分（`--gsplit2` 型，需 emitter + 树切分，~1-2 天）；
   (c) 子表达式共享（`LExpr` 已有基础设施，降节点/误差）；
   (d) 逐节点择优（见 3）。
5. **内核级 `decide` 未跑全叶**：叶 0 的 19,614 节点全量 `decide +kernel` 未测（成本 ≥ 镜像 1–2×，
   即 ~8–16 min/叶；本单时间窗内未跑）。新 checker 的判定与镜像同构（镜面 = 定义级镜像）。

## 7. 纪律核查

- 主仓 tracked 零改动（`git status --porcelain` 空；worktree 内新文件 + 未跟踪 Base/探针）。
- 零新增 `axiom`/`admit`/`native_decide`/`sorry`；既有 checker/证书语义字节不变（只新增模块）。
- 未 commit/push；未跑 `lake build`/`auto_gate`/地图/root；未碰 Text/Close/Assembly。
- 并发：全程单 lean（`pgrep -x lean` ≤1；与 ht4nn-probe-w1 互等），`nice -n 19`；
  后台脚本带 PPID 自检；无 orphan；pressure 全程 1。
- 数字口径：全部带日志出处；pilot 三处数字已重算勘误（`CALIB.md` §1）。
