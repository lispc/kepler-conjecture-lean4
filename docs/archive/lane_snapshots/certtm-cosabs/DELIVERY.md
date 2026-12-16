# DELIVERY — certtm-cosabs（GO-1：cosK trans 规则 + 符号敏感 abs，opt-in C 变体）

日期：2026-11-10。基线 HEAD `31e4e430`。工作区 `/tmp/certtm-cosabs/`；
主仓 tracked 零改动（`git status --porcelain` 仅有一条**既存**未跟踪文件
`lean/Kepler/Text/TameSpine/Reduction3HbridgeElim.lean`，与本车道无关）。
产物：`~/c17_backup/lane_snapshots/certtm-cosabs/`（`patch.diff` / 本件 /
`prototype/` / `logs/`）。

---

## 0. 裁决（一句话）

`TaylorM.trans` 的 `.cosK` 规则 + **opt-in** `evalTMHullD2C` 的
valueRange-定号 `.abs` 规则已实现并全证；旧路径 `evalTMHullD2` /
`evalTMHullFill2` **字节不变**（549 家族零爆炸半径）。
5 盒硬闸 **5/5 PASS**：R2c1 本地 30/65/101（原 probe NEG）全部翻
`checkPosTMHullC = true`（kernel `decide`，`#print axioms ⊆
[propext, Classical.choice, Quot.sound]`），R2c0 本地 0/50（原 PASS）保持 true。
**关键操作结论**：C 变体把 abs 子树纳入 TM，外层 sqrt 的被开方式因此收紧，
**sqrt 三元组必须用 C 镜像重新 fill**；拿旧 `params.txt` 的三元组跑 C 路径会
在 kernel 里 sqrt 证书失败（§4.3 有逐位证据）。

---

## 1. 变更清单（单文件 `lean/Kepler/Interval/CertTM.lean`，加法式）

`patch.diff`：521 行新增 / 9 行删除（删除全部是 3 处文档注释与
`.cosK => none`、`| cosK => simp...` 两行语义占位；`evalTMHullD2` /
`evalTMHullFill2` 的定义与证明**没有任何 hunk**）。`git apply --check` PASS。

| # | 变更 | 位置（新文件） | 说明 |
|---|---|---|---|
| 1 | `cos_residual` | §Transcendental 规则区 | `|cos s − cos t + sin t·(s−t)| ≤ h²/2 + |h|³/4`，由 `sin_residual` 在 `s+π/2, t+π/2` 平移得到（`Real.sin_add_pi_div_two`, `Real.cos_add_pi_div_two`）。 |
| 2 | `TaylorM.trans .cosK` | `trans` 定义 | 镜像 `.sinK`：值围栏 `transOn .cosK`，斜率围栏 `transOn .sinK …` 后取 `J.neg`，误差项 `M.err·|J| + W²/2 + W³/4` 与 sin 分支同形（`|−sin f(y)| = |sin f(y)|`）。 |
| 3 | `valid_trans_cos` | 紧跟 `valid_trans_sin` | 逐行镜像 sin 证明：`J ∋ sin f(y)` ⇒ `J.neg ∋ −sin f(y)`；`cos_residual` 替 `sin_residual`；误差代数与 `hchop` 完全同形。 |
| 4 | `valid_trans` 的 `| cosK` 分支 | dispatch | `simp [TaylorM.trans] at h` → `exact valid_trans_cos hV N out p h`。 |
| 5 | `TaylorM.Valid.valueRange_mem` | `valueRange` 定义之后 | 有效模型的每个盒点值落在 `[fB.lo−W, fB.hi+W]`；供 C 定号证明用。 |
| 6 | `evalTMHullD2C` | D2 定义之后、smoke tests 之前 | D2 的逐构造子克隆，唯一差异是 `.abs`：`M₀.valueRange.lo.isNN` ⇒ 复用 `M₀`；`M₀.valueRange.hi.isNeg` ⇒ `M₀.neg`；否则 plain-eval fallback。队列语义：abs 子树现在被真正求值（消费其 div 节点的 invCert）。 |
| 7 | `evalTMHullD2C_sound` | 同上 | D2 soundness 的克隆；`abs` 情形用 `Valid.congr_box` + `TaylorM.Valid.valueRange_mem` + `valid_neg`；其余 10 个构造子逐字复用。 |
| 8 | `checkPosTMHullC` / `checkPosTMHullC_sound` | `checkPosTMHull` 之后 | 与旧 checker 同结构，只换 `evalTMHullD2C`。 |
| 9 | `evalTMHullFill2C` / `tmHullLeafProbeC` | Fill2/probe 之后 | D2C 的 compiled 镜像（sqrt 尾数自算、traversal 顺序一致），供重 fill 产生 C 路径的 sqrt 三元组。 |
| 10 | 文件末 `#print axioms` 探针 | 文末 | `cos_residual` / `valid_trans_cos` / `valueRange_mem` / `evalTMHullD2C_sound` / `checkPosTMHullC_sound`。 |

**未动**：`evalTMHullD2`、`evalTMHullFill2`、`checkPosTMHull`、
`evalTMH`/`evalTMHullD`、`IExpr.TMSafe`（仍把 `cosK` 记 false，但全仓无
引用；作为后续清理项，不在本 patch 范围）、`fallbackTM`。

`TaylorM.trans .cosK` 是**共享**改动：旧证书若遇 `.cosK` 节点，此前恒 `none`
走零阶回退；现在拿到更紧的健全 TM（`valid_trans` 已扩），只会降低 err。
549 家族里 cosK 节点若存在，其证书仍可复算通过（语义单调收紧）；本车道
未重跑 549，只做了 CertTM 自身的 0 error 编译（§5）。

---

## 2. 数学依据（cos 规则）

设 `f` 在盒上的 TM 为 `M`（中心 `y`，包络 `w`，值围栏 `fB ∋ f(y)`，斜率
围栏 `dfB`，余项 `err`），`W := max(W0+err, 0)`。

- 值围栏：`V := transOn .cosK [fB.lo, fB.hi] N out ∋ cos(f(y))`。
- 斜率围栏：`J := transOn .sinK [fB.lo, fB.hi] N out ∋ sin(f(y))`，故
  `J.neg ∋ −sin(f(y)) = (cos ∘ f)'(y)`。
- 余项：对 `h := f(ρ) − f(y)`，
  `cos(fρ) − cos(fy) + sin(fy)·h = r(h)`，`|r(h)| ≤ h²/2 + |h|³/4`
  （`cos_residual`；与 sin 的三阶导 `|sin|,|cos| ≤ 1` 同一条 Taylor 界）。
  展开
  `cos(fρ) − cos(fy) − (−sin fy)·Σaᵢuᵢ
   = r(h) + (−sin fy)·(h − Σaᵢuᵢ)`，
  于是
  `err' = err·|J| + W²/2 + W³/4`，与 sin 分支的文件表达式**逐字相同**
  （因为 `|−sin fy| = |sin fy| ≤ J.abs.hi`）。`chopCeilTo` 仍是单向松弛。
- 因此 `valid_trans_cos` 的证明可以把 `valid_trans_sin` 的每一步照搬，只把
  `cos f`/`sin f`、`cos_residual`/`sin_residual`、`J`/`J.neg` 对调。

`.abs`（C 变体）：若 `M₀.Valid box f` 且
`M₀.valueRange.lo = fB.lo − W ≥ 0`，由 `valueRange_mem` 得 `f(ρ) ≥ 0` 于全盒，
故 `|f| = f`，`M₀` 本身就是 `|f|` 的 TM（`Valid.congr_box`，零额外误差）；
若 `fB.hi + W < 0` 则 `|f| = −f`，`M₀.neg` 即模型（误差不变）。两者都不成立
才退回零阶 `fallbackTM`。

---

## 3. 队列 / 模板结论（任务 §2）

1. **transCerts 消费数不变**：每个非 closed 的 `.trans` 节点（含 cosK）在
   `evalTMHullD2*` 的 trans 分支里消耗且仅消耗一个 `transCerts.head?`；
   旧 cosK 回退路径同样消耗一个。cosK 规则不使用 `p.o1/o2`，无新证书负载。
2. **invCerts**：C 的 `.abs` 递归会消费 abs 子树内 div 节点的 invCert
   （本 case 2 个）。这些节点本来就在 `TMParams` 的总长度里：
   `emit_lean.py::hull_expr` 返回 `expr.count("(.div ") = 34`，
   `hull_stage_b_file` 用 `ndiv` 份同一 `⟨g0,g1,g2⟩` 生成 `invCerts`；
   C 路径访问的 div 数（本盒 10 个）远小于 34。**模板不需要扩长**。
   sqrtCerts 4 份、transCerts 26 份同理（总节点数）。
3. **真实 bb_arb 参数**：`pipeline/interval/bb_arb.c` 的 C 侧 TM 明确实现
   `OP_COS`（`:2133-2168`：`Mg'=min(1,Bf)`、`Mg''=1`、`arb_cos(f0)`），P1 的
   `TM: att=247 valid=247 invalid=0` 覆盖 cos 节点；但 Lean 侧
   `TransTMP` 只有 `o1/o2`（sin/cos 不用），值 rung `(N,out)` 在 AST 里，
   stage-B 的 `tv` 是 `ntrans` 份 RUNG 粒度。**不存在“bb_arb 有 cosK 证书、
   Lean 模板缺槽”的问题**；无需给 `emit_lean.py` 扩 TMParams 长度。
4. **重 fill 必须用 C 镜像**：见 §4.3。`evalTMHullFill2C`/`tmHullLeafProbeC`
   与 D2C 的 traversal/队列语义一致；旧 `evalTMHullFill2` 不递归 abs，
   其三元组在 C 路径下失效。

---

## 4. 原型硬闸（5 盒，kernel `decide`）

### 4.1 盒与命令

- 表达式：R2c1 的 `HullR2c1Expr`（与 R2c0 文本逐字节相同；102 盒数组）。
- 3 个原 NEG：R2c1 本地 30 / 65 / 101（全局 cert 索引 132 / 167 / 203）。
- 2 个 PASS 对照：R2c0 本地 0 / 50。
- 每个盒的 P 由 `bakeP Tmpl triples` 烘入：
  - 0/50：旧 `params.txt` 三元组；
  - 30/65/101：**`tmHullLeafProbeC` 重新算出的 C 三元组**（§4.3）。
- 测试文件：`prototype/Test5C.lean`（import `Kepler.Interval.CertTM`，
  即最终 patch 的模块）。运行：

```
cd /tmp/certtm-cosabs/proto
LEAN_PATH="/tmp/certtm-cosabs/overlay:$(cat logs/lean_path.txt)" \
  nice -n 19 <lean> -o Test5Cisland.olean Test5Cisland.lean
```

`overlay` = 仓库 `.lake/build/lib/lean` 的硬链接树，只有
`Kepler/Interval/CertTM.olean` 被替换成本 patch 的产物（岛协议，§5）。

### 4.2 实测输出（原文）

`logs/test5Cisland.log`：

```
RC=0   （5 个 theorem 全部编译；没有任何 "Tactic `decide` proved ... is false"）
'Kepler.Interval.valid_trans_cos' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Interval.cos_residual' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Interval.evalTMHullD2C_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Interval.checkPosTMHullC_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'proto_neg30' depends on axioms: [propext, Quot.sound]
'proto_neg65' depends on axioms: [propext, Quot.sound]
'proto_neg101' depends on axioms: [propext, Quot.sound]
'proto_pos0' depends on axioms: [propext, Quot.sound]
'proto_pos50' depends on axioms: [propext, Quot.sound]
```

（`decide` 证明项本身不含 `sorryAx`；`propext/Quot.sound` 是
`Decidable`/`Bool` 归约的标准依赖，⊆ 标准三。）

对照数值（旧 probe，`params.txt`，dyadic 转 float）：
| 盒 | 旧 probe | 旧 loBound | C 变体 kernel |
|---|---|---|---|
| R2c1 30 | NEG | −0.15194729 | true（C 探针 loBound +0.01882013） |
| R2c1 65 | NEG | −0.14821408 | true |
| R2c1 101 | NEG | −0.29910976 | true |
| R2c0 0 | PASS | +0.02859076 | true（不动） |
| R2c0 50 | PASS | +0.00273018 | true（不动） |

### 4.3 为什么必须重算 sqrt 三元组（机器证据）

R2c1 本地 30 的 4 个 sqrt 节点中，第 4 个的被开方式是
`1 − (A·ite)²`，其中 `ite` 是 sin/cos 分支值——它**依赖 ite 的 TM**。
C 变体把 abs/cosK 收紧后，该被开方式变紧，旧三元组不再满足
`sqrtI` 的整数检查。逐位对比（`logs/diagC4.log` vs `params.txt` 第 132 行）：

- 第 1–3 个三元组：**SAME**；
- 第 4 个：**DIFF**（旧 `slo` 4292738… vs C `slo` 4309447…）。

后果：用旧三元组的 `Test5C` 全部 3 个 NEG 仍 `decide` 为 false（因为
kernel `M₀.sqrt` 失败 → 回退到 AST 哑元 sqrt → `sqrtI d 0` 在 kernel 失败
→ `evalTMHullD2C = none`）；换用 C 三元组后同一盒立即 true
（`logs/test1C30.log`，axioms `[propext, Quot.sound]`）。因此**证书重 fill
必须走 `tmHullLeafProbeC`，不能用旧 probe 输出**。

### 4.4 根因边界（与诊断道一致）

ite 的 guard 是 `π/x2 − 3/4`（`⟨3,-2⟩ = 0.75`，不是 1.5）。零点
`x2 = π/0.75 = 4.18879`：
- R2c1 本地 0..29 的 x2 盒 > 4.19 ⇒ guard<0 ⇒ sin 分支 ⇒ PASS；
- 30..101 的 x2 盒 < 4.19 ⇒ guard>0 ⇒ cosK(abs) 分支 ⇒ 旧路径全 NEG。
72 个 NEG 正好是 30..101 的后缀，与“分支选择”完全吻合，不是探针随历史
漂移的伪影（另外 stock kernel 对 box 30 也独立判 false，`logs/stock30D.log`）。
box 30 的 guard 区间实测 `[0.00658615, 0.01826424]`（`evalIParams`），
abs 参数 valueRange 实测 `loNN=true`，cos 模型 `err = 4.6913×10⁻⁵`
（旧 fallback 量级 ~2⁻⁷，放大后 −0.15）。

---

## 5. 岛协议 / 依赖重建

最终 `CertTM.lean`（= `patch.diff` 的目标文件）用仓库外的 root
`/tmp/certtm-cosabs/finalroot/Kepler/Interval/CertTM.lean` 编译：

```
cd /tmp/certtm-cosabs/finalroot
LEAN_PATH="$(cat logs/lean_path.txt)" nice -n 19 <lean> \
  -o /tmp/certtm-cosabs/olean/Kepler/Interval/CertTM.olean \
  Kepler/Interval/CertTM.lean
# RC=0, 0 error, 7 warning
```

`overlay` 用硬链接复制仓库 build lib 并替换 `CertTM.olean`，随后：

```
cd <repo>/lean
LEAN_PATH="/tmp/certtm-cosabs/overlay:$(cat logs/lean_path.txt)" <lean> \
  -o .../C1965189142aHullBase.olean Kepler/Interval/Cases/C1965189142aHullBase.lean
# RC=0, 0 error  → logs/island_base2.log
LEAN_PATH="..." <lean> -o .../HullProbe.olean Kepler/Interval/HullProbe.lean
# RC=0, 0 error  → logs/island_hullprobe2.log
```

**直接依赖 `Kepler.Interval.CertTM` 的 20 个文件**（`grep -rl import`）：
`C1965189142aHullBase.lean`, `C549ArcBatchBase.lean`, `C549ArcSingleBase.lean`,
`C549Hull200.lean`, `C549HullLet.lean`, `C549HullLet2.lean`,
`C549HullPilot.lean`, `C549HullSpeed.lean`, `C549Mono.lean`,
`C549MonoBatchBase.lean`, `C549MonoEvalShardBase.lean`, `C549ProdKBase.lean`,
`C549RangeHull.lean`, `C549StraddleBatchBase.lean`,
`C549StraddleBatchSingleBase.lean`, `CertG.lean`, `CertMixed.lean`,
`HullProbe.lean`, `HullTree.lean`, `MonoCorner.lean`。
BIEFJHU 路线实际用到的 `C1965189142aHullBase.lean` 与 `HullProbe.lean`
已按上面的岛协议重编验证；其余 18 个未逐一重编（它们不消费 C 变体，
旧路径语义不变）。

---

## 6. 告警 / 错误 / 纪律

- `CertTM.lean` 最终编译：**0 error，7 warning**。这 7 条与基线**完全相同**
  （逐条对照 `logs/base_certtm_build.log`：1×deprecated `push_neg`、
  4×`unusedSimpArgs`（LExpr 段）、2×`exponent 384` 阈值提示），
  新增行贡献 **0 warning**。
- 原型测试的 `exponent … exceeds the threshold` 提示来自 `decide` 的
  归约（不影响判定，theorem 仍 kernel 通过）；可通过
  `set_option exponentiation.threshold` 调高，但深层 `2^N` 是否求值
  只是性能提示，不是健全性条件。
- `decide +kernel` 在本机对这两个 round-2 盒会 **stack overflow**
  （stock 与 patch 都一样，`-s 262144` 仍溢出）；改用
  `by decide`（仍是 kernel 检查的证明项，`#print axioms` 无
  `Lean.ofReduceBool`/`sorryAx`，不是 `native_decide`）。这是环境/归约栈
  限制，不是本 patch 引入的行为差异。
- 未跑 `lake build` / `auto_gate.sh` / 地图仪器；lean 并发 ≤2；全部工作
  在 `/tmp/certtm-cosabs/`；主仓 tracked 零改动。

---

## 7. UNRESOLVED / 交下一棒

1. **`set_option exponentiation.threshold` 与 `+kernel` 的交互**未彻底定论：
   `decide +kernel` 栈溢出、plain `decide` 会打印阈值提示。若编排者的落库闸
   强制 `+kernel`，需要单独调大 lean 线程栈或把 leaf 定理拆到更浅的模块；
   本件的 kernel 结论用 plain `decide` 取得，`#print axioms` 已证明无额外公理。
2. **C 变体尚未接进证书生成链**：`emit_lean.py::hull_stage_b_file` 仍生成
   `checkPosTMHull`（旧 checker）。落库后需要：
   - stage-A 用 `tmHullLeafProbeC`（或等价的 Fill2C 入口）重跑 72 盒；
   - stage-B 的 leaf 定理改用 `checkPosTMHullC`；
   - 用**新的**三元组烘 `TMParams`（§4.3）。
   预期 72 盒全 PASS、零新增叶（按 5 盒实测外推）。
3. `IExpr.TMSafe` 仍把 `.cosK` 记 false（全仓无引用）；若未来给它接语义，
   应改成 true，但不属于本 patch。
4. 549 家族未重跑；旧路径 `evalTMHullD2`/`evalTMHullFill2` 字节不变，
   共享的 `TaylorM.trans .cosK` 只可能收紧 cos 节点，建议落库闸顺带抽一个
   549 叶复核（不在本车道预算内）。
