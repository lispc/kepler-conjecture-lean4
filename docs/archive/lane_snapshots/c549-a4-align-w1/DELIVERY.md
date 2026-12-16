# DELIVERY — `c549-a4-align-w1`（C549 G5 前置 A4-align：`sRoot.f` ↔ `F549`；零落库）

日期：2026-11-30。车道在 `/tmp/c549-a4-align-w1/` 工作；交付快照
`~/c17_backup/lane_snapshots/c549-a4-align-w1/`。**主仓 tracked 零改动、不落库。**
判词对象限定：**当前 Lean 4.36.0 + Mathlib `fc4f59e577fe` + 默认 `maxRecDepth` +
当前 93 节点证书 `C549NLI1125.c549Cert`**。

## 0. 判词总表

| 件 | 判词 | rc | 证据 |
|---|---|---:|---|
| **第一闸** `F549cert_eq_F549 : F549cert = F549` | **GO**（第 1 轮即过） | 0 | 195 行；`[propext, Classical.choice, Quot.sound]`；`logs/Gate1_C549F549_r2.*` |
| **第二闸** FoldP 形 `sRoot_f_eq_F549cert : ∀ x, (sRoot … sStepC).f x = F549cert x` | **GO**（生成链第 3 轮过；失败轮均为局部定型错误） | 0 | kit 464 行 + 生成 739 行；`[propext, Classical.choice, Quot.sound]`；`logs/Gate2_C549AlignP_r3.*` |
| **合成** `sRoot_f_eq_F549 : ∀ x, (sRoot … sStepC).f x = F549 x` | **GO** | 0 | `[propext, Classical.choice, Quot.sound]` |
| 独立审计探针（只 import 产物 + `#check`/`#print axioms`） | **GO** | 0 | `logs/GateAudit.*`；`GATE.md` §1 |

三定理公理集逐字见 `GATE.md` §1；**0 error / 0 sorryAx / 默认深度 / 无
`axiom`/`sorry`/`admit`/`native_decide`**（`GATE.md` §3）。

**一句话**：A4-align 拆分路线按探针建议执行——先把证书 DAG 根函数写成 93 步函数链
`f0..f92`（`F549cert := f92`），用纯代数桥把它归到 `F549`（第一闸），再用 6D
positional fold（`FoldP` + 93 条 `rfl` 步引理 + `sRoot_f_eqP`）把语义根
`(sRoot c549Cert ctxC sStepC).f` 钉到 `F549cert`（第二闸），最后合成。全程 4.36
单文件岛、默认 `maxRecDepth`、零落库。

## 1. 路线与关键事实

### 1.1 证书 DAG（只读输入）

- `C549NLI1125.c549Cert`：93 节点；tag 直方图
  `{2:33, 4:25, 3:18, 1:7, 0:5, 5:2, 6:1, 7:1, 10:1}`（add/mul/sub/coord/const/inv/sqrt/pi-literal/atan；
  **无 matan tag 8/9**）。
- 根 = `0 - ((pi * 2⁻¹ + atan(arg)) + 1 * (0 - 1893/1000))`。
- 语义根：`sStepC prev nd = if nd.op = 7 then some piSJet else stdStep c549Cert ctxC prev nd`；
  `piSJet.f = fun _ => Real.pi`。
- 目标陈述函数（`C549F549.lean` 定义）：
  `dihAtn x = pi/2 + atan((-deltaX4 x)/sqrt(4*x0*deltaX))`，`F549 x = 1893/1000 - dihAtn x`。

### 1.2 代数事实（生成期符号验证，`gen/verify_poly.py`，rc=0）

- DAG `atan` 分子子树（节点 31）= `deltaX4 (x 0) … (x 5)`；
- DAG `sqrt` 被开方子树（节点 80）= `deltaX (x 0) … (x 5)`。

两条都是精确有理系数多项式恒等（`Fraction` 展开比对），是 gate-1 两个 `ring` 的依据。

### 1.3 三个机械差异（gate-1 桥的全部内容）

1. 取负是 `0 - X`（sub tag），不是 `-(X)`；
2. `1 * Y` 保留；
3. 常数为 `((n : ℚ)/d : ℚ) : ℝ`（QR 通道），不是实数字面量。

桥证明 = `funext x` + 常量通道 `norm_num` + 两个多项式 `ring`（`h31`/`h80`）+
`f82`/`f4`/`f90` 的逐节点改写 + `atan` 参数 `(0-d4)*s⁻¹ = (-(d4))/s` 归一 +
末尾外层 `ring`。全部在默认深度下。

## 2. 6D positional fold（第二闸）

### 2.1 手写 kit：`C549W1/AlignKit6.lean`（464 行）

2D 模板（`Wt0W/AlignKit2.lean` + `Wt0W/AlignKit.lean`）的 `Fin 6` 移植：

- `idxAt`（`nthOptG`，尾递归）/`idxAt_map`/`idxAt_eq_idxGetG`；
- `PNode6`（`src : NNode 6`, `pa`, `pb`）与 `opIdx`（tag 7 用 `a-1`）；
- `posOk`/`posOkB`/`posOk_of_posOkB`；
- `FoldP`/`FoldP_match`/`FoldP_cons`/`FoldP_step`；
- `fStepStd`（tags 0–6 **和 10** 的 `stdStep.f` 镜像；6D `stdStep` 原生带 tag 10，
  故不再需要 2D 的 tag-8 专用引理）；
- `stdStep_f`（逐 tag 的语义一致，含 tag 7/8/9/≥11 的 `none` 分支）；
- `fStepPStd` + `fStepPStd_eq_fStepStd`（literal 位置下与 `fStepStd` 相等）；
- `fStepPStd_f`（组合），`fold_map_fP`，`sRoot_f_eqP`（`checkNLI6` + 6D `fold_sound`）。

### 2.2 生成：`C549W1/C549AlignP.lean`（739 行，144 KB）

生成器 `gen/gen_c549_align.py`（整文件重发；重跑逐字节相同）：

- `pn0..pn92`：节点 + 字面位置 `pa = k-1-opIdx`、`pb = k-1-b`（Nat 截断减法）；
- `sp0..sp93`：后缀表；`hstp0..hstp92 : fStepP [f_{k-1},…,f0] pn_k = some f_k := rfl`；
- `g0..g91 : FoldP_step`；`hfoldP` 用平衡 `Eq.trans` 树（92 条）合成；
- `fList`/`fTail`/`hfoldP92`；
- `hposB := by decide +kernel`（kernel decide）；`hsrc := by rfl`（93 元素映射）；
- `hpre` 从 `c549Check` 的 `List.all` 分量 + `hsrc` 反推；
- `fStepP`（tag 7 → `fun _ => Real.pi`，否则 `fStepPStd`）与 `hfP`（tag 7 直取
  `piSJet`；tags 0–6/10 走 `fStepPStd_f`）；
- `sRoot_f_eq_F549cert`（G0 同款 `generalize h : sStepC = s` 换变量避免
  `SJet.f (sRoot … sStepC)` 的 elaborator whnf 墙；`hstepC`/`hfP` 沿 `h` 运输）；
- `sRoot_f_eq_F549`（`Eq.trans` + `congrFun F549cert_eq_F549`）；
- 尾部三条 `#print axioms`。

### 2.3 规模

| 件 | 行 | 说明 |
|---|---:|---|
| `AlignKit6.lean`（手写） | 464 | 估计 330–450；略超（+14），**< 500 止损线** |
| `C549F549.lean`（f 链生成 93 行 + 手写桥） | 195 | 第一闸上限 300 |
| `C549AlignP.lean`（生成） | 739 | 估计 1,300–1,700（按 2D 的 14.9 行/节点外推，假设换行排版）；实际为密排大行（最长 951 字符），信息量对应 93 节点 |
| 合计 | **1,398** | 估计 1,600–2,350 |

偏差原因：估计按 2D 264 节点的物理行数外推；6D 生成物每行装两个累加器列表
（`hstp`/`g` 各一行），物理行数减半但字节量相当（`C549AlignP.lean` 144 KB）。

## 3. 编译与预算

8 次 4.36 单文件编译（`lean -R <island> -o <olean> <src>`，`nice -n 19`，
`guard_wait`，单车道 ≤1 lean），**全部 ≤6.07 GB peak RSS、≤6.56 s wall**；无
`lake build`、无 `auto_gate.sh`、无地图仪器。明细见 `GATE.md` §2。

- 4.36 岛：`/tmp/c549-a4-align-w1/island/leanroot`（G0 岛的 `ditto` 复制池，
  4.4 GB，`find -type l` = 0）；`LEAN_PATH` = 岛根 : `/tmp/shard-precompile-436-w2/island/build/lib` :
  G0 `work/baselp.txt`。
- 编译器：`~/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean`。

## 4. 交付物

| 路径 | 内容 |
|---|---|
| `patch.diff` | 纯新增 3 文件（1,398 行）；`git apply --check` PASS（主仓 HEAD `08e0b936` 与 `6440f533` 两次实测；a 侧 `/dev/null`，b 侧全 `b/lean/...`） |
| `GATE.md` | 逐定理 `#print axioms` 原文、语句原文、编译表、静止检查 |
| `src/{AlignKit6,C549F549,C549AlignP}.lean` | 三个源文件快照（= patch 内容 = 编译输入） |
| `probes/C549AlignGate.lean` | 独立审计探针（只 import + `#check`/`#print axioms`） |
| `gen/gen_c549_align.py` | 生成器（整文件重发；输入=证书源，输出=两文件） |
| `gen/verify_poly.py` | DAG 多项式 ↔ SphereKit 多项式符号验证（rc=0） |
| `logs/Gate1_*`、`logs/Gate2_*`、`logs/GateAudit.*` | 每次编译的 rc/wall/RSS + 完整 error/warning/axioms |
| `SHA256SUMS` | 全交付物哈希；`find -type l` = 0 |

## 5. 复现

```bash
# 1) 岛复制池（已建：/tmp/c549-a4-align-w1/island/leanroot，0 symlink）
# 2) 生成（整文件）
python3 -I gen/gen_c549_align.py \
  <island>/Kepler/Text/TaylorSecond/NLI6/C549/C549NLI1125.lean \
  <island>/Kepler/Text/TaylorSecond/NLI6/C549W1/
# 3) 三个单文件编译（顺序：kit → F549 → AlignP → 审计探针）
#    LEAN_PATH=<island>:<pool>:$(cat baselp.txt) nice -n 19 lean -R <island> -o <out>.olean <src>.lean
# 4) #print axioms 见 GATE.md
```

`patch.diff` 可叠加到含 `Kepler/Text/TaylorSecond/NLI6/C549/C549NLI1125.lean`
（及其依赖 olean）的树上；主仓当前无 `C549W1/` 目录，故 patch 在主仓
`git apply --check` 通过（纯新增），但编译需 G0 岛（或后续落库 C549 家族后）。

## 6. 失败轮记录（非结构性问题，均已定位）

| 轮 | 首个错误 | 根因 | 修复 |
|---|---|---|---|
| kit r1 | `:336` 等 6 处 `No goals to be solved` | `simp only [...]` 已闭合目标，其后多余 `rfl` | 删多余 `rfl`（6 处） |
| AlignP r1 | `:689` Type mismatch `hpa` | `opIdx` 的 `if op = 7` 需要 `h7` 才化成 `a`，`hpa` 未化简 | `have h := hpa; simp only [opIdx, h7, if_false, hlenF] at h` |
| AlignP r1 | `:712` `hfP` 类型不匹配 | `sRoot_f_eqP` 实例化在变量 `s` 上，`hfP` 是 `sStepC` 的 | `have hf_s := h ▸ hfP` |
| AlignP r1 | `:706` unsolved `f92 x = F549cert x` | 漏写收尾 `rfl` | 补 `rfl` |
| AlignP r2 | `:690/:694` Type mismatch（反向） | 只简化了目标/只简化了假设 | 目标与假设双边 `simp only` |

生成链第 3 轮 rc=0；未触发「3 轮结构性卡死」止损。

## 7. 主仓状态与纪律

- 本车道所有写入在 `/tmp/c549-a4-align-w1/` 与快照；主仓 `lean/` **tracked 零改动**。
  收工状态：`git status --porcelain` = **0 行**，HEAD = `6440f533471c88e36ac4ef984cd4e829a6c79a55`
  （本车道期间编排者持续推进 HEAD：`78dc590f → 08e0b936 → 5645e775 → 6440f533`；
  中间出现过的 `M docs/priority-queue.md` 与未跟踪 `Cover6.lean` 均非本车道产物，收工已清零）。
- 未改 `C549NLI1125.lean`（sha256 与 G0 岛逐字节相同：`a89d9632…cea21`）；
  未改任何既有库文件；未动 585 信任基座、未动 certtm/bb_arb。
- 无 `native_decide`、无新增 `axiom`/`sorry`/`admit`；`decide +kernel` 仅用于
  `hposB`（kernel 判定，与 G0 `c549Check` 同口径）。
- 不设 agent 超时；物理护栏按 `~/c17_backup/orch_guard.sh`（`GUARD_LEAN_MAX=3`）。

## 8. UNRESOLVED

1. **A4 已闭，但本车道零落库**：三个文件仍只在岛/快照；落库需编排者裁决
   （`patch.diff` 纯新增，`git apply --check` 已 PASS）。编译依赖 G0 的
   `C549W1/` + `C549/C549NLI1125` 闭包（主仓当前没有 `C549W1/`）。
2. **行数口径**：生成物 739 物理行 < 估计 1,300–1,700；是排版密度差，不是内容缺失
   （93 个 `pn`/93 个 `hstp`/92 个 `g`/92 条 `Eq.trans`/93 个 `f` 全部在场，
   见 `src/C549AlignP.lean` 与 `src/C549F549.lean`）。
3. 4.36 的 `if_pos`/`if_neg`/`if_false` 弃用与 `unusedSimpArgs` 警告未清理
   （不影响 rc；如需零 warning 可后续做文献式替换，属风格项）。
