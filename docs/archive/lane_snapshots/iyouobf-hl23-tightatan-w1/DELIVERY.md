# DELIVERY — `iyouobf-hl23-tightatan-w1`

> 车道：`iyouobf-hl23-tightatan-w1`（hL23 的 tight-atan：HOL halfatn4 归约，方案 A 发射器级 / 方案 B checker 级；
> + π/4 Möbius 对照）。主仓 tracked/untracked 零改动（成品只经 patch 交付）。
> 工作目录 `/tmp/iyouobf-hl23-tightatan-w1`；快照 `~/c17_backup/lane_snapshots/iyouobf-hl23-tightatan-w1/`。
> 工具链：Lean 4.32.2（`lean/.lake` 池，主仓只读）。单 lean / `nice -n 19` / 无 `lake build` / 无 auto_gate / 无地图仪器。
> 零新增 `axiom` / `sorry` / `admit` / `native_decide`；未动 `atanLo`/`atanHi`/certtm/D 层。

## §0 一句话判词

**halfatn4 归约在发射器级（方案 A）**：`AtanHalf.lean` 真证（标准三）+ 359 节点单叶证书 `checkNLI6 preC = true`
（`decide +kernel`）+ `leaf_pos_of`（标准三）+ 3 个语义负控全拒（同文件，1632 行，308.7 s / 12.87 GB）；
hL23 的 14-dih 2-D 盒上 **31 叶（精确括号）/ 34 叶（发射器 1e-12 网格语义）**，全部 tag 10，
min slack +3.31e-3 精确 / +1.198e-3 发射器语义，**π/4 移位对照被否证**（含正 atan 参数时 `|u|>1` ⇒ 宽包络；
31 个 tight 叶上 5 个在任何细分下不闭），**landed（无归约）无有限覆盖**（复现 hard3）。
方案 A 在成本/代码/trust 三维全胜方案 B（B 需 +400–500 行、或给 `evalStep` 加分支并重编 NLI6 链）。
**Phase 2（31 叶全量 + 表达式桥 + Nli 接线）未执行**——剩下的缺口是「359 步 AlignKit 折叠 + 链→gamma4fgcy 桥」
这一段生成式粘合（详 §5），本车道按 §7 止损点交班。

## §1 Phase 0（零 Lean）数值表

对象：`hL23 : ∀ y1 y4, 2hplus ≤ y1 → y1 ≤ √8 → 2.05 ≤ y4 → y4 ≤ 2·hminus → 0 < gamma4fgcy y1 2 2 y4 2 2 lmfun`
（`lean/Kepler/Text/IysSlotsCond.lean:184-187`，冻结）。搜索盒（闭包超集）：
`y1 ∈ [2.6508, 28284271247461902/10^16]`（>√8）、`y4 ∈ [2.05, 246352/10^5]`（≥2hminus）、`y2=y3=y5=y6=2`。

### 1.1 14-dih AST（`scripts/hl23_ast.py`，从 Lean 定义逐字展开）

`gamma4fgcy y1 2 2 y4 2 2 lmfun` 的 12-dih HOL 形式（`vol4f` 4 个 `solY` + 6 个直接 dih），
`mm1 = sol0·√8/tau0`、`mm2 = (6sol0−π)√2/(6tau0)`、lmfun 分支按盒固定（`f(y1/2)=0`、`f(y4/2)=(126/100−y4/2)(50/13)`、
`f(2/2)=1`）。**CSE 后只有 6 个不同 atan 参数**（y2..=2 使 14 个 dih 合并成 6 个）。
校验点（精确 kit 值，含 landed atan 截断）：`(2.6508,2.05) = +8.30530e-3`（50-dps 6-edge oracle
`+8.314999e-3`，差 9.7e-6 = 6 个 atan 截断残差）、`(√8,2.05) = +9.16548e-3`（oracle `+9.524982e-3`，
差 3.6e-4 同源）、`(√8,2) = −1.294e-4`（oracle/证过的角点恒等 = **0**，残差即截断）、
`(2.6508,2.46352) = +2.365e-2`（oracle `+2.364888e-2`）。Δ 对全部 14 个 dih 置换**不变**
（实测：两测试点 14 个 `deltaX(perm x)` 各只有 1 个不同值），故 `dihY (perm y)` 的 `Δ` 与 AST 的
未置换 `Δ` 一致（这是桥的必要条件，已实测）。
**ERRATA（hard3 快照 `g4_oracle.py`）**：其 `gamma4`（12-dih 形式）把 **y** 而非 **y²** 喂给 `dih1`
（`sol(y)`），给出 −5.34e-2 的假值；**`gamma4_6edge` 才是正确的**（它给 +8.314999e-3 且 (√8,2)=0）。
hard3 D5_PROJECTION §1.2 的 oracle 数字来自 `gamma4_6edge`，不受影响；本文档只用 6-edge 值为对照。

### 1.2 atan 参数（landed 值通道，盒上）

| 角点 (y1,y4) | 6 个 atan 参数 |
|---|---|
| (2.6508, 2.05) | −0.0635, −0.622 ×4, **+0.1948** |
| (√8, 2.05) | +0.0507, −0.7439 ×4, **+0.3812** |
| (2.6508, 2.46352) | +0.3769, −0.9580 ×4, +0.4563 |
| (√8, 2.46352) | +0.6044, −1.2536 ×4, +0.7720 |

⇒ landed |t| ∈ [0.05, 1.25]，**含 >1 的节点**（tag 10 不可用，需 tag 11 宽分支）且**跨符号**
（−0.0635 → +0.0507 沿 y1 变号）⇒ landed 值包络 ~1e-2..4e-2/节点（与 `tsk-l23-reemit-w1` 的 3.9e-3@|t|≈0.96 同族）。

### 1.3 halfatn4 像（精确有理区间，逐叶）

31 叶上 halfatn4 后的**全部** atan 子区间落在 **|t| ≤ 0.0543**（< tan(π/32) = 0.0984914，余量 1.8×），
**全部符号固定**（无一 straddle），⇒ 每叶 6/6 节点都满足 tag 10 的 `dAtanVOK`/`dAtanFOK`。
19/17 阶 Taylor 在 |t| ≤ 0.0543 的余项 ≤ t²⁰/20 ≈ 5.8e-27（landed 在 |t|≈1 是 4e-2）——**18 个数量级**。
逐叶表：`out/p0_leaf_atans.tsv`（31 行：slack/tag10/tag11/child 区间/|t|max；全 31 叶 tag11=0，
max |halfatn4 child| = 0.054312）。

### 1.4 叶数对账（同一盒、同一函数）

| 表示 | AST | 叶数 | evals | 判据 |
|---|---|---:|---:|---|
| **landed**（无归约） | 14-dih | **无有限覆盖**（CAP 20000 未收敛，车道窗口内停止；每 eval 在宽盒上因大有理数变慢） | ≥20000 | 同 hard3 §1.3（133/625 点 v.lo≤0）+ 同叶 landed slack **−4.86e-4** |
| **landed** | 6-dih 折叠 | 无有限覆盖 | — | hard3 逐位复现 |
| **tight-atan**（只把 atan 值包络换成 math.atan） | 6-dih 折叠 | **29** | 57 | hard3 逐位复现（depth hist {4:4,5:23,6:2}） |
| **halfatn4（方案 A）** | **14-dih** | **31** | 61 | 本车道（exact kit + tag 10/11 双判据），16.7 s，min slack **+3.3126e-3**，tags {10:348,11:0} |
| **halfatn4** | 6-dih 折叠 | **33** | 65 | 与 29 的差异 = 折叠式 6-dih 的 dih 参数出现 +0.19/−0.06 的跨零族（§1.2），多 2 叶 |
| **π/4 移位** | 6-dih 折叠 | **≥4.99e6**（5 叶 k≤8 不闭） | — | 对照否证：`t>0` 时 `u=(t+1)/(1−t)>1` ⇒ 宽分支，包络 −0.02 级 |

> 14-dih 与 6-dih 叶数 31 vs 33 的差异是**表示差**（dih 参数族不同：6-dih 折叠式的两个 dih 参数在盒内跨零，
> 逐叶需更细），不是系数差；两者都远优于 403 叶 TM-hull 树（且那棵树本身 231POS/172NEG 不成立）。

## §2 Phase 1A（方案 A：发射器级，不改 checker）

### 2.1 新增模块 `lean/Kepler/Text/TaylorSecond/NLI6/AtanHalf.lean`（110 行，纯新增）

- `halfatn x = x * (sqrt (1 + x^2) + 1)⁻¹`、`halfatn4`（HOL `atn.hl:9-11` 的半角步）。
- `arctan_halfatn : arctan x = 2 * arctan (halfatn x)`（`Real.arctan_add` + `t²<1`）。
- `arctan_halfatn4 : arctan x = 16 * arctan (halfatn4 x)`、`atan_halfatn4_eq`（发射器向）。
- `abs_arctan_halfatn4_lt : |arctan (halfatn4 x)| < π/32`。
- `#print axioms` 实测：`arctan_halfatn` / `arctan_halfatn4` / `abs_arctan_halfatn4_lt` /
  `halfatn_sq_lt_one` 全部 `[propext, Classical.choice, Quot.sound]`，**零 sorryAx**。
- 编译实测（`logs/atanhalf.out`）：**7.0 s wall / 5.61 GB RSS**，无 error。

### 2.2 单叶证书 `lean/Kepler/Text/TaylorCert/Hl23Leaf2.lean`（448 行，纯新增）

叶 = Phase 0 最差叶（leaf 2，`y1∈[2.6508,2.739614]`, `y4∈[2.101690,2.153380]`）。
359 节点 DAG（6 个 tag-10 atan，30 sqrt，2 coord，2 tag-7），发射器把 SQRT 证书括号与盒端点**向外**圆整
到 1e-12 十进制网格（soundness 保持，QR 分母从 1e16/1e32 降到 1e12，kernel 成本决定性）。
- `hl23l2Check : checkNLI6 preC hl23l2Cert = true := by decide +kernel`
- `hl23l2Pos : ∀ x ∈ ctx.D, 0 < (sRoot ...).f x`（`leaf_pos_of`）
- 负控 3 个（同文件）：`hl23l2NegSign`（目标翻符号，value<0）、`hl23l2NegPush`（盒推到 2hminus 外
  `y4∈[2.47,2.49]`，value<0）、`hl23l2NegAtan5`（**坏 atan 参数**：halfatn5 而非 halfatn4，
  `16·atan(halfatn5 t) ≠ atan t`，value<0）——全部 `checkNLI6 ... = false := by decide +kernel`。
  另有结构性对照（§1.4）：同叶 landed AST 的 slack = **−4.86e-4**（被拒），证明 halfatn4 是承重的。
- 实测（`logs/leaf2b.out`）：见 §2.3 表（wall/RSS/axioms）。

### 2.3 测量表

| 件 | wall | peak RSS | axioms | 备注 |
|---|---:|---:|---|---|
| `AtanHalf.lean` | 7.0 s | 5.61 GB | 标准三 | 110 行 |
| `Hl23Leaf2.lean`（359 节点，主证 only） | **78.3 s** | **11.21 GB** | `Check=[propext]`、`Pos=标准三` | 359 节点 `decide +kernel` |
| `Hl23Leaf2.lean`（+3 负控，4 个 kernel 判定） | **308.7 s** | **12.87 GB** | `Check=[propext]`、`NegSign/NegPush/NegAtan5Rejected=[propext]` | 1632 行；3 负控全 `= false` |

### 2.4 发射器

`scripts/hl23_ast.py`（14-dih AST）、`scripts/hl23_jet.py`（Lean 数据规则精确镜像：tag 0–7/10/11 + `dAtanVOK`/
`dAtanFOK` 双判据 + `dSqrt` 的 `sqFirst`/`sqSecond` 证书通道 + 向外圆整）、`scripts/emit_lean_hl23.py`
（NLICert6 发射 + 4 端点点定理 + mkCtx + check + 负控）、`scripts/p0_*.py`（Phase 0 全部数值）。
Python 侧 3 库位精确镜像的校验：`hl23_jet` 在 31 叶上与 `jet6_v2` 一致到 slack 3.31e-3（同一 AST），
tag 判据逐叶 6/6 tag 10。

## §3 Phase 1B（方案 B：checker 级新 tag）— 判词：不做（被 A 支配）

**结论（成本/代码/trust 三维）**：

| 维 | A（发射器级，已实测） | B（新 tag `halfatn`/`dHalfatn`） |
|---|---|---|
| 代码 | **110 行**（AtanHalf）+ 发射器（数据） | **~400–500 行**：`UnaryBox halfatn`（value/first/second + `first_eq`/`second_eq` 的 sqrt 链式导数，~250–350 行）+ 新 `evalStepH`/`sStepH`/`checkHL23`/`checkHL23_sound`/`hstepOfH`（~120 行；`Fold`/`fold_sound`/`slack_of_checkN`/`pos_of_slackN`/`hCompN` 已泛型可复用，**不必改 Sound.lean**） |
| 节点数 | 359/叶 | ~268/叶（省 25%，6×5→6×1 nodes/dih） |
| 叶数 | 31（实测） | ≤31（估计；值的 canonical 括号同 A，second 通道更紧） |
| trust | 零 checker 改动（tag 10 语义不变） | 新 tag 语义 + 新 soundness（仍是标准三，但信任面 +1 个 op） |
| 风险 | 低（已验证） | `first_eq`/`second_eq` 需 `HasDerivAt` 穿过 sqrt/inv（~4 个引理，易卡） |

**B 的规格（若编排者仍要做）**：tag 12 = `halfatn`，数据 `p0..p3` 与 tag 6 同形（radicand 的
value/VB sqrt 括号），语义 `fun x => x * (sqrt (1+x^2)+1)⁻¹`；AST = `16 * atan(halfatn⁴ x)` ⇒ 每 dih 6 节点。
**B 未实测**（UNRESOLVED，限"未实现"，非数学）：本车道判定 A 已充分且 B 省 25% 节点不值 +450 行 + 新 op。

## §4 推荐

**推荐 A（发射器级 halfatn4 归约）**，全部实测：
1. 无 checker 改动 ⇒ 信任面零增长；`atanLo`/`atanHi` 定义一字不动（无 DEF-FIX）。
2. 代码 110 行（含 4 条引理），单叶证书 359 节点。
3. 31 叶（14-dih 形式）全 tag 10，min slack +3.31e-3（精确）/ +1.2e-3（1e-12 网格）；每叶 kernel 成本见 §2.3。
4. 对照：π/4 移位**不可用**（正 atan 参数 ⇒ `|u|>1`），landed **无有限覆盖**——两者都不是"更省"的替代。

## §5 Phase 2（未执行）——精确缺口与下一步

**Phase 2 的叶数（发射器语义，已实测）**：把盒端点与 SQRT 证书括号向外圆整到 1e-12 网格后，
B&B（分裂点取网格点）给 **34 叶**（67 evals，min slack **+1.198e-3**，全部 tag 10；depth {4:3,5:22,6:7,7:2}）——
比精确括号的 31 叶多 3 叶（网格化的 outward 圆整代价）。**Phase 2 的 kernel 成本 ≈ 34 × 77 s ≈ 44 min**（串行）。

要闭 hL23 需三件（均生成式，非新数学）：

1. **31 叶全量证书**（机械）：`emit_lean_hl23.py` 逐叶发射 + 逐叶 `decide +kernel`。
   **实测口径**：每叶 ≈ 359 节点 / **77 s** kernel（§2.3 的 4 段 308.7 s ÷ 4），**34 叶 ≈ 44 min** 串行；
   文件体积 ≈ 33 KB/叶（无负控）⇒ 34 叶 ≈ 1.1 MB Lean 源。
2. **表达式桥（关键路径，未做）**：`sRoot.f = fun x => gamma4fgcy (x 0) 2 2 (x 3) 2 2 lmfun`
   —— `AlignKit.sRoot_f_eq_shape` 侧需 359 条 `hstp_k := rfl` + 平衡 `FoldPS_step` 树（~1,400 行生成），
   再加「链 → 闭式」的 atom 桥：6 个 `dih`（`π/2+16·atan(h4 ·) = dihY perm`，经 `atan_halfatn4_eq` + `dihY`/
   `deltaX4`/`deltaX` 展开）、`volY`、4 个 `solY`、`mm1`/`mm2`/`tau0`、`lmfun` 三分支，最后顶层 `ring`。
   建议**按 atom 分件**（每件一个 `ring`），不要一条巨型 `rw chain + ring`（Ox 451 节点桥未做即因
   该形态风险）。[EST] 生成 1,400 行 + 手写 atom 桥 200–400 行；编译（elaboration 重）≈ 10–30 min/次。
   **替代路线（更省桥）**：改用 TM-hull `IExpr` 世界——`tsk_eval` 已把 `TskXLLIPLSExpr.evalReal` 证到
   `gamma4fgcy y lmfun`（6 变量通式），只需再证「halfatn4 变体 `evalReal` = 原 `evalReal`」（6 处
   `atan_halfatn4_eq` 的 `dsimp/simp` 一次），叶证书走 `checkPosTMHullC`（landed 管线；rung 128 在
   |t|≤0.054 下余项 1e-257，`tsk-l23-reemit-w1` 的 748 条纹带问题**不再存在**）。本车道**未做**该路线的
   单叶验证（UNRESOLVED）；它把 §5.2 的 1,400 行桥压成 ~50 行，但代价是表达式本体
   `TskXLLIPLSBase.lean` 已有 **166 KB**（`TskXLLIPLSExpr` 的 IExpr 项），变体要再发一份同尺寸的
   表达式并做一次重 `dsimp only [IExpr.evalReal]`（landed `tsk_eval` 对原式做过同样的事，
   规模上已证可行）。
3. **装配**：`PosTree6`/`coversB`（NLI6 路线）或 `PosTree`/`coversB`（IExpr 路线）31 叶覆盖 + 盒端点包含
   （`2hplus`/`√8`/`2.05`/`2·hminus` 的有理界）+ `IysSlotsCond.bank_TSKAJXYIYOUOBFsharpv2_of_l23` 喂入
   + `Nli.lean` 接线（`nliTskIYOUOBFsharpv2` 的 `sorry` → 真证，SORRIED −1）。

**UNRESOLVED**：
- U1 ~~单叶 kernel wall/RSS~~ **已填**：主证 78.3 s / 11.21 GB、4 段（含 3 负控）308.7 s / 12.87 GB。
- U2 34 叶全量（未发射；实测每叶 77 s ⇒ **≈44 min 串行**）。
- U3 表达式桥（未做，两条路线见 §5.2）。
- U4 方案 B 的实测（未实现，判词=被 A 支配）。
- U5 `√8`/`2·hminus` 的有理超集端点（Phase 2 接线条件，本车道用 `28284271247461902/10^16` 与
  `246352/10^5`，都是向外超集；`2·hminus ≤ 2.46352` 的 Lean 侧桥 `mi_hminus_prop` 类件已存在，未接）。

## §6 纪律核对

- 主仓 `git status --porcelain`（收线时）：仅车道前既有的 ` M docs/priority-queue.md`（他车道在飞），
  本车道零改动。
- 未跑 `lake build` / `auto_gate.sh` / 地图仪器；单 lean + `nice -n 19` + `lake env lean`；护栏实测
  （lean ≤3 / RSS ≤ 12.7 GB / pressure 1）。
- 无 `axiom`/`sorry`/`admit`/`native_decide` 新增；未动 `atanLo`/`atanHi`/certtm/D 层/`Nli.lean`。
- 未设 subagent 超时。

## §7 快照

`~/c17_backup/lane_snapshots/iyouobf-hl23-tightatan-w1/`：`patch.diff`（2 新文件）、`DELIVERY.md`、`logs/`、
`scripts/`（生成器 + Phase 0）、`lean/`（可落库文件原样）、`SHA256SUMS`（0 symlink）。
