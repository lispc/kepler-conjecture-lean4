# DELIVERY — lane `829-hessian-lean-w1` (2026-12-03)

## 交付物总览

**目标达成**：829 f2 结构化稀疏 Hessian（M4b 全闭式通道）的**真实 Lean soundness
+ 一张真实 829 闭叶端到端证明**，零新增公理、零 sorryAx、全部关键定理
`#print axioms` = `[propext, Classical.choice, Quot.sound]`。

- `patch.diff`：21 个新文件（6,114 行），全部位于
  `lean/Kepler/Text/TaylorSecond/Hess829/`；对主仓 `51c9ca08`
  `git apply --check` PASS；**主仓 tracked 零改动**（本车道全程未写主仓）。
- 应用后由编排者按 §5 流程过闸（岛协议单文件编译即可；`Leaf0`/`NegCtl`
  含内核 decide，单文件编译 Leaf0 ≈ 84 s / 峰值 17 GB，NegCtl ≈ 16 s，
  其余模块 4–15 s / ≤6 GB——建议这两件单独窗口跑）。

## 模块地图（依赖序）

| 模块 | 内容 | 关键定理 |
|---|---|---|
| Poly | Poly6 系数表、eval、pdiff | `partial1_eval` / `partial2_eval`（L0.1 形状）、`hasDerivAt_eval_update`、`contDiff_eval` |
| Tables（生成） | deltaT/d4T/uaT/ubT/q2T/q3T 精确系数表（derive/ replay） | — |
| Identities（生成） | Stage-A 恒等式 21 条 | `ident_A*`（L-M4.2）、`ident_Ep*/Eq1*/Eq2*`（L-M4.3）、`ident_Ey2*/Ey3*`（L-M4.4）、`ident_Euler*`（L-M4.5 多项式） |
| HExpr | 闭式 AST + 形式微分 | `HExpr.hasDerivAt_denote` |
| Dih | dihF 语义 + **L-M4.1** | `partial1_dihF`、`contDiffAt_dihF` |
| GForms/GAxis | 坍缩一阶形（简式系统 + Euler 轴） | `partial1_gExpr`（全旋转全坐标） |
| Hess2/Hess2Slot/Hess2Axis | **L-M4.7 + Euler-H（L-M4.5 二阶）** | `partial2_hExpr`（21 元全闭式正确性） |
| F2 | rho 族 + **L-M4.9** + C² | `partial1_f2F`、`partial2_f2F`、`contDiffAt_f2F` |
| Ival/PolyEnc | QR/QI 圆整区间层 + 原子包络（mono + Taylor-1∩mono 递归收紧） | `pevT1_sound`（经 kit `taylor2N_upper/lower`） |
| DihVal | atan 有理点界（series 19/17 + shift/reciprocal 归约，复用 QitnpeaKit6 atanLo/Hi）+ dih 包络 | `atan_shift`、`atan_recip`、`mem_atanBrack`、`dihEncl_sound` |
| HEval | AST 区间求值器（sqrt 括号 find? + dSqrtOK 校验；c1 原子 = const1r 括号） | `hEval_sound`、`c1QI_mem` |
| AsmG/AsmH | g2/H2 组装（镜像 f2_hessian/m4b g 循环） | `g2Encl_sound`、`h2Encl_sound` |
| VChan | v 通道（π(1+c1)−0.026 + 点值） | `vEncl_sound` |
| Checker | 守卫层（Δ>0、ups>0，**拒绝**语义）+ 21 Hessian + 6 梯度 + s1/s2 + 驱动 | `guardLayer_sound`、`h2All_sound`、**`checkLeaf_sound`** |
| Leaf0（生成） | 真实闭叶（sub 0，m4b widest 树 f2-叶 0，深 6） | **`leaf0_sound`**：`∀ x ∈ leafBox.set, f2F x < 0`；`leaf_check`（内核 decide 重放整个 M4b 计算） |
| NegCtl | 三个负控 | `negctl_sqrt`（缩 bracket 拒绝）、`negctl_guard`（根盒拒绝）、`negctl_coeff`（错系数破坏 L-M4.4 恒等式） |

## 叶子数据来源

`out/leaf.json`（`scripts/export_leaf.py emit 0`）：sub 0 m4b widest 树第 0 张
f2 闭叶（`829-sparse-hessian-w1` 的 bb_m4 树同树重演），盒为精确二进有理数，
14 个 sqrt 括号（相对 2⁻³⁰ 外扩，内核 `dSqrtOK` 重新校验）。镜像（精确有理 +
2⁻²⁵⁶ 网格，op-for-op 对应 Lean 检查器）预测 ub = −0.2898；镜像级负控三项
全过（`negctl` 子命令）。全部 124 张 f2 闭叶在镜像下重闭（`scan` 子命令，
0 拒绝）。

## 与任务书的偏差/说明

- **M4b 而非 M4a**：kit 的 206 节点 DAG 证书在 Lean 侧不存在，M4a 反而要先造
  它；M4b 全闭式自包含（v/g/H 全部来自闭式原子 + atan 括号），端到端更快达成
  （PARITY_CARD 已记）。
- **ups 未认证 ⇒ 拒绝闭叶**（任务书允许的二选一）；N-form 回落未实现，
  L-M4.6 的 N 对称性恒等式随之未形式化（不影响 soundness：检查器在 ups 未
  认证时返回 none）。
- **L-M4.5 走代数化路径**（Σx_jE_j = 0 恒等式 + 除以公共分母 + 对 Euler 恒等式
  再求导），未引入 Euler 齐次定理——与规格书 §L-M4.5 的「绕开分析」路线一致。
- 与 `lpIneqStatement_099` 的**完整根接线未做**（单叶范围外）：本交付停在
  「f2F 叶盒负」一级。`f2F` 的定义即数值车道 `F2AST` 的语义
  （π(1+c1)−0.026−Σρ·dih，c1 = `HOL26.const1r` = sol0/π）；桥到
  `taum > −0.026` 需要 `dihXf↔atan`（atn2 分支）、`rho/ly` 代数与
  `solY 2⁶ = sol0r`，均已具备部件但未组装（后续车道一小步）。
- 复用（只读）：kit `Wt0JetKit`（QR/QI/roundQI/dSqrtOK/sqrtV_mem）、
  `QInterval`、`NLI6.TaylorN`（taylorN_upper/taylor2N_upper/lower、
  partial1_coordN）、`QitnpeaKit6`（pi_mem、atanLo/Hi + 有理形式、
  sol0r/const1r_mem）、`Coordinate/Basic`（partial 框架）。**零既有文件改动**。

## 复现

```
# 池（主仓 .lake 只读 CoW 克隆）与编译
bash scripts/compile.sh Kepler.Text.TaylorSecond.Hess829.<Mod>   # 岛协议单文件
# 数据再生
python3 scripts/export_leaf.py scan|emit 0|negctl
python3 scripts/gen_tables.py && python3 scripts/gen_idents.py && python3 scripts/gen_leaf.py
```

`scripts/compile.sh` 内置 guard（≤3 lean、RSS≤24 GB、pressure<2）与孤儿自检；
池 = `cp -Rc` 克隆（14,024 oleans，0 symlink）。
