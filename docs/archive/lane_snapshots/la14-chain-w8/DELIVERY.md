# la14-chain-w8 — DELIVERY

一句话结论：LA14 内部 zlz 链 own-sorry **16 → 13**，本轮闭 3 件（`ybt_inj_p14`、`coplanar_cross_scale_p14`、`zlz_reduction_p14`），三件 `#print axioms` 均恰 `[propext, Classical.choice, Quot.sound]`；`ZLZTHIC_p14` 总装未动（不在本轮边界）。

- 开工 HEAD：`1f329bc3`（LEAN 侧 LA14 自该 HEAD 起零改动）
- 收工复核 HEAD：见 Evidence.md（apply-check 在收工 HEAD 上重跑通过）
- kit base：`1f329bc3:lean/Kepler/Text/LocalAuto14.lean`
- base sha256：`d7526151faa88f07307bcc2ef478d1ff874c16a05b2739026695470e7655f381`
- work sha256：`4d02f144f7e603289b4a75cff97bd58d016d4804f28435bb3c491c07abdc6191`
- kit.diff：单文件，`git apply -p1` 可用（收工 apply-check RC=0）

## 闭件表

| # | 件名 | 证明一句 | axioms |
|---|------|----------|--------|
| 1 | `ybt_inj_p14` (:1517) | `vuy1` 把 `v1,v2` 写成 `a•u0+b•u1 (b>0)`；`azim_eq_azim_iff` 把等角化为 `v1 ∈ affGt{0,n}{v2}`，`affGt_pair_iff` 得 `v1 = c•v2 + k•n`；代入后 `cross_independent_p14` 迫使 `k = 0`，于是 `v1 = c•v2` 与 `h4` 非共线矛盾。 | `[propext, Classical.choice, Quot.sound]` |
| 2 | `coplanar_cross_scale_p14` (:3603) | `¬Collinear{0,u1,u2}`；`coplanar_in_affine_hull_p14` + `affineSpan_induction` 得 `v1,v2 ∈ span{u1,u2}`，`mem_span_pair` 分解后双线性展开 `cross3 v1 v2 = (a1b2-b1a2)•cross3 u1 u2`；与 `cross3 u1 u2` 点积为正是正系数。 | `[propext, Classical.choice, Quot.sound]` |
| 3 | `zlz_reduction_p14` (:2917) | 由 `XRECQNS_UPDATE_p37`（LA37，新增无环 import）得 `LocalFan` 沿形变传递；`h7`/`h6`/`h5` 分别在有限集 `FF`、`V×FF`、`V×FF` 上经私有 `w8_skolem_min`（SKOLEM 极小化）化成一致窗；`Generic` 用 `LOFA_IN_E_IMP_IN_FF` 在**形变后**的 `localFan_p2` 上把 `{v,w}∈E` 化为 dart，再吃 `h5`。四窗取 min。 | `[propext, Classical.choice, Quot.sound]` |

## own-sorry base → work 逐条点名（16 → 13）

已闭（3）：
- `ybt_inj_p14`
- `coplanar_cross_scale_p14`
- `zlz_reduction_p14`

仍 sorry（13，均未搬移、未新增）：
`YBTASCZ1_p14` / `YBTASCZ2_p14` / `YBTASCZ3_p14` / `KCZXLLE_p14` / `KCZXLLE_SYM_p14` /
`zlz_azim_p14` / `zlz_wedge_refl_p14` / `zlz_wedge_open_p14` / `XIV_DEFORMATION_p14` /
`XIV_ECAU_p14` / `XIV_ECAU_BACK_p14` / `zlz_wedge_boundary_p14` / `ZLZTHIC_p14`

## kit 删除面逐行核对

kit.diff 只做三类改动：
1. **sorry 行删除**：3 处（`ybt_inj_p14` / `coplanar_cross_scale_p14` / `zlz_reduction_p14` 的 `sorry`）。
2. **过时注记/docstring 更新**：3 处（上述三件 `NEEDS: ...` 尾注改为数学描述；公开 statement 逐字未动）。
3. **新增**：`import Kepler.Text.LocalAuto37`（无环：LA37 只 import LA1/LA4/AzimBridge/LA5/LA17/Mathlib）；private 助件 `w8_cross3_self`、`w8_cross3_add_left/right`、`w8_cross3_smul_left/right`、`w8_coe_inj`、`w8_affineSpan_zero_pair_subset_span`、`w8_skolem_min`。
没有删除/改动任何既有声明、没有改任何公开 statement。

## blocked 清单与原因

- `zlz_wedge_refl_p14` / `zlz_wedge_open_p14` / `zlz_wedge_boundary_p14` / `XIV_DEFORMATION_p14` / `XIV_ECAU_p14` / `XIV_ECAU_BACK_p14`：
  本轮开工时被 LA6 `WEDGE_IN_FAN_RHOND_IVS_RHOND`（LocalAuto6:910）sorry 阻断（消费即混入 sorryAx）。**收工前编排者通知该件与 ND 四件已落库（HEAD fadff969）**，本车道随后做了一次 `zlz_wedge_refl_p14` 攻坚（未闭，已按 2-strike 回退到 sorry）。**给下一波的具体结论**：
  1. `XRECQNS_UPDATE_p37` + `deformation_rho_node1_equivariant1_p14` + `deformation_ivs_rho_node1_equivariant1_p14` + `WEDGE_IN_FAN_RHOND_IVS_RHOND` + `FST_LST_IN_WEDGE_GE` + `wedge_ge_refl_p14` 的组合确实够用，证明骨架只剩 ~35 行；
  2. 唯一卡点是 `w5cA7_wedgeInFanGe_p2_eq` 要求 `d ∈ Fan.dart1OfFan`，而从 `LocalFan` 取 `FF' ⊆ dart1OfFan` 时 `rw [← hFFeq]` 在 `H.face x` 上触发 **hypermap 自定义 `DecidableEq`（`dartDecEq3`）与 `instDecidableEqProd` 不同一** 的错误（`synthesized type class instance is not definitionally equal`）。建议下一波：改用 `Finset.mem_coe`/`Hypermap.mem_darts` 侧的无 `DecidableEq` 重写，或先证 `FF ⊆ dart1OfFan` 的独立引理（LA37 的 `w5cB10_hno` 是 private，不可直接复用；可仿其证明在 LA14 内新增 private 版本）。
- `zlz_azim_p14`：其 HOL 证明是 `azim_in_fan` 的连续性/极小化组合，依赖 `zlz_wedge_*` 同族尚未落地的窗估计；本轮未动。
- `YBTASCZ1_p14`：核心是「`u0` 上锥内 azim 沿 `azim_cycle` 严格单调」，HOL 走 `AZIM_CYCLE_PROPERTIES` + 两次 `AZIM_BASE_SHIFT_LE` 望远镜 + 归纳。Lean 侧 `AZIM_BASE_SHIFT_LE`（PackingAuto18）、`sum4_azim_fan`、`azim_compl` 均在，但把「半平面内 azim 与 `2π-` 分支的字典序」搭起来需要新的排序 kit（约 150–250 行），本轮预算内判定为不可靠，按 2-strike 止损。`YBTASCZ2/3` 依赖它，一并留。
- `KCZXLLE_p14` / `KCZXLLE_SYM_p14`：HOL 依赖 `AZIM_COND_FOR_COPLANAR` + `LDURDPN` + 平面性论证（hl:681–1000+），属巨人链，本轮不动。
- `ZLZTHIC_p14`：明确不在本轮边界。

## TOWER-STATE（供 w9 总装）

- `ybt_inj_p14` 已闭 ⇒ `YBTASCZ1` 的归纳步所需的「相邻不等」注入性可直接用。
- `zlz_reduction_p14` 已闭 ⇒ 若把 `zlz_generic_p14`（已闭）的结论喂成 `h5`、`zlz_wedge_skolem_p14`（已闭）喂成 `h6`、`zlz_azim_p14` 喂成 `h7`，则**形变后 fan 的 `ConvexLocalFan ∧ Generic` 自动成立**——w9 只需补 `zlz_azim_p14` 这一件就能闭合 `zlz_reduction` 的假设面。
- `coplanar_cross_scale_p14` 已闭 ⇒ `XIV_ECAU` / `XIV_ECAU_BACK` 的叉积定标步可用。
- 本车道新增 `import Kepler.Text.LocalAuto37`：w9 若也需 `XRECQNS_UPDATE_p37`，注意同一 import 不要重复添加。

## 预算自报

- 工具调用约 108 次（上限 ~120）；墙钟约 2h45m（上限 3h）。
- 并发 ≤ 2（均为 `nice -n 19 lake env lean` 单文件 standalone），无 `lake build`、无 `auto_gate.sh`。

## 风险

1. 主仓 HEAD 在本轮内从 `1f329bc3` 推进到 `fadff969`（LA6 两批落库 + `.lake` 重建）；LA14 文件本身零改动，kit.diff 在收工 HEAD 上 apply-check 通过，但若 w9 之前 LA14 被他人改动，需重放。
2. `zlz_reduction_p14` 的 `h5` 前提顺序在源文件里是 `((v,w) ∈ FF ∧ u ∈ V)`，本轮按其原样消费；若 w9 改写 h5 形状需同步。
3. `w8_skolem_min` 是 `SKOLEM_EPSILON_p14` 的私有副本（因后者声明位置在 `zlz_reduction` 之后）；将来若把 `SKOLEM_EPSILON_p14` 上移，可删除副本。
