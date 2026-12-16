# la14-boundary-w13 交付

## 一句话结论

本波真实闭 2 件（`IN_AFFINE_KY_LEMMA1` 移入 LA14；LA16 原 own-sorry `FSQKWKK_p16` 用新 sine-of-azim 符号 kit 关闭），并复核/复用既有 `AZIM_DIHV_SAME_STRONG`；**`EGHNAVX` 与 `XIVPHKS_p16`/`XIVPHKS_SHIFT_p16` 本体、以及两本体 `zlz_wedge_boundary_p14`/`XIV_DEFORMATION_p14` 均未闭**，缺口逐条列于下（EGHNAVX 的阻碍是结构性的，见 §3）。

## 闭件表

| 件名 | 文件 | HOL 锚 | `#print axioms` |
|---|---|---|---|
| `w13_in_affine_ky_lemma1`（private） | `lean/Kepler/Text/LocalAuto14.lean` | `Marchal_cells_2_new.IN_AFFINE_KY_LEMMA1`，`reference/flyspeck/text_formalization/packing/marchal2.hl:3055`（Lemma 53） | `[propext, choice, Quot.sound]` |
| `FSQKWKK_p16`（原 LA16 own-sorry） | `lean/Kepler/Text/LocalAuto16.lean` | `Xivphks.FSQKWKK`，`reference/flyspeck/text_formalization/local/XIVPHKS.hl:17`（Lemma 7.141） | `[propext, choice, Quot.sound]` |
| `AZIM_DIHV_SAME_STRONG`（既有，LA7:588，本波复核） | `lean/Kepler/Text/LocalAuto7.lean` | `Polar_fan.AZIM_DIHV_SAME_STRONG`（`polar_fan.hl:23`；statements 见 `lean/scripts/flyspeck_multivariate.ml:3232`） | `[propext, choice, Quot.sound]` |

说明：LA16 的 `AZIM_DIHV_SAME_STRONG` 不需要重搬——`Kepler.Text.AZIM_DIHV_SAME_STRONG` 已在 LocalAuto7 证明；本波加 `import Kepler.Text.LocalAuto7` 直接复用，未留 `_p16` 双胞胎。`IN_AFFINE_KY_LEMMA1` 在 `PackingAuto12` 的 FILE MAP 里有条目（:33）但实际未落定理，故本波为真实移植（`subset_affineSpan`）。

## §1 四个 port 的搬运范围

1. **`EGHNAVX`（未搬）**。HOL `local_lemmas.hl:7170`（`(* begin lemma EGHNAVX *)` 注释在 :6066）。其证明链需要的件并不都在树上：
   - `MONO_AZIM_AS_BTA_I`（ll:6448）——只有 LA35:28123 的**标定形** `MONO_AZIM_AS_BTA_I_p35`（多一个 per-step `hstep` 假设），无原无条件形；
   - `CNVX_IMP_INTERIOR_ANGLE_PI`（ll:7080）——未移植；
   - `TWO_SIDES_SUCESSIVE`——未移植；
   - `LOCAL_FAN_CHARACTER_OF_RHO_NODE3`（ll:7065）——只有 LA37:3966 的 conditional 形；
   - 已具备：`FIRST_EQ0_LAST_LT_PI`、`LOFA_IMP_DIS_ELMS23`、`CVX_LO_IMP_LO`、`LOCAL_FAN_ORBIT_MAP_VITER`、`LOCAL_FAN_CHARACTER_OF_RHO_NODE2`、`AFF_GT_SUBSET_AFFINE_HULL`、以及本波的 sine-of-azim 符号 kit。
   结论：按“禁新 sorry / 不弱化陈述”的硬约束，本波不能诚实产出 `EGHNAVX`；它属于 GATE-B（MONO_AZIM 480 行 HOL 三角）量级，不是单件填空。

2. **`IN_AFFINE_KY_LEMMA1`（已搬）**。`∀ x s, x ∈ s → x ∈ affine hull s` ↔ `subset_affineSpan ℝ s hx`；LA14 private，1 行。供 `zlz_wedge_boundary` 的 KOMWBWC `plane` 前提与 `aff_gt ⊆ affine hull` 用。

3. **`XIVPHKS_p16` / `XIVPHKS_SHIFT_p16`（未闭；先决已备齐）**。LA16:856/:879 陈述逐字未动。本波新增私有 sine-of-azim kit，并关闭 `FSQKWKK_p16`；`sum3/4/5_azim_fan`（TopologyFan:1105/:1137/:1175）、`AZIM_DIHV_SAME_STRONG`（LA7:588）、`AZIM_SPEC_DEGENERATE`（LA5:6216）、`SIN_AZIM_NEG_PI_LT`（LA5:7789）全部可用。剩余**只有归纳本体**（HOL XIVPHKS.hl:29-476 的 INDUCT_TAC 结构，估 300-450 行 Lean）：内层 `j` 归纳、`a`/`d`/`W` 的函数等式逐点重写、`sum3/4/5` 的四个非共线前提、`Icc`/`Finset.Icc` 索引算术。无新的数学先决。

4. **侦察清单**：见 §3。

### 本波新增 kit（LA16，全部 private，除公开 `FSQKWKK_p16`）

- cross3 代数：`w13_cross3_add_left/right`、`smul_left/right`、`self`、`neg_left`、`anticomm`、`cross3_cross3`（向量三重积）、`cross3_dot_self_left`、`w13_triple_cyclic`（`(a×b)·c=(c×a)·b`）、`w13_cross3_eq_zero_of_collinear3_zero`（及两个 det=0 支）。
- sine 符号核心：`w13_sin_azim_eq_pos_mul_triple : ∃ c>0, sin(azim 0 u v w) = c·((cross3 u v)⬝w)`。证明用 `azim_frame_spec`（AzimLemmas:117）取轴标架，`on3_expand/on3_cross` 展开三重积；退化支（`Collinear3 0 u v ∨ Collinear3 0 u w`）两侧同时为 0；非退化支 c=1/(‖u‖r1r2)。由此 `w13_sin_pos_iff_triple_pos` / `w13_sin_neg_iff_triple_neg`，配合 `SIN_AZIM_NEG_PI_LT` 得 `w13_fsqkwkk_origin`；公开 `FSQKWKK_p16` 用 `azim_sub_self`（public）从原点形翻译到任意 `v0`。

## §2 kit 删除面核对

- **LA14**：`la14_w13.patch` 仅 +13 行（新 private 定理 + docstring + `#print axioms`），**0 删除**。LA14 own-sorry 6 → 6（未动任何 sorry）。
- **LA16**：`la16_w13.patch` 删除面 = 过时的 `FSQKWKK` docstring 4 行 + 其 `sorry` 1 行（恰好是“被闭件 sorry 行与过时注释”）；其余全为新增（3 个 import + sine kit + 公开 wrapper + audit）。`XIVPHKS_p16`/`XIVPHKS_SHIFT_p16` 的陈述与 `sorry` 原样保留；LA16 own-sorry 14 → 13。
- `patch --dry-run -p0` 对当前工作树两份文件均通过（见日志）。

## §3 两本体剩余缺口（逐条）

### `zlz_wedge_boundary_p14`（LA14:5070）

1. `EGHNAVX`（未移植；其自身链见 §1.1）——用于 `azim = 0` 支的 `interior_angle1 = π` 与 `{vv k | 0<k≤i} ⊆ aff_gt {0,v0} {vv 1}` 两个合取。
2. `zlz_azim_p14`（LA14:3920，own-sorry）——SF-99 冻结，且边界证明消费其 `azim ≤ π` 结论。
3. `XIV_ECAU_p14`（LA14:4355，own-sorry）——thin wrapper，随 `XIV_DEFORMATION` 解锁。
4. 已具备：`w13_in_affine_ky_lemma1`、`KOMWBWC`（LA5:3054）、`LOFA_IMP_LT_CARD_SET_V`（LA5:8626）、`zlz_wedge_refl`/`zlz_wedge_open`（w9 闭）、`deformation_rho_node1_equivariant1_p14`/`deformation_ivs_rho_node1_equivariant1_p14`（LA14）、`LOCAL_FAN_CHARACTER_OF_RHO_NODE2`、`LOCAL_FAN_ITER_RHO_NODE_IN_V`、`LOCAL_FAN_IVS_IN_V`、`ITER_CARD_MINUS1_EQ_IVS_RN1`、`WEDGE_IN_FAN_RHOND_IVS_RHOND`、`AZIM_IN_FAN_RHOND_IVS_RHOND`、`LT_CARD_MONO_LOFA`、`LOFA_IMP_ITER_RHO_NODE_ID2`、`PROPERTIES_GENERIC_LOCAL_FAN_p9`。
   待复核：HOL 还消费 `CONVEX_LOFA_IMP_INANGLE_EQ_AZIM_IVS` 与 `PROPERTIES_GENERIC_LOCAL_FAN_ALT`；`_ALT` 已在 LA14:4275，前者本波未在树上定位到同名定理。

### `XIV_DEFORMATION_p14`（LA14:4320）

1. `XIVPHKS_SHIFT_p16`（LA16:879，仍 sorry）——HOL 收口 `ZLZTHIC.hl:2509`；先决已备齐，只差归纳本体（§1.3）。
2. `NONCOLLINEAR_OPEN`（HOL，ZLZTHIC.hl:2288 附近 `INTRO_TAC`）——未移植；用于把逐点非共线开性统一成对指标一致的正 `dc`。
3. `REAL_CONTINUOUS_ATREAL_DIHV_COMPOSE`（HOL，Xbjrphc）——未移植；`dihV` 沿形变的分段连续性。
4. 已具备：`SKOLEM_EPSILON_p14`（LA14 已证）、w5cA 连续性/区间 kit、形变等变件。
5. 下游 `XIV_ECAU_p14` / `XIV_ECAU_BACK_p14` 均为 thin wrapper（`KCZXLLE_SYM` w12 已闭），唯一 own-sorry 阻塞就是 `XIV_DEFORMATION`。

## §4 预算自报

约 115/120 次工具调用、约 2 小时（含 olean 被并行 lane 重建导致的 3 次 retry）。2-strike 记录：sine kit 一轮 6 处编译修（cross3 强制转换 / 集合次序 / `θ` 抽象 / `mul_neg` 名称），无返工；未新增/搬移任何 sorry。

## §5 风险

- **Kit base**：LA14/LA16 以开工工作树为基（HEAD `4931f82f` + w12 未提交的 LA14 +550 行落库，即 own-sorry 6 的状态）。post-patch 的 `patch --dry-run` 已对当前工作树通过；若 HEAD 推进且这两文件被他 lane 重写，需按新的 base 重新做 diff/apply-check（kit 是全文件，亦可直接比对）。
- **新增 import**：LA16 加 `LocalAuto5`/`LocalAuto7`/`TopologyFan`。三者均在 LA16 上游（`LocalAuto7` 只 import LocalAuto1 等；`TopologyFan` 只 import Fan），无环。
- **FSQKWKK 证明路线**：与 HOL 的 sine-SROSS 不同（走 Mathlib 三重积 + `azim_frame_spec`），但陈述逐字冻结、axioms 标准三；若下游想要 HOL 同构证明可后续替换，不影响结论。
- **EGHNAVX**：车道前提“单件未移植”不成立；真实阻塞是 `MONO_AZIM_AS_BTA_I` + `CNVX_IMP_INTERIOR_ANGLE_PI` + `TWO_SIDES_SUCESSIVE` 的 GATE-B 链，建议另开大波，勿在本车道反复试探。
- **XIVPHKS**：无新数学先决，纯归纳工程量；SF-99 一旦裁决，`XIV_DEFORMATION = XIVPHKS_SHIFT + NONCOLLINEAR_OPEN + DIHV 连续性` 即可按序执行。

## 产物位置

- `~/c17_backup/lane_snapshots/la14-boundary-w13/LocalAuto14.lean`
- `~/c17_backup/lane_snapshots/la14-boundary-w13/LocalAuto16.lean`
- `~/c17_backup/lane_snapshots/la14-boundary-w13/la14_w13.patch`（+13 / -0）
- `~/c17_backup/lane_snapshots/la14-boundary-w13/la16_w13.patch`（+329 / -5，删除面仅 FSQKWKK 过时 docstring + sorry）
- `~/c17_backup/lane_snapshots/la14-boundary-w13/la14_c1.log`、`la16_c1.log`（含 axioms 行）
- `~/c17_backup/lane_snapshots/la14-boundary-w13/w13_sine_kit.lean`（sine kit 独立草稿）
