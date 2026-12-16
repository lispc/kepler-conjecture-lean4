# Lane B1 — Wave 7B Delivery (`post4-b1-wave7b-packingauto-15-18`)

- **Base HEAD**: `e58925e782cd449d567165318e4216cb5ea9bc35` (`v4.36.0 + module + 5-pillar`, True Standard Three)
- **Isolated Workspace (intact for fast `.olean` sync)**: `/tmp/post4-b1-wave7b/` (0 symlinks)
- **Snapshot Directory**: `~/c17_backup/lane_snapshots/post4-b1-wave7b-packingauto-15-18/` (0 symlinks)
- **Patch**: `patch.diff` (27 files changed, strictly inside `lean/Kepler/Text/**`, `a/... b/...` format, zero overlap with `Nli/`, `Graphs/`, `LP/`, `lakefile.toml`, or `scripts/`)

---

## 1. Complete 2 → 16 Module Split Map & LOC Table

Both giant monoliths (`PackingAuto15.lean` 7,117 LOC + `PackingAuto18.lean` 10,863 LOC = **17,980 LOC**) have been **completely retired and deleted** (0 facades), replaced by **16 focused, Flyspeck-faithful semantic modules** (max LOC = **1,556**, 15 of 16 `< 1,400` LOC, 0 `*Auto*`/`Part*` names, 0 Chinese comments/headers):

### A. `PackingAuto15.lean` (7,117 LOC → 6 modules under `lean/Kepler/Text/Packing/MarchalCells/`, 7,052 LOC total)
*(Also deduplicated the 437-line verbatim `p15_mxi_*` copy between `MCELL_ID_MXI` and `MCELL_ID_MXI_2`, translated all 59 Chinese comment lines to English, and added `/--` docstrings on `BOUNDARY_VOLUME`, `PACKING_BALL_BOUNDARY`, and `MCELL_SUBSET_BALL_4`.)*

| New Module (`Kepler.Text.Packing.MarchalCells.*`) | LOC | Flyspeck Source & Contents |
|---|---:|---|
| `AnnulusBoundary` | 1,281 | `marchal3.hl:47–1167`: `intBall`, `conicCap`, `wedge`, `patternPair`, `pairOf`, `HD_IN_ROGERS`, `ROGERS_SUBSET_VORONOI_CLOSED`, `HD_IN_MCELL`, `FINITE_MCELL_SET_LEMMA`, `CARD_BOUNDARY_INT_BALL_BOUND*`, `BOUNDARY_VOLUME`, `PACKING_BALL_BOUNDARY`, `MCELL_SUBSET_BALL_4` |
| `SmallestAngle` | 1,182 | `marchal3.hl:1050–1330, 2170–2620`: `HL_2`, `HL_LE_SQRT2_IMP_BARV_1`, `RCONE_GT_SUBSET`, `SUBSPACE_BOUNDED_EQ_TRIVIAL`, `DIHV_SYM_2`, `AFFINE_HULL_3_INSERT`, `FINITE_EDGE_X2`, `LIFT_*` continuity, `affGeAlt`, `smallestAngleSet`, `smallestAngleLine`, `SMALLEST_ANGLE_*`, `MCELL_SUBSET_BALL8*`, `FINITE_MCELL_SET_LEMMA_2` |
| `CellRigidity` | 1,046 | `marchal3.hl:1264–2170, 4172`: `MCELL_ID_OMEGA_LIST_N`, `MCELL_ID_MXI`, `MCELL_ID_MXI_2` (shared proof chain) |
| `ConicCapPositivity` | 1,387 | `marchal3.hl:2623–3671`: collinear/coplanar/affine-box positivity kits, `CONIC_CAP_WEDGE_EQ_0`, `CONIC_CAP_AFF_GT_EQ_0`, `CONIC_CAP_INTER_CONVEX_HULL_4_GT_0`, `MEASURABLE_BALL_AFF_GE`, `FINITE_LIST_KY_LEMMA_2`, `FINITE_SET_PRODUCT_KY_LEMMA` |
| `DihedralSymmetry` | 1,239 | `marchal3.hl:3608–5832`: `pre_beta`, `WELLDEFINED_FUNCTION_2`, `well_defined_unordered_pair`, `BETA_PAIR_THM`, `DIHX_RANGE`, `DIHX_LE_PI`, `LEFT_ACTION_LIST_{2,3}_EXISTS`, `lmfun_bounded`, `lmfun_pos_le`, `DIHX_SYM` (cleaned 6× `all_goals` in `p15_card4_distinct`) |
| `GammaXBounds` | 917 | `marchal3.hl:5833–6809`: `gammaY`, `BETA_SET_2_THM`, `SUM_PAIR_2_SET`, `H0_LT_SQRT2`, `gamma_y_pos_le`, `CARD_LIST_klemma*`, `BOUNDS_VGEN_klemma`, `BOUNDS_V4_klemma`, `CARD_MCELL_CONTAINS_POINT_klemma`, `MCELL_SUBSET_BALL8_2`, `EDGEX_SUBSET_MCELL`, `CRITICAL_EDGEX_SUBSET_MCELL`, `FINITE_VX`, `CARD_EDGEX_LE_16`, `gamma_y_lmfun_bound2`, `BOUND_GAMMA_X_lmfun` |

### B. `PackingAuto18.lean` (10,863 LOC → 10 modules under `lean/Kepler/Text/Packing/LeafCell/`, 11,653 LOC total)

| New Module (`Kepler.Text.Packing.LeafCell.*`) | LOC | Flyspeck Source & Contents |
|---|---:|---|
| `Defs` | 1,063 | `leaf_cell.hl:17–1142`: `leaf`, `stem`, `reEqvl`, `conv0`, `cc_pe_exists`, `ccPe1`, `ccPe2`, `FACET_OF_SEGMENT`, `CC_PE_FACET_OF`, `NWVRFMF`, `cc_uh_exists`, `ccUh`, `ccKe`, `ccA0`, `ccCell`, `arcLength`, `selectd`, `complexDot`, `normalize`, `SUM_GAMMAX_LMFUN_ESTIMATE_concl` |
| `ArclengthMono` | 1,135 | `YSSKQOY.hl` & `leaf_cell.hl`: `selectd_*`, `DOT_COMPLEX`, `ARG_0_DIV`, `RE_CEXP_CX`, `arc_sym`, `TRI_UPS_X_STRICT_POS`, `GBEWYFX`, `RE_EQVL_*`, `AFF_DIM_3`, `Plane`, `coplanar_eq_coplanar_alt`, `NOT_COLLINEAR_AFF_DIM2`, `YBZFUPO` |
| `ChiMsbCell` | 1,306 | `leaf_cell.hl:424–1528`: `Permutes`, `ZASUVOR`, `DIST_LE_HALF_PLANE`, `DIST_EQ_HALF_PLANE`, `CHI_MSB_*`, `JDHAWAY_*`, `JDWAWAY`, `CC_CELL3`, `CC_CELL4`, `CC_CELL34`, `CC_KE_34`, `U2_IN_CC_CELL`, `BARV3_TRUNC2`, `EL_CC_UH`, `NUNRRDS_0`, `K4_CHI_MSB_POS`, `MXI_BETWEEN`, `affine_invert` |
| `CellConvexity` | 1,233 | `leaf_cell.hl:1529–2177` & `Collect_geom2`: `CELL3_NONDEG`, `CELL_NN`, `delta_delta_x`, `POS_EQ_NOT_COPLANANR`, `ZWVCBMN`, `MXI_IN_VORONOI_LIST`, `VORONOI_LIST_EQ`, `MCELL3_NONPLANAR`, `MCELL2_SUBSET_AFF_GE`, `CONVEX_PLANE_INTER`, `CONVEX_R3_INTER`, `MCELL2_CONVEX`, `MCELL_CONVEX`, `CHI_MSB_AFF_GT_0`, `CHI_MSB_POS2`, `MCELL_ARG_REDUCE`, `AJRIPQN_0` |
| `Compatibility` | 1,255 | `leaf_cell.hl:2178–3103`: `CFFONNL`, `pa18_ccCell_swap_ne`, `CC_CELL_IN_MCELL_SET`, `CARD4_ALL_DISTINCT` (cleaned 6× `all_goals`), `LENGTH4_SET2*`, `CC_CELL_NOT_COPLANAR*`, `CC_CELL_NOT_NULLSET`, `CC_CELL_EXTREME_CARD`, `CC_CELL_INDEPENDENT`, `FUEIMOV_K`, `MCELL4_EXTREME_POINT`, `STEM_OF_LEAF`, `FUEIMOV_4`, `MXI_NOT_IN_V`, `MCELL_V_INTER_EXTREME`, `MCELL_EXTREME_DIFF_V`, `FUEIMOV_3` |
| `EdgeFirst23` | 743 | `leaf_cell.hl:3104–3374`: `pa18c_two_rearrangement_lemma_alt`, `MCELL2_EDGE_FIRST`, `SET2_INSERT1`, `MCELL3_EDGE_FIRST`, `SET2_INSERT2`, `pa18e_barV3_distinct`, `pa18e_affInd_of_barV3` (cleaned all 5 `all_goals` blocks: `pa18c_card4_distinct3`, `pa18c_leftActionList2ExistsFix`, `pa18c_set2_insert1`, `SET2_INSERT1`, `SET2_INSERT2`) |
| `EdgeFirst4` | 1,391 | `leaf_cell.hl:3375–3528`: `MCELL4_EDGE_FIRST`, `STEM_EDGEX`, `FCHKUGT` |
| `WedgeSplit` | 713 | `leaf_cell.hl:3529–3950`: `AZIM_BASE_SHIFT_LE`, `WEDGE_GE_SPLIT`, `AFF_GT_0_2`, `MIDPOINT_IN_CONV0`, `WEDGE_INTER_AFF_GE`, `AFF_GE_SUBSET_WEDGE_GE`, `BDXKHTW_PREP_LEMMA`, `WEDGE_SUBSET_WEDGE_GE`, `AFF_INTER_IMP_COPLANAR`, `ADD_NN_ZERO` |
| `AzimControl` | 1,258 | `leaf_cell.hl:3951–4500`: `BDXKHTW`, `AZIM_POS_IMP_SUM_2PI_ALT`, `WEDGE_GE_COMPLEMENT`, `WEDGE_COMPLEMENT`, `EWYBJUA`, plus Pool B W1 collinearity/affine-span/nullSet micro-kit |
| `SumGammaEstimate` | 1,556 | `sum_gamma.hl:62–1462`: `setSum` arithmetic kit, pair-halving, `betaBump` transfer, `SUM_GAMMAX_LMFUN_ESTIMATE` |

### C. Direct `Kepler/Text/**` Importers Rewired (9 files, 0 non-`Text` callers)
1. `lean/Kepler/Text/Packing/CountSpheres/Defs.lean`: `PackingAuto15` → `MarchalCells.SmallestAngle`
2. `lean/Kepler/Text/Packing/Grutoti/BisectorRegion.lean`: `PackingAuto15` → `MarchalCells.{SmallestAngle,ConicCapPositivity}`
3. `lean/Kepler/Text/Packing/PA21/Defs.lean`: `PackingAuto15` → `MarchalCells.DihedralSymmetry`
4. `lean/Kepler/Text/Packing/PA21/ConvexBisector.lean`: `PackingAuto18` → `LeafCell.{ChiMsbCell,WedgeSplit}`
5. `lean/Kepler/Text/Packing/PackingAuto20.lean`: `PackingAuto15` → `MarchalCells.GammaXBounds`
6. `lean/Kepler/Text/Packing/QzyzmjcKizhltl.lean`: `PackingAuto15` → `MarchalCells.{ConicCapPositivity,GammaXBounds}`
7. `lean/Kepler/Text/Packing/Upfzbzm.lean`: `PackingAuto15` + `PackingAuto18` → `LeafCell.SumGammaEstimate`
8. `lean/Kepler/Text/Packing/Ox3q1h/Defs.lean`: `PackingAuto18` → `LeafCell.{EdgeFirst4,AzimControl}`
9. `lean/Kepler/Text/Local/LocalAuto1.lean`: `PackingAuto18` → `LeafCell.WedgeSplit`

*(Note: non-live probe `lean/scripts/CoImportProbe.lean` still has a legacy `import Kepler.Text.Packing.PackingAuto18`; untouched per strict `lean/Kepler/Text/**` ownership.)*

---

## 2. Hygiene & Antipattern Verification

- **`CoeFun (Set _)` elimination (`2 → 0` repo-wide)**:
  - Removed `instCoeFunSet` (from `PackingAuto15`) and `instCoeFunSet18` (from `PackingAuto18`), converting all legacy `s x` applications (`mcellSet V X`, `edgeX V X e`, `criticalEdgeX V X e`, preimage set application) to idiomatic `x ∈ s`.
  - `rg -n "CoeFun.*Set" lean/Kepler/` → **0 matches**.
- **Blanket `import Mathlib` / `import Mathlib.Tactic`**:
  - `rg -n "^(public )?import Mathlib($|\.Tactic$)" lean/Kepler/` → **0 matches**.
- **Zero remaining `PackingAuto15`/`PackingAuto18` imports in `lean/Kepler/`**:
  - `rg -n "^(public )?import.*PackingAuto(15|18)" lean/Kepler/` → **0 matches**.
- **`all_goals` cleanup (`7 → 0` in split files)**:
  - Refactored all 7 grandfathered `≥3 all_goals` proof blocks (`p15_card4_distinct`, `CARD4_ALL_DISTINCT`, `pa18c_card4_distinct3`, `pa18c_leftActionList2ExistsFix`, `pa18c_set2_insert1`, `SET2_INSERT1`, `SET2_INSERT2`) to explicit `simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto` / `rfl` with **0** `all_goals` violations.
- **`python3 scripts/check_antipatterns.py --repo-root /tmp/post4-b1-wave7b`**:
  - `ANTIPATTERN GUARD PASS (0 violations across all 6 static checks)` over 674 tracked `lean/Kepler/**/*.lean` files.
  - Grandfathered `>2,000 LOC` baseline drops `23 → 21`; grandfathered `≥3 all_goals` baseline drops `23 → 16` blocks.

---

## 3. Orchestrator Script Updates Upon Landing

### `scripts/check_antipatterns.py` — entries to prune:
1. From `GRANDFATHERED_OVER_2000_LOC`:
   - `"lean/Kepler/Text/Packing/PackingAuto15.lean",`
   - `"lean/Kepler/Text/Packing/PackingAuto18.lean",`
2. From `GRANDFATHERED_ALL_GOALS`:
   - `"lean/Kepler/Text/Packing/PackingAuto15.lean": 1,`
   - `"lean/Kepler/Text/Packing/PackingAuto18.lean": 6,`

### `scripts/check_acceptance_targets.py` — new exact closure counts (`-2 + 16 = +14`):
- `Kepler.Final` closure: `4221 → 4235` (`missing = 0`)
- `Kepler.Spec` closure: `4222 → 4236` (`missing = 0`)
- `Kepler.Text.Capstone` (`KeplerText`) closure: `647 → 661`

---

## 4. Compilation & Axiom Audit (`v4.36.0`, `--threads=1`, 5-slot guarded)

All 16 new modules, all 9 rewired direct importers, `Kepler.Text.Capstone`, `Kepler.Assembly`, `Kepler.Final`, and `Kepler.Spec` compiled with `rc = 0` **after** deleting `PackingAuto15.{lean,olean*}` and `PackingAuto18.{lean,olean*}`.

### `lean/scripts/AxiomAudit.lean` (5/5 True Standard Three):
```text
'Kepler.Packing.finite_inter_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.the_kepler_conjecture_e2e' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.the_kepler_conjecture' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.spherePackingConstant_three_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.leanEval_delta_three_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `lean/Kepler/Spec.lean` (4/4 True Standard Three):
```text
'Kepler.Spec.the_kepler_conjecture_e2e' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Spec.the_kepler_conjecture' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Spec.spherePackingConstant_three_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Spec.leanEval_delta_three_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
```
