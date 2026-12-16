# DELIVERY — pool B W4 wave, lane AN (BDXKHTW + EWYBJUA)

Date: 2026-10-23
Base: main repo 290afd48, `lean/Kepler/Text/PackingAuto18.lean`
md5(base) = 6cc084c415251333ffdae398b95c2ce5 — verified at wave open.
md5(delivered) = e3a1c4238787258f5fe22a7efc768fa8
Lane file: ONLY `lean/Kepler/Text/PackingAuto18.lean`. No git operations.

## Fill list (workspace line numbers; base offsets in parentheses)

1. **W4 kernel block** inserted after ADD_NN_ZERO at :7337-7889
   (base :7336, right before the BDXKHTW docstring). Section header
   `PA18 pool-B W4 kernel (azim local control) — lane AN, wave W4`;
   10 `private theorem`s, prefix `pa18w4_` (PA18 existing private-kit
   convention, before `end Kepler.Text`):
   - `pa18w4_zOf_re` (:7341), `pa18w4_zOf_im` (:7346): horizontal
     coordinate re/im = dot products.
   - `pa18w4_azim_loc` (:7354): THE kernel. Off-axis azim local control:
     `¬Collinear3 u0 u1 z`, `A < azim u0 u1 v z < B ≤ 2π` gives
     `∃ ε > 0, ∀ w, dist w z < ε → ¬Collinear3 u0 u1 w ∧ A < azim < B`.
     Method: `exists_on3_eq_smul` frame + `azim_frame_spec` global phase
     ψ, rotate by `starRingEnd ℂ`, recover via `Real.arctan` +
     `angle_eq_of_exp_eq`. Zero continuity infrastructure for azim —
     only dot products + arctan.
   - `pa18w4_isOpen_wedge` (:7743): `IsOpen (wedge u0 u1 v1 v2)`.
   - `pa18w4_isOpen_compl_wedgeGe` (:7755): `IsOpen (univ \ wedgeGe)` via
     `azim_compl` + `azim_eq_zero_iff_alt` (zero-side) + kernel.
   - `pa18w4_affsign_mem_affSpan` (:7780),
     `pa18w4_AFF_GT_SUBSET_AFFINE_HULL` (:7808),
     `pa18w4_collinear3_affSpan2` (:7817),
     `pa18w4_affGe_affGt` (:7830): affGe/affGt/affineSpan interpret kit
     (IN_AFF_GE_INTERPRET_TO_AFF_GT_AND_AFF + AFF_GT_SUBSET_AFFINE_HULL
     from DEP_MAP items 28/29).
   - `pa18w4_swap_via_CFFONNL` (:7870): CFFONNL dichotomy second branch —
     `X ≠ ccCell V [u0,u1,v] → X = ccCell V [u1,u0,v]`. **SF-50
     compliant**: CFFONNL called on its landed original premise order
     (`hne : X ≠ ccCell V [u0,u1,v]`); permutation done by `ZASUVOR` +
     `pa18_getD3_*` rewrites of the cc-list. No face-swap statement
     touched (machine-verified false).
2. **BDXKHTW** (base :7346-7351 = 5-line NEEDS comment + `sorry`)
   consumed; filled proof at :7898-8077. Structure: `by_contra` →
   `BDXKHTW_PREP_LEMMA` quadruple (p ∈ X∩wedge, q ∈ X\wedgeGe,
   ¬Coplanar {p,q,u0,u1}, off-half-plane) → `hopenW`/`hopenO`/`hdisj`
   → `CONNECTED_SEGMENT_NOT_COVERED` crossing point x → x ∈ X
   (MCELL_CONVEX segment_subset) → x off stem line →
   `pa18w4_affGe_affGt` → CFFONNL dichotomy (orientation [u0,u1,v]
   direct / [u1,u0,v] via `pa18w4_swap_via_CFFONNL`) → each branch runs
   the chi chain: `CELL_NN` (p,q), `AFFINE_IMP_CHI_MSB_0` (x, via
   `pa18w4_AFF_GT_SUBSET_AFFINE_HULL`), `CHI_MSB_ADDITIVE`,
   `ADD_NN_ZERO` → `CHI_MSB_COPLANAR` + `COPLANAR_INSERT` +
   `NOT_COLLINEAR_AFF_DIM2` → p,q ∈ affineSpan {u0,u1,v} → Coplanar
   {p,q,u0,u1} → contradiction.
3. **EWYBJUA** (base :7469 bare `sorry`) consumed; filled proof at
   :8195-8215. `by_cases` on the second inclusion; else
   `WEDGE_GE_COMPLEMENT` (swapped order, nonzero via `azim_compl`) +
   `BDXKHTW`.

## Three-way classification

- **a已证 (consumed, 0 new lines)**: BDXKHTW_PREP_LEMMA,
  WEDGE_SUBSET_WEDGE_GE, CONNECTED_SEGMENT_NOT_COVERED, WEDGE_WEDGE_GE,
  ZASUVOR, ADD_NN_ZERO, CELL_NN, CHI_MSB_ADDITIVE,
  AFFINE_IMP_CHI_MSB_0, CHI_MSB_COPLANAR, COPLANAR_INSERT,
  NOT_COLLINEAR_AFF_DIM2, MCELL_CONVEX, azim_compl
  (AZIM_POS_IMP_SUM_2PI_ALT), WEDGE_GE_COMPLEMENT, CFFONNL (post SF-50).
- **b机械 (new, all closed)**: 10 `pa18w4_*` pieces (552 lines) +
  BDXKHTW body (180 lines) + EWYBJUA body (21 lines).
- **c桥**: SF-50 consumed exactly as landed (original premise order);
  no statement edits, no new bridges needed.

## Statement issues (SF channel)

None raised. Statement freeze respected: diff hunks are
`7336a7337,7717`, `7337a7719,7889` (pure insertions), `7346,7351c7898,8077`
(NEEDS comment + sorry consumption), `7469c8195,8215` (bare sorry
consumption). BDXKHTW/EWYBJUA statement lines byte-identical to base.

## Discipline

No `sorry`/`admit`/`native_decide` in any new line (checked :7325-8200).
Bare-sorry lines in file: 26 → 24 (exactly the two targets consumed).
All pre-existing sorries untouched.

## Verification

- `lake env lean Kepler/Text/PackingAuto18.lean` (workspace /tmp/p4pA): 0 errors.
- Locked build: `lock_build nice -n 19 lake build Kepler.Text.PackingAuto18`
  → `Build completed successfully (8707 jobs)`.
- `#print axioms BDXKHTW` → `[propext, Classical.choice, Quot.sound]`.
- `#print axioms EWYBJUA` → `[propext, Classical.choice, Quot.sound]`.
- The `pa18w4_*` helpers are `private` (module-local, not probeable from
  outside); axiom cleanliness is transitive, so both consumers being
  sorryAx-free certifies the whole kernel.

## Notes for next wave

- `CLOSED_WEDGE_LT_PI` (:6904), `CLOSED_WEDGE_EQ_PI` (:6910),
  `CLOSED_WEDGE` (:6916) — still sorry (pre-existing, not this lane's
  scope). The hard topology half (`pa18w4_azim_loc`) now lives in-file;
  closedness of wedgeGe should fall to the same kernel (complement-open
  style argument or dot-product closed sets à la TopologyFan
  closed_aff_ge_2_1).
- `pa18w4_azim_loc` is the reusable primitive if any lane later needs
  genuine azim continuity: it converts arctan-level continuity into
  arbitrary (A,B) windows off-axis in one step.
- DEP_MAP item 28 (IN_AFF_GE_INTERPRET_TO_AFF_GT_AND_AFF) and item 29
  (AFF_GT_SUBSET_AFFINE_HULL) are now covered privately by
  `pa18w4_affGe_affGt` / `pa18w4_AFF_GT_SUBSET_AFFINE_HULL`; hoist them
  (drop `private`) if another file needs them.
