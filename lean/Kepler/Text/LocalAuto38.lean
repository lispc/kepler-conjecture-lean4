/-
LocalAuto38 — port of `scripts/local/terminal.hl` (4133 ln, 107 top-level
items = 4 defs + 103 theorems): the main-estimate TERMINAL case bank, i.e.
the `main_nonlinear_terminal_v11 ==> y1..y6 box constraints` family
(115 HOL proves; the source line 22 note "temporary: merge with
main_nonlinear_terminal_v11" is NOT acted on — the anchor is kept
EXTERNAL, cf. LocalAuto1.main_nonlinear_terminal_v11).

Sections follow source order: kit (numerics / x-space basics), scs record
kit, annulus / tau3-transfer, taum + funlist/periodicity kit, wlog, the
fan/azim bank (`EE_vv`..`vv_quad_split_short`), then the terminal
inequality bank (`OWZLKVY*`, `EAR_*`, `quad_4680581274_*`).

Encoding (house conventions, cf. LocalAuto1/19/36):
- HOL `real^3` ↔ `V3`; `vec 0` ↔ `0`; `norm` ↔ `‖·‖`; `dist` ↔ `dist`;
  `ball_annulus` ↔ `ballAnnulus`; `sqrt8` ↔ `Real.sqrt 8`; `h0`/`cstab`/
  `sol0`/`setSum` from PackingAuto2; decimal literals are exact.
- The scs record `scs_v39 (k,d,a,a',b',b,f,s,s',s'')` ↔
  `ScsV39.mk k d a a' b' b f s s' s''` (LocalAuto1); `scs_*_v39` accessors
  are projections; `mk_unadorned_v39` ↔ `mkUnadornedV39`; `BBs_v39` ↔
  `BBsV39`; `taustar_v39` ↔ `taustarV39`; `dsv_v39` ↔ `dsvV39`;
  `is_scs_v39`/`is_ear_v39` ↔ `isScsV39`/`isEarV39`; `scs_3T2` ↔
  `scs3T2`; `IMAGE vv (:num)` ↔ `Set.range vv`; `periodic`/`periodic2` ↔
  `Periodic`/`Periodic2`; `psort`/`funlist_v39`/`funlistA_v39`/
  `ASSOCD_v39`/`cs_adj` ↔ LocalAuto1 twins; `sum` ↔ `setSum`.
- y-space functionals: `delta_y`/`dih_y`/`taum`/`delta_x4` ↔ the canonical
  `deltaY`/`dihY`/`taum`/`deltaX4` of `Kepler.Text.SphereKit` (DEDUP
  2026-09-19: were the `_p23` twins of LocalAuto23, carried because
  LocalAuto11's `_p11` lane clashed with LocalAuto1 via the
  PackingAuto18/20 `atn2` split and LocalAuto1+LocalAnchors clashed via
  `scsBasicV39`; the `taum` rename upgrades the opaque stub to the real
  body — every consumer here is `sorry`, so no proof exploited opacity);
  `ups_x`/`delta_x`/`delta`/`chi_msb` ↔ `upsX`/`deltaX`/`deltaP`/`chiMsb`
  (SphereKit, transitive through LocalAuto1); `azim_cycle` ↔
  `azimCycle_p18` (kept: the localization fan kit is not canonicalised
  yet); `y_of_x`/`quadratic_root_plus` ↔ `yOfX`/`quadraticRootPlus`
  (SphereKit, verbatim-equal bodies; DEDUP: were `yOfX`/
  `quadraticRootPlus`); `ineq` stays local as `ineqP38`;
  `EE` ↔ `ee`; `ITER f j` ↔ `f^[j]`; `tau_fun`/`tau3`/`rho_fun`/
  `rho_node1`/`convex_local_fan`/`generic`/`rho` ↔ LocalAuto1.
- The `_p19`/`_p14`/`_p13` lanes are NOT built in this checkout, so HOL
  functions with no built lean twin are carried as `_p38` EXTERNAL-ANCHOR
  stubs (`sorry` bodies): `sol_x`, `rhazim`, `enclosed`, `unit6`, `taud`,
  `taud_x`, `taum_x`, `tau_residual_x`, `flat_term_x`, `eulerA_x`,
  `cayleyR` (9 squared distances, curried in `x`), `cayleytr`, `delta`
  (6-arg Cayley–Menger), and the list `scs_terminal_v116`; each carries a
  `NEEDS:` marker naming the owning HOL lane. `abc_of_quadratic` is ported
  verbatim (plain formula, `abcOfQuadraticP38`). `muR`/
  `quad_cross_diag2_x` are defined (not stubbed), so `muR_ALT`/`muR_alt`/
  `quad_cross_diag2_x_cayleyR` are `rfl`.
- Source-comment artifacts: `quad_4680581274_delta_issue`/`_a`/`_y`
  carry a leading `// quad_nonlinear_v4 /` line and `_derived` an inline
  `// added Jun 28, 2014` / `// #0.616 - #0.11` — rendered per visible
  intent (anchor kept, commented constants dropped) and noted.
- `sorry` bodies carry `-- DISCHARGES:` naming the missing HOL inputs.
  LocalAuto37 (sibling wave) is NOT imported; overlap is resolved at the
  merge by deleting twins. `Kepler.Text.LocalAnchors` is NOT imported
  (its `scsBasicV39` twin clashes with LocalAuto1's, cf. LocalAuto18's
  merge note); the visible box shape of the anchor
  (`MainNonlinearTerminalV11`, LocalAnchors:49) is: `2 ≤ y1..y3 ≤ 2*h0`,
  `cstab ≤ y4 ≤ 3.915`, `y5 = y6 = 2`.
- LEDGER (proof-fill pass 2026-09-20): 13 of the sorried theorems
  DISCHARGED (statements untouched, proofs added in place, private
  `*_p38` helpers prefixed): `DIH_X_NN`, `DIH_Y_NN` (atn2 lower-bound
  helper `half_pi_add_atn2_nn_p38`), `tau3_sym` (dihV 2↔3 symmetry via
  `dihV_swap23_p38`), `taum_sym2` (dihY 2↔3 swap via `deltaX_swap23_p38`/
  `deltaX4_swap23_p38`/`dihY_swap23_p38`), `NONPARALLEL_BALL_ANNULUS40`,
  `_ALT`, `40_ALT` (local `< 4` aux `nonparallel_annulus4_p38` mirroring
  LocalAuto4's technique; `Collinear3` is definitional to the `Collinear`
  form), `is_ear_scs3` (def unfolding), `is_scs_funlist`,
  `is_scs_scs3`, `is_scs_ear_3603097872` (21-conjunct isScsV39 unfolding
  over the funlist kit: mod-reduction + `periodic2_mod_sym_reduce`),
  `REAL_WLOG_SQUARE_LEMMA`, `REAL_WLOG_SQUARE2_LEMMA` (rotation/
  reflection case bash). Remaining 52 theorem sorries are
  stub/certificate-bound: external anchors (`sol_x`, `rhazim`,
  `enclosed`, `cayleyR`, `taum_x`/`tau_residual_x`/`flat_term_x`,
  `scs_terminal_v116`), the dihV↔dih_y bridge (`DIHV_EQ_DIH_Y`; blocks
  `tau3_taum`, `tau3_taum_d/_dfun`, `taustar_taum*`), Cayley–Menger
  positivity (`DELTA_Y_POS_4POINTS`), the tau_fun fan characterization
  (blocks `tau_fun_azim`, `terminal_quad_lemma`, the `vv_*` fan bank),
  `SUM_INTER`'s junk hole, and the `main_nonlinear_terminal_v11` + LP
  registry bank (`OWZLKVY*`, `EAR_*`, `quad_4680581274_*`, `empty_3T2`,
  `delta_4680581274`, `ineq_5691615370_asym`, ...). Compile state:
  0 errors.
- LEDGER (proof-fill pass 2026-09-28): 8 further theorems DISCHARGED
  (statements untouched): `EE_vv`, `tau_fun_azim`, `vv_rho_node1`,
  `ITER_vv_rho_node1`, `vv_azim_le`, `convex_local_fan_azim_le_pi`,
  `delta_4680581274`, `terminal_quad_lemma`, over 16 new private helpers
  (mod-residue kit `nat_succ_mod_p38`/`nat_pred_mod_p38`/`cycle_*`, the
  `sigmaFan`/`azimInFan` cycle evaluations `cycle_sigma_fan_p38`/
  `cycle_azim_in_fan_p38`, the dart reindexing kit `cycle_dart_*_p38`,
  `setSum_lt4_p38`). Key observations: the cycle darts form a `k`-element
  set and `sigmaFan 0 univ E (vv i) (vv (i+1)) = vv (i + (k-1))` is a pure
  epsilon-uniqueness computation over `EE_vv`'s two-point edge set, so
  `tau_fun_azim` needs no fan geometry; `vv_azim_le`/
  `convex_local_fan_azim_le_pi` drop out of the `ConvexLocalFan` wedge/
  azimInFan conjuncts; `delta_4680581274` is the HOL proof's elementary
  two-variable residue (no LP); `terminal_quad_lemma` now composes
  `tau_fun_azim` with `dsv_J_empty`. Remaining 44 theorem sorries are all
  stub/anchor-bound, each annotated `BLOCKED:` at the site: the 14
  `_p38` def stubs; the `DIHV_EQ_DIH_Y` + `taum_dih_y` pair (blocks the
  `tau3_taum`/`taustar_taum` bank of 6); `Collect_geom.DELTA_POS_4POINTS`
  (`DELTA_Y_POS_4POINTS`); `LOCAL_FAN_RHO_NODE_PROS2` (blocks
  `PRIOR_TO_LESS_THAN_PI_LEMMA_ALT`, `IN_V_IMP_AZIM_LESS_PI_ALT`);
  `sum4_azim_fan`/`EGHNAVX` (TopologyFan/local_lemmas lanes; blocks
  `vv_split_azim`, `EGHNAVX1_ALT`, `vv_split_azim_generic`);
  `AZIM_LE_PI_EQ_DIHV` (unproven even at LocalAuto5:1788; blocks
  `vv_quad_split012/123/short`, contributes to `vv_enclosed4`);
  `enclosed4_lemma` (chi_msb dichotomy); `SUM_INTER`'s junk branch is
  FALSE as stated under the 0-on-infinite convention (annotated); and the
  `main_nonlinear_terminal_v11` + LP registry bank. Compile state:
  0 errors.
- AXIOM-FACE RECONCILIATION (bridge lane 2026-10-08, `#print axioms`
  measured): of the 2026-09-28 ledger items above, the Cayley–Menger
  positivity and the dihV↔dih_y bridge are discharged and clean —
  `DIH_Y_NN`, `DELTA_Y_POS_4POINTS`, `DIHV_EQ_DIH_Y_4PT`, `DIHV_NN_4PT`
  all measure `[propext, Classical.choice, Quot.sound]` (sorryAx-free),
  and the `LocalAuto38Bridge` twins (`DIH_Y_NN_B`/`DELTA_Y_POS_4POINTS_B`/
  `DIHV_EQ_DIH_Y_4PT_B`/`DIHV_NN_4PT_B`) measure the same; 33 literal
  `sorry` sites remain (stub/anchor/certificate debt as led above).  For
  the PA21 consumer: `GAMMAX_GAMMA2_X`'s measured `sorryAx` taint does NOT
  route through this module or the Bridge — see the Bridge header
  RECONCILIATION (it enters via PA21's own `MCELL2_*` consumers).
-/

import Kepler.Text.PackingAuto2
import Kepler.Text.LocalAuto1
import Kepler.Text.LocalAuto4
import Kepler.Text.SphereKit
import Kepler.Text.TopologyFan
import Kepler.Text.AzimBridge
import Kepler.Text.LocalAuto5
import Kepler.Text.IneqClosureDefs
import Kepler.Text.PackingAuto12
import Kepler.Text.PackingAuto18
import Kepler.Text.LocalAuto21Kit
import Mathlib

set_option maxHeartbeats 5000000

namespace Kepler.Text

open Kepler.Geom Set Classical

-- MOVED 2026-11-12 (dagcut-w2 DEF-FIX wave, user ruling ②a): `azimCycle_p18`
-- moved verbatim from LocalAuto18 (was LA18:128-136) to cut the DAG edge
-- LA38 → LA18 (`azimCycle_p18` was the only LA18 decl consumed here).
-- Name, statement and body are byte-identical; LA18 keeps consuming it via
-- its `import LocalAuto21` (LA21 → LA38 reaches this def transitively).
/-- HOL `azim_cycle` (sphere.hl:414). Verbatim twin of `azimCycle_p2`.
NEEDS: merge. -/
noncomputable def azimCycle_p18 (W : Set V3) (v w p : V3) : V3 :=
  if W ⊆ {p} then p
  else
    Classical.epsilon fun u : V3 => u ≠ p ∧ u ∈ W ∧ ∀ q ∈ W, q ≠ p →
      azim v w p u < azim v w p q ∨
        azim v w p u = azim v w p q ∧
          ‖projection (u - v) (w - v)‖ ≤ ‖projection (q - v) (w - v)‖


/-! ## Section 0: `_p38` external-anchor kit -/

/-- NEEDS: sphere.hl `sol_x` (solid angle on squared lengths; body lives in
the unported sphere-kit lane). -/
noncomputable def solXP38 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ := sorry

/-- NEEDS: sphere.hl `rhazim` (`rho_fun`-weighted azimutal mean; body lives
in the unported rhazim lane). -/
noncomputable def rhazimP38 (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ := sorry

/-- NEEDS: vol_defs lane `unit6` (6-arg unit-volume functional). -/
noncomputable def unit6P38 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ := sorry

/-- HOL `taud` (nonlin_def.hl:406; the `_p19` twin `taudP19` is built at
LocalAuto19:122): **alias of `LocalAuto1.taud_t11`** (verbatim body), per
DEF-FIX charter `docs/def-fix-charters/tauxkit-realify/`. -/
noncomputable def taudP38 (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ := taud_t11 y1 y2 y3 y4 y5 y6

/-- HOL `taud_x` (nonlin_def.hl:413): **alias of `LocalAuto1.taudX_t11`**
(verbatim body, already in-tree), per DEF-FIX charter
`docs/def-fix-charters/tauxkit-realify/`. -/
noncomputable def taudXP38 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ := taudX_t11 x1 x2 x3 x4 x5 x6

/-- HOL `taum_x` (sphere.hl:827): **alias of `LocalAuto1.taumX_t11`** (verbatim
body, already in-tree), per DEF-FIX charter
`docs/def-fix-charters/tauxkit-realify/`. -/
noncomputable def taumXP38 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ := taumX_t11 x1 x2 x3 x4 x5 x6

/-- HOL `tau_residual_x` (nonlin_def.hl:181): **alias of
`LocalAuto1.tauResidualX_t11`** (verbatim body), per DEF-FIX charter
`docs/def-fix-charters/tauxkit-realify/`. -/
noncomputable def tauResidualXP38 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ := tauResidualX_t11 x1 x2 x3 x4 x5 x6

/-- HOL `flat_term_x` (sphere.hl:825): **alias of `LocalAuto1.flatTermX_t11`**
(verbatim body), per DEF-FIX charter
`docs/def-fix-charters/tauxkit-realify/`. -/
noncomputable def flatTermXP38 (x : ℝ) : ℝ := flatTermX_t11 x

/-- NEEDS: sphere.hl `eulerA_x` (the `_p19` twin is not built here). -/
noncomputable def eulerAXP38 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ := sorry

/-- HOL `cayleyR` (sphere.hl / leg/cayleyR_def.hl:32): **alias of
`IneqClosureDefs.cayleyR` curried in the 10th Cayley parameter** (verbatim
body, already in-tree), per DEF-FIX charter
`docs/def-fix-charters/enclosed4-anchor/`. -/
noncomputable def cayleyRP38 (x12 x13 x14 x15 x23 x24 x25 x34 x35 : ℝ) :
    ℝ → ℝ := fun x45 => cayleyR x12 x13 x14 x15 x23 x24 x25 x34 x35 x45

/-- NEEDS: sphere.hl `cayleytr` (Cayley trace functional). -/
noncomputable def cayleytrP38 (x12 x13 x14 x15 x23 x24 x25 x34 x35 x : ℝ) :
    ℝ := sorry

/- DEDUP (2026-09-19, atn2 merge plan §5.30): the `dih_x` stub `dihXP38`
is deleted; its use site uses SphereKit's real-body `dihXf` instead (the
only statement consumer, `DIH_X_NN`, is `sorry`, so nothing exploited the
stub's opacity). -/

/-- NEEDS: sphere.hl `tauq` (9-arg tau of a quad; the `_p11` twin is not
importable here). -/
noncomputable def tauqP38 (y1 y2 y3 y4 y5 y6 y7 y8 y9 : ℝ) : ℝ := sorry

/- DEDUP (2026-09-19, atn2 merge plan §5.30): the stub `delta4YP38` and
the verbatim-formula defs `yOfXP38`/`quadraticRootPlusP38` are deleted;
their use sites use SphereKit's `delta4Y` (stub → real body; the only
consumer, `quad_4680581274_y`, is `sorry`), `yOfX` and
`quadraticRootPlus` (verbatim-equal bodies). `taumXP38` above STAYS: its
canonical home `taumX` (`taum_x`) is not hosted by `Kepler.Text.SphereKit`
yet (EXTERNAL-ANCHOR, plan §1.2). -/

/-- HOL `ineq` (Sphere.ineq; verbatim renderer). -/
def ineqP38 : List (ℝ × ℝ × ℝ) → Prop → Prop
  | [], u => u
  | (p, x, q) :: t, u => x < p ∨ q < x ∨ ineqP38 t u

/-- HOL `abc_of_quadratic` (sphere.hl:59): coefficients of the quadratic
interpolant through `f` at `0, ±1` (verbatim; the `_p19` twin is not built
in this checkout). -/
noncomputable def abcOfQuadraticP38 (f : ℝ → ℝ) : ℝ × ℝ × ℝ :=
  ((f 1 + f (-1)) / 2 - f 0, (f 1 - f (-1)) / 2, f 0)

/-- HOL `muR` (nonlin_def.hl), defined as the `cayleyR` composite — hence
`muR_ALT`/`muR_alt` are `rfl`. -/
noncomputable def muRP38 (y1 y2 y3 y4 y5 y6 y7 y8 y9 : ℝ) : ℝ → ℝ :=
  cayleyRP38 (y6 * y6) (y5 * y5) (y1 * y1) (y7 * y7) (y4 * y4) (y2 * y2)
    (y8 * y8) (y3 * y3) (y9 * y9)

/-- HOL `enclosed` (leg/enclosed_def.hl:22-24): sqrt of the +root of the
quadratic interpolant of `muR`.  **DEF-FIX charter
`docs/def-fix-charters/enclosed4-anchor/`** (declaration moved below
`muRP38` to resolve the forward reference; name/signature unchanged). -/
noncomputable def enclosedP38 (y1 y2 y3 y4 y5 y6 y7 y8 y9 : ℝ) : ℝ :=
  Real.sqrt (quadraticRootPlus
    (abcOfQuadraticP38 (muRP38 y1 y2 y3 y4 y5 y6 y7 y8 y9)).1
    (abcOfQuadraticP38 (muRP38 y1 y2 y3 y4 y5 y6 y7 y8 y9)).2.1
    (abcOfQuadraticP38 (muRP38 y1 y2 y3 y4 y5 y6 y7 y8 y9)).2.2)

/-- HOL `quad_cross_diag2_x` (nonlin_def.hl): `sqrt` of the `+` root of the
quadratic interpolant of the cross Cayley — hence
`quad_cross_diag2_x_cayleyR` is `rfl`. -/
noncomputable def quadCrossDiag2XP38 (x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : ℝ :=
  let a := (abcOfQuadraticP38 (cayleyRP38 x3 x2 x1 x7 x4 x5 x8 x6 x9)).1
  let b := (abcOfQuadraticP38 (cayleyRP38 x3 x2 x1 x7 x4 x5 x8 x6 x9)).2.1
  let c := (abcOfQuadraticP38 (cayleyRP38 x3 x2 x1 x7 x4 x5 x8 x6 x9)).2.2
  Real.sqrt (quadraticRootPlus a b c)

/-- HOL `scs_terminal_v116` (local-fan chapter lane): the terminal SCS case
list consumed by `BBs_terminal`. -/
noncomputable def scsTerminalV116_p38 : List ScsV39 := sorry

/-! ## Section A: numerics and x-space basics (terminal.hl:51-183) -/

/-- Helper (proved here 2026-09-20): on the nonnegative first-argument
half-plane `atn2` is bounded below by `-π/2` (the `|y| < x` arctan branch,
the `0 < y` branch, the `y < 0` branch with `x / y ≤ 0`, and the `π` junk
branch). -/
private theorem half_pi_add_atn2_nn_p38 {x y : ℝ} (hx : 0 ≤ x) :
    (0 : ℝ) ≤ Real.pi / 2 + atn2 x y := by
  rw [atn2]
  split
  · have h := Real.neg_pi_div_two_lt_arctan (y / x)
    linarith
  split
  · have h := Real.arctan_lt_pi_div_two (x / y)
    linarith [Real.pi_pos, h]
  split
  · have hxy : x / y ≤ 0 := by
      refine div_nonpos_of_nonneg_of_nonpos hx ?_
      linarith
    have h1 : Real.arctan (x / y) ≤ 0 := Real.arctan_le_zero.mpr hxy
    linarith
  · have h := Real.pi_pos
    linarith

/-- Helper (proved here 2026-09-20): the 2↔3 slot swap of `delta_x`
(= LocalAuto19 `deltaX_swap_p19`, which is not on this import lane). -/
private theorem deltaX_swap23_p38 (a b c d e f : ℝ) :
    deltaX a b c d e f = deltaX a c b d f e := by
  simp only [deltaX]; ring

/-- Helper (proved here 2026-09-20): the 2↔3 slot swap of `delta_x4`. -/
private theorem deltaX4_swap23_p38 (a b c d e f : ℝ) :
    deltaX4 a b c d e f = deltaX4 a c b d f e := by
  simp only [deltaX4]; ring

/-- Helper (proved here 2026-09-20): `dih_y` is invariant under swapping the
2nd/3rd (and correspondingly 5th/6th) slots — the same dihedral edge, other
two vertices exchanged. -/
private theorem dihY_swap23_p38 (a b c d e f : ℝ) :
    dihY a b c d e f = dihY a c b d f e := by
  show Real.pi / 2 + atn2 _ _ = Real.pi / 2 + atn2 _ _
  rw [deltaX_swap23_p38, deltaX4_swap23_p38]

/-- Helper (proved here 2026-09-20): `dihV` is invariant under swapping the
two face vertices (the projected wedge angle is symmetric). -/
private theorem dihV_swap23_p38 (w0 w1 w2 w3 : V3) :
    dihV w0 w1 w2 w3 = dihV w0 w1 w3 w2 := by
  have hflip : ∀ u w : V3, arcV 0 u w = arcV 0 w u := by
    intro u w
    simp only [arcV, dist_zero_right]
    congr 1
    simp [dotProduct_comm, mul_comm]
  simp only [dihV, hflip]

/-- HOL `sqrt8_flyspeck` (terminal.hl:51). -/
theorem sqrt8_flyspeck :
    (2.828427 : ℝ) < Real.sqrt 8 ∧ Real.sqrt 8 < 2.828428 := by
  have hprem : (2.828427 : ℝ) ^ 2 < 8 := by norm_num
  have hfin : (8 : ℝ) < (2.828428 : ℝ) ^ 2 := by norm_num
  constructor
  · exact (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 2.828427)).mpr hprem
  · exact (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2.828428)).mpr hfin

/-- HOL `sol_x_nn` (terminal.hl:60). -/
theorem sol_x_nn :
    ∀ x1 x2 x3 x4 x5 x6 : ℝ,
      0 < x1 → 0 < x2 → 0 < x3 →
      0 < upsX x1 x2 x6 → 0 < upsX x2 x3 x4 → 0 < upsX x1 x3 x5 →
      0 < eulerAXP38 x1 x2 x3 x4 x5 x6 →
      0 < deltaX x1 x2 x3 x4 x5 x6 →
      0 < solXP38 x1 x2 x3 x4 x5 x6 := by
  intro x1 x2 x3 x4 x5 x6 _ _ _ _ _ _ _ _
  sorry -- DISCHARGES: sphere.hl sol_x positivity chain (deep analysis)
  -- BLOCKED: solXP38 stub (sphere.hl body unported; external anchor).

/-- HOL `DIH_X_NN` (terminal.hl:85). -/
theorem DIH_X_NN :
    ∀ x1 x2 x3 x4 x5 x6 : ℝ,
      0 < x1 → 0 ≤ deltaX x1 x2 x3 x4 x5 x6 →
      0 ≤ dihXf x1 x2 x3 x4 x5 x6 := by
  intro x1 x2 x3 x4 x5 x6 _ _
  show 0 ≤ Real.pi / 2 + atn2
      (Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6))
      (-(deltaX4 x1 x2 x3 x4 x5 x6))
  exact half_pi_add_atn2_nn_p38 (Real.sqrt_nonneg _)

/-- HOL `DIH_Y_NN` (terminal.hl:114). -/
theorem DIH_Y_NN :
    ∀ y1 y2 y3 y4 y5 y6 : ℝ,
      0 < y1 → 0 ≤ deltaY y1 y2 y3 y4 y5 y6 →
      0 ≤ dihY y1 y2 y3 y4 y5 y6 := by
  intro y1 y2 y3 y4 y5 y6 _ _
  show 0 ≤ Real.pi / 2 + atn2
      (Real.sqrt (4 * (y1 * y1) * deltaX (y1 * y1) (y2 * y2) (y3 * y3)
        (y4 * y4) (y5 * y5) (y6 * y6)))
      (-(deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)))
  exact half_pi_add_atn2_nn_p38 (Real.sqrt_nonneg _)

/-- HOL `RHO_LB` (terminal.hl:130). -/
theorem RHO_LB (y : ℝ) (hy : (2 : ℝ) ≤ y) : 1 ≤ rho y := by
  have h1 : Real.arccos (1 / 2) = Real.pi / 3 := by
    have hcos : Real.cos (Real.pi / 3) = 1 / 2 := by
      norm_num [Real.cos_pi_div_three]
    rw [← hcos]
    exact Real.arccos_cos (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])
  have h2 : Real.arccos (1 / 2) < Real.arccos (1 / 3) :=
    Real.arccos_lt_arccos (by norm_num : (-1 : ℝ) ≤ 1 / 3)
      (by norm_num : (1 : ℝ) / 3 < 1 / 2) (by norm_num : (1 : ℝ) / 2 ≤ 1)
  rw [h1] at h2
  have hsol0 : (0 : ℝ) < sol0 := sub_pos.mpr (by linarith)
  have hd : (0 : ℝ) < 2 * h0 - 2 := by norm_num [h0]
  have hpos : 0 ≤ (y - 2) * (sol0 / Real.pi) / (2 * h0 - 2) :=
    div_nonneg
      (mul_nonneg (sub_nonneg.mpr hy)
        (div_nonneg (le_of_lt hsol0) (le_of_lt Real.pi_pos)))
      (le_of_lt hd)
  rw [rho]
  linarith

/-- HOL `DIH_Y_LT_RHAZIM` (terminal.hl:149). -/
theorem DIH_Y_LT_RHAZIM :
    ∀ y1 y2 y3 y4 y5 y6 : ℝ,
      2 ≤ y1 → 0 ≤ deltaY y1 y2 y3 y4 y5 y6 →
      dihY y1 y2 y3 y4 y5 y6 ≤ rhazimP38 y1 y2 y3 y4 y5 y6 := by
  intro y1 y2 y3 y4 y5 y6 _ _
  sorry -- DISCHARGES: rhazimP38 body (external anchor)
  -- BLOCKED: rhazimP38 stub (sphere.hl rhazim body unported).

/-- HOL `taum_taum_x` (terminal.hl:169): `taum` is `y_of_x taum_x`
(`taum_123` 形 + `sqrtxx`; the DEF-FIX alias `taumXP38` unfolds to the
`_t11` kit, LocalAuto38:184). -/
theorem taum_taum_x :
    ∀ y1 y2 y3 y4 y5 y6 : ℝ, 0 ≤ y1 → 0 ≤ y2 → 0 ≤ y3 → 0 ≤ y4 → 0 ≤ y5 →
      0 ≤ y6 →
      taum y1 y2 y3 y4 y5 y6 = yOfX taumXP38 y1 y2 y3 y4 y5 y6 := by
  intro y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6
  have e1 : Real.sqrt (y1 * y1) = y1 := Real.sqrt_mul_self h1
  have e2 : Real.sqrt (y2 * y2) = y2 := Real.sqrt_mul_self h2
  have e3 : Real.sqrt (y3 * y3) = y3 := Real.sqrt_mul_self h3
  have e4 : Real.sqrt (y4 * y4) = y4 := Real.sqrt_mul_self h4
  have e5 : Real.sqrt (y5 * y5) = y5 := Real.sqrt_mul_self h5
  have e6 : Real.sqrt (y6 * y6) = y6 := Real.sqrt_mul_self h6
  unfold taum solY lnazim yOfX taumXP38 taumX_t11 rhazim2_t11 rotate3_t11
    node2Y_t11 rhazim_t11 rhoICD_t11
  rw [e1, e2, e3, e4, e5, e6]
  ring

/-! ## Section B: the scs record kit (terminal.hl:184-309) -/

/-- HOL `BBs_terminal` (terminal.hl:184): the terminal SCS case bank. -/
theorem BBs_terminal :
    ∀ s ∈ scsTerminalV116_p38, ∀ vv : ℕ → V3, BBsV39 s vv → 0 ≤ taustarV39 s vv := by
  intro s _ _
  sorry -- DISCHARGES: the scs_terminal_v116 case list (local-fan lane anchor)
  -- BLOCKED: scsTerminalV116_p38 stub (the 116-case list, unported).

/-- HOL `scs_unadorned_explicit` (terminal.hl:186). -/
theorem scs_unadorned_explicit :
    (∀ k d a b, (mkUnadornedV39 k d a b).k = k) ∧
    (∀ k d a b, (mkUnadornedV39 k d a b).d = d) ∧
    (∀ k d a b, (mkUnadornedV39 k d a b).a = a) ∧
    (∀ k d a b, (mkUnadornedV39 k d a b).am = a) ∧
    (∀ k d a b, (mkUnadornedV39 k d a b).b = b) ∧
    (∀ k d a b, (mkUnadornedV39 k d a b).bm = b) ∧
    (∀ k d a b, (mkUnadornedV39 k d a b).J = fun _ _ => False) ∧
    (∀ k d a b, (mkUnadornedV39 k d a b).lo = fun _ => False) ∧
    (∀ k d a b, (mkUnadornedV39 k d a b).hi = fun _ => False) ∧
    (∀ k d a b, (mkUnadornedV39 k d a b).str = fun _ => False) :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl,
   fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl,
   fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

/-- HOL `UNADORNED_NOT_EAR` (terminal.hl:213). -/
theorem UNADORNED_NOT_EAR (k : ℕ) (d : ℝ) (a b : ℕ → ℕ → ℝ) :
    ¬ isEarV39 (mkUnadornedV39 k d a b) := by
  intro h
  obtain ⟨-, -, -, -, -, ⟨i, hi, -⟩⟩ := h
  have h1 : (i : ℕ) ∈ {j | j < 3 ∧ (mkUnadornedV39 k d a b).J j (j + 1)} := by
    rw [hi]
    exact Set.mem_singleton i
  simp [mkUnadornedV39] at h1

/-- HOL `dsv_unadorned` (terminal.hl:223). -/
theorem dsv_unadorned (k : ℕ) (d : ℝ) (a b : ℕ → ℕ → ℝ) (vv : ℕ → V3) :
    dsvV39 (mkUnadornedV39 k d a b) vv = d := dsv_J_empty _ _ rfl

/-- `setSum` positive unfolding. -/
private theorem setSumDifpos_p38 {α : Type*} {s : Set α} (g : α → ℝ)
    (h : s.Finite) : setSum s g = ∑ w ∈ h.toFinset, g w := by
  unfold setSum
  split
  · rfl
  · exact absurd h (by assumption)

/-- `setSum` negative unfolding (junk = 0, the HOL `sum` convention). -/
private theorem setSumDifneg_p38 {α : Type*} {s : Set α} (g : α → ℝ)
    (h : ¬s.Finite) : setSum s g = 0 := by
  unfold setSum
  split
  · exact absurd ‹s.Finite› h
  · rfl

/-- HOL `SUM_INTER` (terminal.hl:233). Under the project `setSum` junk
convention (0 on infinite sets, PackingAuto2.lean:124) the unconditional HOL
statement is FALSE (counterexample `A = univ, B = {0}, f = const 1`: LHS 1,
RHS 0) — HOL's `sum` is support-based while the port's `setSum` is set-based.
Every Flyspeck use site keeps `A` finite, so the `A.Finite` premise is the
faithful repair (counterexample machine-verified in the statement-fix
proposal round's scratch module). -/
theorem SUM_INTER {α : Type*} (A B : Set α) (f : α → ℝ) (hA : A.Finite) :
    setSum (A ∩ B) f = setSum A (fun i => if i ∈ B then f i else 0) := by
  by_cases hAB : (A ∩ B).Finite
  · rw [setSumDifpos_p38 f hAB]
    rw [setSumDifpos_p38 (fun i => if i ∈ B then f i else 0) hA]
    have hsub : hAB.toFinset ⊆ hA.toFinset := by
      intro w hw
      rw [Set.Finite.mem_toFinset] at hw ⊢
      exact hw.1
    have h0 : ∀ w ∈ hA.toFinset, w ∉ hAB.toFinset →
        (if w ∈ B then f w else 0) = 0 := by
      intro w hAw hw
      rw [if_neg (fun hB => hw ((Set.Finite.mem_toFinset hAB).mpr
        ⟨(Set.Finite.mem_toFinset hA).mp hAw, hB⟩))]
    have key : ∑ w ∈ hAB.toFinset, f w =
        ∑ w ∈ hAB.toFinset, (if w ∈ B then f w else 0) := by
      apply Finset.sum_congr rfl
      intro w hw
      rw [Set.Finite.mem_toFinset] at hw
      rw [if_pos hw.2]
    rw [key, Finset.sum_subset hsub h0]
  · exact absurd (Set.Finite.subset hA Set.inter_subset_left) hAB

/-- Helper for `dsv_fun3`/`taustar3_fun`: the k = 3 edge set, expanded over
`{0, 1, 2}` (the trailing `+ &0` is verbatim from the source). -/
private theorem setSum3_p38 (f : ℕ → ℕ → Prop) (vv : ℕ → V3) :
    setSum {i : ℕ | i < 3 ∧ f i (i + 1)}
        (fun i => cstab - dist (vv i) (vv (i + 1))) =
      (if f 0 1 then cstab - dist (vv 0) (vv 1) else 0) +
      (if f 1 2 then cstab - dist (vv 1) (vv 2) else 0) +
      (if f 2 3 then cstab - dist (vv 2) (vv 3) else 0) + 0 := by
  have hsub : {i : ℕ | i < 3 ∧ f i (i + 1)} ⊆ {0, 1, 2} := by
    intro x hx
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases x with _ | _ | _ | x <;> simp_all <;> omega
  have hfin : ({i : ℕ | i < 3 ∧ f i (i + 1)} : Set ℕ).Finite :=
    Set.Finite.subset (Set.toFinite ({0, 1, 2} : Set ℕ)) hsub
  rw [setSumDifpos_p38 _ hfin]
  have hfinsub : hfin.toFinset ⊆ ({0, 1, 2} : Finset ℕ) := by
    intro x hx
    rw [Set.Finite.mem_toFinset] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases x with _ | _ | _ | x <;> simp_all <;> omega
  have h0 : ∀ x ∈ ({0, 1, 2} : Finset ℕ), x ∉ hfin.toFinset →
      (if x ∈ ({i : ℕ | i < 3 ∧ f i (i + 1)} : Set ℕ) then
        (fun i => cstab - dist (vv i) (vv (i + 1))) x else 0) = 0 := by
    intro x _ hx
    exact if_neg (fun hm => hx ((Set.Finite.mem_toFinset hfin).mpr hm))
  have key : ∑ w ∈ hfin.toFinset,
      (fun i => cstab - dist (vv i) (vv (i + 1))) w =
      ∑ w ∈ hfin.toFinset,
        (if w ∈ ({i : ℕ | i < 3 ∧ f i (i + 1)} : Set ℕ) then
          (fun i => cstab - dist (vv i) (vv (i + 1))) w else 0) := by
    apply Finset.sum_congr rfl
    intro w hw
    rw [Set.Finite.mem_toFinset] at hw
    exact (if_pos hw).symm
  rw [key, Finset.sum_subset hfinsub h0]
  simp [Set.mem_setOf_eq]
  ring

/-- Helper for `dsv_fun4`: the k = 4 edge set over `{0, 1, 2, 3}`. -/
private theorem setSum4_p38 (f : ℕ → ℕ → Prop) (vv : ℕ → V3) :
    setSum {i : ℕ | i < 4 ∧ f i (i + 1)}
        (fun i => cstab - dist (vv i) (vv (i + 1))) =
      (if f 0 1 then cstab - dist (vv 0) (vv 1) else 0) +
      (if f 1 2 then cstab - dist (vv 1) (vv 2) else 0) +
      (if f 2 3 then cstab - dist (vv 2) (vv 3) else 0) +
      (if f 3 4 then cstab - dist (vv 3) (vv 4) else 0) + 0 := by
  have hsub : {i : ℕ | i < 4 ∧ f i (i + 1)} ⊆ {0, 1, 2, 3} := by
    intro x hx
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases x with _ | _ | _ | _ | x <;> simp_all <;> omega
  have hfin : ({i : ℕ | i < 4 ∧ f i (i + 1)} : Set ℕ).Finite :=
    Set.Finite.subset (Set.toFinite ({0, 1, 2, 3} : Set ℕ)) hsub
  rw [setSumDifpos_p38 _ hfin]
  have hfinsub : hfin.toFinset ⊆ ({0, 1, 2, 3} : Finset ℕ) := by
    intro x hx
    rw [Set.Finite.mem_toFinset] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases x with _ | _ | _ | _ | x <;> simp_all <;> omega
  have h0 : ∀ x ∈ ({0, 1, 2, 3} : Finset ℕ), x ∉ hfin.toFinset →
      (if x ∈ ({i : ℕ | i < 4 ∧ f i (i + 1)} : Set ℕ) then
        (fun i => cstab - dist (vv i) (vv (i + 1))) x else 0) = 0 := by
    intro x _ hx
    exact if_neg (fun hm => hx ((Set.Finite.mem_toFinset hfin).mpr hm))
  have key : ∑ w ∈ hfin.toFinset,
      (fun i => cstab - dist (vv i) (vv (i + 1))) w =
      ∑ w ∈ hfin.toFinset,
        (if w ∈ ({i : ℕ | i < 4 ∧ f i (i + 1)} : Set ℕ) then
          (fun i => cstab - dist (vv i) (vv (i + 1))) w else 0) := by
    apply Finset.sum_congr rfl
    intro w hw
    rw [Set.Finite.mem_toFinset] at hw
    exact (if_pos hw).symm
  rw [key, Finset.sum_subset hfinsub h0]
  simp [Set.mem_setOf_eq]
  ring

/-- HOL `dsv_fun3` (terminal.hl:250). -/
theorem dsv_fun3 (d : ℝ) (a a' b' b : ℕ → ℕ → ℝ) (f : ℕ → ℕ → Prop)
    (s s' s'' : ℕ → Prop)
    (vv : ℕ → V3) :
    dsvV39 (ScsV39.mk 3 d a a' b' b f s s' s'') vv =
      d + 0.1 * (if isEarV39 (ScsV39.mk 3 d a a' b' b f s s' s'') then 1 else -1) *
        ((if f 0 1 then cstab - dist (vv 0) (vv 1) else 0) +
        (if f 1 2 then cstab - dist (vv 1) (vv 2) else 0) +
        (if f 2 3 then cstab - dist (vv 2) (vv 3) else 0) + 0) := by
  simp only [dsvV39, ScsV39.mk]
  rw [setSum3_p38 f vv]

/-- HOL `dsv_fun4` (terminal.hl:276). -/
theorem dsv_fun4 (d : ℝ) (a a' b' b : ℕ → ℕ → ℝ) (f : ℕ → ℕ → Prop)
    (s s' s'' : ℕ → Prop)
    (vv : ℕ → V3) :
    dsvV39 (ScsV39.mk 4 d a a' b' b f s s' s'') vv =
      d - 0.1 * ((if f 0 1 then cstab - dist (vv 0) (vv 1) else 0) +
        (if f 1 2 then cstab - dist (vv 1) (vv 2) else 0) +
        (if f 2 3 then cstab - dist (vv 2) (vv 3) else 0) +
        (if f 3 4 then cstab - dist (vv 3) (vv 4) else 0) + 0) := by
  have hear : ¬ isEarV39 (ScsV39.mk 4 d a a' b' b f s s' s'') := by
    intro h
    obtain ⟨-, -, h3, -, -, -⟩ := h
    simp [ScsV39.mk] at h3
  simp only [dsvV39, ScsV39.mk, if_neg hear]
  rw [setSum4_p38 f vv]
  ring

/-- HOL `IMAGE_SUBSET_IN` (terminal.hl:302). -/
theorem IMAGE_SUBSET_IN {α β : Type*} (f : α → β) (A : Set α) (B : Set β) :
    f '' A ⊆ B ↔ ∀ a, a ∈ A → f a ∈ B := image_subset_iff

/-- HOL `taustar3` (terminal.hl:310): the k = 3 BB-minimality transfer. -/
theorem taustar3 (d : ℝ) (a b : ℕ → ℕ → ℝ)
    (h : ∀ v0 v1 v2 : V3, 2 ≤ ‖v0‖ → ‖v0‖ ≤ 2 * h0 → 2 ≤ ‖v1‖ →
      ‖v1‖ ≤ 2 * h0 → 2 ≤ ‖v2‖ → ‖v2‖ ≤ 2 * h0 →
      a 0 1 ≤ dist v0 v1 → dist v0 v1 ≤ b 0 1 → a 1 2 ≤ dist v1 v2 →
      dist v1 v2 ≤ b 1 2 → a 0 2 ≤ dist v0 v2 → dist v0 v2 ≤ b 0 2 →
      d ≤ tau3 v0 v1 v2)
    (vv : ℕ → V3) (hbb : BBsV39 (mkUnadornedV39 3 d a b) vv) :
    0 ≤ taustarV39 (mkUnadornedV39 3 d a b) vv := by
  have hk : (mkUnadornedV39 3 d a b).k ≤ 3 := Nat.le_refl _
  rw [taustarV39]
  show 0 ≤ tau3 (vv 0) (vv 1) (vv 2) - dsvV39 (mkUnadornedV39 3 d a b) vv
  rw [dsv_J_empty _ _ rfl, sub_nonneg]
  obtain ⟨hrange, -, hdij, -⟩ := hbb
  have hmem : ∀ i : ℕ, 2 ≤ ‖vv i‖ ∧ ‖vv i‖ ≤ 2 * h0 := by
    intro i
    have hi := hrange (Set.mem_range_self i)
    rw [ballAnnulus, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball,
      dist_zero_right] at hi
    exact ⟨le_of_not_gt hi.2, hi.1⟩
  exact h (vv 0) (vv 1) (vv 2) (hmem 0).1 (hmem 0).2 (hmem 1).1 (hmem 1).2
    (hmem 2).1 (hmem 2).2 (hdij 0 1).1 (hdij 0 1).2 (hdij 1 2).1 (hdij 1 2).2
    (hdij 0 2).1 (hdij 0 2).2

/-- HOL `taustar3_fun` (terminal.hl:339): the `scs_v39`-form variant with
the ear-dsv correction carried through the hypothesis. -/
theorem taustar3_fun (d : ℝ) (a b : ℕ → ℕ → ℝ) (f : ℕ → ℕ → Prop)
    (h : ∀ v0 v1 v2 : V3, 2 ≤ ‖v0‖ → ‖v0‖ ≤ 2 * h0 → 2 ≤ ‖v1‖ →
      ‖v1‖ ≤ 2 * h0 → 2 ≤ ‖v2‖ → ‖v2‖ ≤ 2 * h0 →
      a 0 1 ≤ dist v0 v1 → dist v0 v1 ≤ b 0 1 → a 1 2 ≤ dist v1 v2 →
      dist v1 v2 ≤ b 1 2 → a 0 2 ≤ dist v0 v2 → dist v0 v2 ≤ b 0 2 →
      d + 0.1 * (if isEarV39 (ScsV39.mk 3 d a a b b f (fun _ => False)
          (fun _ => False) (fun _ => False)) then 1 else -1) *
        ((if f 0 1 then cstab - dist v0 v1 else 0) +
        (if f 1 2 then cstab - dist v1 v2 else 0) +
        (if f 2 3 then cstab - dist v2 v0 else 0) + 0) ≤ tau3 v0 v1 v2)
    (vv : ℕ → V3) (hbb : BBsV39 (ScsV39.mk 3 d a a b b f (fun _ => False)
      (fun _ => False) (fun _ => False)) vv) :
    0 ≤ taustarV39 (ScsV39.mk 3 d a a b b f (fun _ => False) (fun _ => False)
      (fun _ => False)) vv := by
  rw [taustarV39]
  show 0 ≤ tau3 (vv 0) (vv 1) (vv 2) - dsvV39 (ScsV39.mk 3 d a a b b f
    (fun _ => False) (fun _ => False) (fun _ => False)) vv
  rw [sub_nonneg]
  obtain ⟨hrange, hper, hdij, -⟩ := hbb
  have hmem : ∀ i : ℕ, 2 ≤ ‖vv i‖ ∧ ‖vv i‖ ≤ 2 * h0 := by
    intro i
    have hi := hrange (Set.mem_range_self i)
    rw [ballAnnulus, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball,
      dist_zero_right] at hi
    exact ⟨le_of_not_gt hi.2, hi.1⟩
  have h3 : vv 3 = vv 0 := by simpa using hper 0
  have hdsv : dsvV39 (ScsV39.mk 3 d a a b b f (fun _ => False) (fun _ => False)
      (fun _ => False)) vv = d + 0.1 *
      (if isEarV39 (ScsV39.mk 3 d a a b b f (fun _ => False) (fun _ => False)
        (fun _ => False)) then 1 else -1) *
      ((if f 0 1 then cstab - dist (vv 0) (vv 1) else 0) +
      (if f 1 2 then cstab - dist (vv 1) (vv 2) else 0) +
      (if f 2 3 then cstab - dist (vv 2) (vv 0) else 0) + 0) := by
    simp only [dsvV39]
    rw [setSum3_p38 f vv]
    simp only [h3]
  have hpre := h (vv 0) (vv 1) (vv 2) (hmem 0).1 (hmem 0).2 (hmem 1).1 (hmem 1).2
    (hmem 2).1 (hmem 2).2 (hdij 0 1).1 (hdij 0 1).2 (hdij 1 2).1 (hdij 1 2).2
    (hdij 0 2).1 (hdij 0 2).2
  rw [hdsv]
  linarith

/-! ## Section C: annulus non-collinearity and the tau3 transfer bank
(terminal.hl:383-683) -/

/-- Helper (proved here 2026-09-20, mirroring LocalAuto4's private
`nonparallel_ball_annulus_aux` with the `< 4` upper bound the terminal bank
needs): two annulus points at vector distance `< 4` cannot be collinear with
the origin — same direction collapses `‖v - w‖` to `≤ 2 * h0 - 2 < 2`,
opposite direction blows it up to `≥ 4`. -/
private theorem nonparallel_annulus4_p38 {v w : V3} (hv : v ∈ ballAnnulus)
    (hw : w ∈ ballAnnulus) (h2 : 2 ≤ ‖v - w‖) (h4 : ‖v - w‖ < 4) :
    ¬ Collinear ℝ ({0, v, w} : Set V3) := by
  obtain ⟨hv2, hvu⟩ := ballAnnulus_norm_bounds hv
  obtain ⟨hw2, hwu⟩ := ballAnnulus_norm_bounds hw
  have hvne : v ≠ 0 := by
    intro hh; rw [hh] at hv2; norm_num at hv2
  intro hcol
  obtain ⟨c, hc⟩ := (collinear3_iff_smul (v := (0 : V3)) (w := v) (w1 := w) hvne).mp hcol
  have hwv : w = c • v := by simpa using hc
  have e2 : ‖w‖ = |c| * ‖v‖ := by rw [hwv, norm_smul, Real.norm_eq_abs]
  by_cases hc0 : 0 ≤ c
  · have e3 : ‖w‖ = c * ‖v‖ := by rw [e2, abs_of_nonneg hc0]
    have e1 : ‖v - w‖ = |(1 - c) * ‖v‖| := by
      rw [hwv]
      have hs : v - c • v = (1 - c) • v := by module
      rw [hs, norm_smul, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (by linarith : (0 : ℝ) ≤ ‖v‖)]
    have habs : (1 - c) * ‖v‖ = ‖v‖ - c * ‖v‖ := by ring
    have e4 : ‖v - w‖ = |‖v‖ - ‖w‖| := by rw [e1, habs, e3]
    have hb : |‖v‖ - ‖w‖| ≤ 2 * h0 - 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [e4] at h2
    have h0v : h0 = 1.26 := rfl
    linarith
  · have e1 : ‖v - w‖ = ‖v‖ + ‖w‖ := by
      rw [hwv]
      have hs : v - c • v = (1 - c) • v := by module
      rw [hs, norm_smul, Real.norm_eq_abs, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by linarith : (0 : ℝ) < 1 - c),
        abs_of_neg (by linarith : c < 0)]
      ring
    rw [e1] at h4
    have h0v : h0 = 1.26 := rfl
    linarith

/-- HOL `NONPARALLEL_BALL_ANNULUS40` (terminal.hl:383). DISCHARGED
2026-09-20 via `nonparallel_annulus4_p38`. -/
theorem NONPARALLEL_BALL_ANNULUS40 (v w : V3) :
    2 ≤ ‖v - w‖ → ‖v - w‖ < 4 → v ∈ ballAnnulus → w ∈ ballAnnulus →
    ¬ Collinear ℝ ({0, v, w} : Set V3) := fun h2 h4 hv hw =>
  nonparallel_annulus4_p38 hv hw h2 h4

/-- HOL `NONPARALLEL_BALL_ANNULUS_ALT` (terminal.hl:451; the `// was cstab`
comment is verbatim source). DISCHARGED 2026-09-20 via
`nonparallel_annulus4_p38` (3.62 < 4). -/
theorem NONPARALLEL_BALL_ANNULUS_ALT (v w : V3) :
    2 ≤ dist v w → dist v w ≤ 3.62 → v ∈ ballAnnulus → w ∈ ballAnnulus →
    ¬ Collinear ℝ ({0, v, w} : Set V3) := by
  intro h2 hup hv hw
  rw [dist_eq_norm] at h2 hup
  exact nonparallel_annulus4_p38 hv hw h2 (by linarith)

/-- HOL `NONPARALLEL_BALL_ANNULUS40_ALT` (terminal.hl:470). DISCHARGED
2026-09-20 via `nonparallel_annulus4_p38`. -/
theorem NONPARALLEL_BALL_ANNULUS40_ALT (v w : V3) :
    2 ≤ dist v w → dist v w < 4 → v ∈ ballAnnulus → w ∈ ballAnnulus →
    ¬ Collinear ℝ ({0, v, w} : Set V3) := by
  intro h2 h4 hv hw
  rw [dist_eq_norm] at h2 h4
  exact nonparallel_annulus4_p38 hv hw h2 h4

/-- Helper (proved here 2026-09-28): the regular tetrahedron dihedral —
`dih_y` at the all-2s point is `arccos (1/3)`. Pure arithmetic: the atn2
argument pair evaluates to `(32·√2, −16)` on the `|y| < x` branch, and
`π/2 − arctan(1/(2√2)) = arcsin(1/3)`-shifts to `arccos(1/3)`. -/
private theorem p38_dihY222222 : dihY 2 2 2 2 2 2 = Real.arccos (1 / 3) := by
  have hdx : (deltaX 4 4 4 4 4 4 : ℝ) = 128 := by norm_num [deltaX]
  have hdx4 : (deltaX4 4 4 4 4 4 4 : ℝ) = 16 := by norm_num [deltaX4]
  have hd : dihY 2 2 2 2 2 2 = Real.pi / 2 + atn2 (Real.sqrt 2048) (-16) := by
    simp only [dihY, dihXf]
    norm_num [hdx, hdx4]
  have hsqrt2 : Real.sqrt (2048 : ℝ) = 32 * Real.sqrt 2 := by
    rw [show (2048 : ℝ) = 1024 * 2 by norm_num, Real.sqrt_mul (by norm_num)]
    norm_num
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : Real.sin (Real.arctan (1 / (2 * Real.sqrt 2))) = 1 / 3 := by
    rw [Real.sin_arctan]
    have hden : (1 : ℝ) + (1 / (2 * Real.sqrt 2)) ^ 2 = 9 / 8 := by
      have e1 : (1 / (2 * Real.sqrt 2)) ^ 2 = 1 / (2 * Real.sqrt 2) ^ 2 := by
        rw [one_div_pow]
      have e2 : (2 * Real.sqrt 2) ^ 2 = 8 := by rw [mul_pow, hsq2]; norm_num
      rw [e1, e2]
      norm_num
    have hr8 : Real.sqrt (9 / 8) = 3 / (2 * Real.sqrt 2) := by
      have hval : (9 / 8 : ℝ) = (3 / (2 * Real.sqrt 2)) ^ 2 := by
        rw [div_pow, mul_pow, hsq2]
        norm_num
      rw [hval, Real.sqrt_sq (by positivity)]
    rw [hden, hr8]
    field_simp
  have hθ : Real.arcsin (1 / 3) = Real.arctan (1 / (2 * Real.sqrt 2)) := by
    rw [← hs]
    obtain ⟨hm1, hm2⟩ := Real.arctan_mem_Ioo (1 / (2 * Real.sqrt 2))
    exact Real.arcsin_sin' ⟨le_of_lt hm1, le_of_lt hm2⟩
  have hv : atn2 (32 * Real.sqrt 2) (-16) = -(Real.arcsin (1 / 3)) := by
    have h1s : (1 : ℝ) < Real.sqrt 2 :=
      (Real.lt_sqrt (x := (1 : ℝ)) (by norm_num)).mpr (by norm_num)
    have hbr : |(-16 : ℝ)| < 32 * Real.sqrt 2 := by
      rw [abs_of_neg (by norm_num : (-16 : ℝ) < 0), neg_neg]
      calc (16 : ℝ) = 16 * 1 := by ring
        _ < 16 * (2 * Real.sqrt 2) :=
          mul_lt_mul_of_pos_left (by linarith) (by positivity)
        _ = 32 * Real.sqrt 2 := by ring
    have hconv : (-16 : ℝ) / (32 * Real.sqrt 2) = -(1 / (2 * Real.sqrt 2)) := by
      field_simp
      ring
    simp only [atn2, hbr, if_true, hconv, Real.arctan_neg, ← hθ]
  rw [hd, hsqrt2, hv, Real.arccos_eq_pi_div_two_sub_arcsin (1 / 3)]
  ring

/-- Helper (proved here 2026-09-28): `const1 = sol0 / π` — the all-2s solid
angle is three regular-tetrahedron dihedrals minus π, i.e. exactly `sol0`
(PackingAuto2's `3·arccos(1/3) − π`). -/
private theorem p38_const1_eq : const1 = sol0 / Real.pi := by
  have hs0 : sol0 = 3 * Real.arccos (1 / 3) - Real.pi := rfl
  have hsol : solY 2 2 2 2 2 2 = 3 * Real.arccos (1 / 3) - Real.pi := by
    show dihY 2 2 2 2 2 2 + dihY 2 2 2 2 2 2 + dihY 2 2 2 2 2 2 - Real.pi = _
    rw [p38_dihY222222]
    ring
  show solY 2 2 2 2 2 2 / Real.pi = sol0 / Real.pi
  rw [hs0, hsol]

/-- Helper (proved here 2026-09-28): the pure-arithmetic half of the HOL
`taum_dih_y` bridge (BKOSSGE.hl:168, open at LocalAuto16:459 as
`taum_dih_y_p16`) — `taum` is `Σ rho(yᵢ)·dihYᵢ − (π + sol0)` once
`const1 = sol0/π` is known. Groundwork for the `tau3_taum` family: the
remaining input of that family is the `DIHV_EQ_DIH_Y` bridge (geometric
`dihV` vs analytic `dihY`), which is still unported. -/
private theorem p38_taum_dih_y (y1 y2 y3 y4 y5 y6 : ℝ) :
    taum y1 y2 y3 y4 y5 y6 =
      rho y1 * dihY y1 y2 y3 y4 y5 y6 +
        rho y2 * dihY y2 y3 y1 y5 y6 y4 +
        rho y3 * dihY y3 y1 y2 y6 y4 y5 - (Real.pi + sol0) := by
  have hc : const1 = sol0 / Real.pi := p38_const1_eq
  have ht : (2 : ℝ) * h0 - 2 ≠ 0 := by norm_num [h0]
  have hly : ∀ y : ℝ, ly y = 1 - (y - 2) / (2 * h0 - 2) := by
    intro y
    have h252 : (2.52 - 2 : ℝ) = 2 * h0 - 2 := by norm_num [h0]
    show 1 + (y - 2) * (0 - 1) / (2.52 - 2) = 1 - (y - 2) / (2 * h0 - 2)
    rw [h252]
    ring
  show solY y1 y2 y3 y4 y5 y6 * (1 + const1) -
    const1 * (lnazim y1 y2 y3 y4 y5 y6 +
      lnazim y2 y3 y1 y5 y6 y4 + lnazim y3 y1 y2 y6 y4 y5) = _
  simp only [solY, lnazim, hc, hly, rho]
  field_simp [ht, Real.pi_ne_zero]
  ring

/-! ### The `DIHV_EQ_DIH_Y` bridge (2026-09-28 lane): geometric `dihV` vs
analytic `dih_y` at a tetrahedron with apex `0`, plus the `tau3`-transfer
consumers.  Route: both angles have cosine
`deltaX4 x / √(4·x1·deltaX x + deltaX4 x²)` — the Gram numerator identity
`deltaX4 = 4·(a·r̃ − p̃·q̃)` and `4·x1·deltaX + deltaX4² =
ups_x(x1,x2,x6)·ups_x(x1,x3,x5)` are pure algebra, the `atn2`-to-`arccos`
rendering is a branch-by-branch trig identity, and the Cayley–Menger
nonnegativity enters as `p38_deltaY_pos_4` (the `DELTA_Y_POS_4POINTS`
content, duplicated here because `tau3_taum`/`tau3_taum_40` precede
`DELTA_Y_POS_4POINTS` in this file; `DELTA_Y_POS_4POINTS` now cites it). -/

private theorem p38_coe_sub (a b : V3) :
    ((a - b : V3) : Fin 3 → ℝ) = (a : Fin 3 → ℝ) - (b : Fin 3 → ℝ) := rfl

private theorem p38_coe_smul (t : ℝ) (a : V3) :
    ((t • a : V3) : Fin 3 → ℝ) = t • (a : Fin 3 → ℝ) := rfl

private theorem p38_coe_zero : ((0 : V3) : Fin 3 → ℝ) = 0 := rfl

/-- Helper (2026-09-28): the cosine law — `2·(x⬝y)` from the squared
lengths. -/
private theorem p38_cos_law (x y : V3) :
    2 * (x ⬝ᵥ y) = ‖x‖ * ‖x‖ + ‖y‖ * ‖y‖ - dist x y * dist x y := by
  have h1 : dist x y * dist x y
      = ((x - y : V3) : Fin 3 → ℝ) ⬝ᵥ ((x - y : V3) : Fin 3 → ℝ) := by
    rw [dist_eq_norm, ← pow_two]
    exact norm_sq_eq_dot (x - y)
  have h2 : ‖x‖ * ‖x‖ = (x : Fin 3 → ℝ) ⬝ᵥ (x : Fin 3 → ℝ) := by
    rw [← norm_sq_eq_dot, pow_two]
  have h3 : ‖y‖ * ‖y‖ = (y : Fin 3 → ℝ) ⬝ᵥ (y : Fin 3 → ℝ) := by
    rw [← norm_sq_eq_dot, pow_two]
  rw [h1, h2, h3, p38_coe_sub]
  simp only [dotProduct_sub, sub_dotProduct, dotProduct_comm]
  ring

/-- Helper (2026-09-28): the analytic rendering `π/2 + atn2 s (−t) =
arccos (t / √(s²+t²))` on the nondegenerate half-plane `0 ≤ s`,
`0 < s² + t²`. -/
private theorem p38_atn2_arccos {s t : ℝ} (hs : 0 ≤ s) (hr : 0 < s ^ 2 + t ^ 2) :
    Real.pi / 2 + atn2 s (-t) = Real.arccos (t / Real.sqrt (s * s + t * t)) := by
  have hr0 : 0 < s * s + t * t := by
    have h9 : s * s = s ^ 2 := by ring
    have h10 : t * t = t ^ 2 := by ring
    rw [h9, h10]
    exact hr
  have hr' : Real.sqrt (s * s + t * t) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hr0)
  rw [atn2]
  split
  · next h =>
    -- branch `|−t| < s`: atn2 = arctan (−t/s)
    have hs1 : 0 < s := by
      rcases abs_lt.mp h with ⟨h1, h2⟩
      have h9 : -t = -1 * t := by ring
      linarith
    have hden : Real.sqrt (1 + (-(t / s)) ^ 2) = Real.sqrt (s * s + t * t) / s := by
      have he : 1 + (-(t / s)) ^ 2 = (s * s + t * t) / (s * s) := by
        field_simp
      rw [he, Real.sqrt_div (by positivity : (0:ℝ) ≤ s * s + t * t),
        Real.sqrt_mul_self (le_of_lt hs1)]
    have hcos : t / Real.sqrt (s * s + t * t)
        = Real.cos (Real.pi / 2 + Real.arctan (-(t / s))) := by
      rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.sin_arctan,
        hden]
      field_simp [show s ≠ 0 from ne_of_gt hs1, hr']
      ring
    rw [hcos, show -t / s = -(t / s) from by ring]
    exact (Real.arccos_cos
      (x := Real.pi / 2 + Real.arctan (-(t / s)))
      (by linarith [Real.neg_pi_div_two_lt_arctan (-(t / s))])
      (by linarith [Real.arctan_lt_pi_div_two (-(t / s))])).symm
  · next h1 =>
    split
    · next h2 =>
      -- branch `0 < −t`: atn2 = π/2 − arctan (s/(−t))
      have hyt : t < 0 := by
        have h9 : -t = -1 * t := by ring
        linarith
      have ht0 : (t : ℝ) ≠ 0 := ne_of_lt hyt
      have hden : Real.sqrt (1 + (s / -t) ^ 2) = Real.sqrt (s * s + t * t) / -t := by
        have he : 1 + (s / -t) ^ 2 = (s * s + t * t) / (t * t) := by
          rw [div_pow, show (-t) ^ 2 = t ^ 2 from by ring,
            eq_div_iff (mul_ne_zero ht0 ht0)]
          field_simp
          ring
        rw [he, Real.sqrt_div (by positivity : (0:ℝ) ≤ s * s + t * t),
          show (t * t) = t ^ 2 from by ring, Real.sqrt_sq_eq_abs, abs_of_neg hyt]
      have hcos : t / Real.sqrt (s * s + t * t)
          = Real.cos (Real.pi / 2 + (Real.pi / 2 - Real.arctan (s / -t))) := by
        have eA : Real.pi / 2 + (Real.pi / 2 - Real.arctan (s / -t))
            = Real.pi - Real.arctan (s / -t) := by ring
        rw [eA, Real.cos_pi_sub, Real.cos_arctan, hden]
        field_simp [ht0, hr']
      rw [hcos]
      have hA0 : 0 ≤ s / -t := div_nonneg hs (le_of_lt h2)
      exact (Real.arccos_cos
        (x := Real.pi / 2 + (Real.pi / 2 - Real.arctan (s / -t)))
        (by linarith [Real.arctan_nonneg.mpr hA0, Real.arctan_lt_pi_div_two (s / -t),
          Real.pi_pos])
        (by linarith [Real.arctan_nonneg.mpr hA0, Real.arctan_lt_pi_div_two (s / -t),
          Real.pi_pos])).symm
    · next h3 =>
      split
      · next h4 =>
        -- branch `−t < 0`: atn2 = −π/2 − arctan (s/(−t))
        have hyt : 0 < t := by
          have h9 : -t = -1 * t := by ring
          linarith
        have ht0 : (t : ℝ) ≠ 0 := ne_of_gt hyt
        have hden : Real.sqrt (1 + (s / -t) ^ 2) = Real.sqrt (s * s + t * t) / t := by
          have he : 1 + (s / -t) ^ 2 = (s * s + t * t) / (t * t) := by
            rw [div_pow, show (-t) ^ 2 = t ^ 2 from by ring,
              eq_div_iff (mul_ne_zero ht0 ht0)]
            field_simp
            ring
          rw [he, Real.sqrt_div (by positivity : (0:ℝ) ≤ s * s + t * t),
            show (t * t) = t ^ 2 from by ring, Real.sqrt_sq_eq_abs, abs_of_pos hyt]
        have hcos : t / Real.sqrt (s * s + t * t)
            = Real.cos (Real.pi / 2 + (-(Real.pi / 2) - Real.arctan (s / -t))) := by
          have eA : Real.pi / 2 + (-(Real.pi / 2) - Real.arctan (s / -t))
              = -(Real.arctan (s / -t)) := by ring
          rw [eA, Real.cos_neg, Real.cos_arctan, hden]
          field_simp [ht0, hr']
        rw [hcos]
        have hA0 : s / -t ≤ 0 := div_nonpos_of_nonneg_of_nonpos hs (le_of_lt h4)
        have hA1 : Real.arctan (s / -t) ≤ 0 := by
          have h2x : 0 ≤ -(s / -t) := by linarith
          have h3x := Real.arctan_nonneg.mpr h2x
          rw [Real.arctan_neg] at h3x
          linarith
        exact (Real.arccos_cos
          (x := Real.pi / 2 + (-(Real.pi / 2) - Real.arctan (s / -t)))
          (by linarith)
          (by linarith [Real.neg_pi_div_two_lt_arctan (s / -t), Real.pi_pos])).symm
      · next h5 =>
        -- junk branch: `−t = 0` and `s = 0` contradict `0 < s² + t²`
        exfalso
        have h6 : -t = 0 := le_antisymm (not_lt.mp h3) (not_lt.mp h5)
        have ht0 : t = 0 := by
          have h9 : -t = -1 * t := by ring
          linarith
        have h7 : s = 0 := by
          have h8 : ¬ (0 < s) := fun hc => h1 (by simpa [h6] using hc)
          linarith
        rw [h7, ht0] at hr0
        norm_num at hr0

/-- Helper (2026-09-28): `ups_x` in Gram form from `2p = a + b − f`. -/
private theorem p38_upsX_gram (a b f p : ℝ) (h : 2 * p = a + b - f) :
    upsX a b f = 4 * (a * b - p * p) := by
  simp only [upsX]
  linear_combination (2 * p + a + b - f) * h

/-- Helper (2026-09-28): `delta_x4` is `4·(a·r̃ − p̃·q̃)` in Gram form. -/
private theorem p38_deltaX4_gram (a b c d e f p q r : ℝ)
    (hp : 2 * p = a + b - f) (hq : 2 * q = a + c - e) (hr : 2 * r = b + c - d) :
    deltaX4 a b c d e f = 4 * (a * r - p * q) := by
  have hd : d = b + c - 2 * r := by linarith
  have he : e = a + c - 2 * q := by linarith
  have hf : f = a + b - 2 * p := by linarith
  subst hd; subst he; subst hf
  simp only [deltaX4]
  ring

/-- Helper (2026-09-28): `4·x1·delta_x + delta_x4² =
ups_x(x1,x2,x6)·ups_x(x1,x3,x5)`. -/
private theorem p38_ups_delta (a b c d e f p q r : ℝ)
    (hp : 2 * p = a + b - f) (hq : 2 * q = a + c - e) (hr : 2 * r = b + c - d) :
    4 * a * deltaX a b c d e f + deltaX4 a b c d e f ^ 2 =
      upsX a b f * upsX a c e := by
  have hd : d = b + c - 2 * r := by linarith
  have he : e = a + c - 2 * q := by linarith
  have hf : f = a + b - 2 * p := by linarith
  subst hd; subst he; subst hf
  simp only [deltaX, deltaX4, upsX]
  ring

/-- Helper (2026-09-28): `ups_x` is positive on the annulus box — the Heron
factorization `ups = ((‖x‖+‖y‖)² − d²)(d² − (‖x‖−‖y‖)²)` with both factors
forced by `2 ≤ ‖v‖`, `‖v‖ ≤ 2·h0`, `2 ≤ dist < 4`. -/
private theorem p38_upsX_pos_box {x y : V3} (x2 : 2 ≤ ‖x‖) (xu : ‖x‖ ≤ 2 * h0)
    (y2 : 2 ≤ ‖y‖) (yu : ‖y‖ ≤ 2 * h0) (hd : 2 ≤ dist x y) (h4 : dist x y < 4) :
    0 < upsX (‖x‖ * ‖x‖) (‖y‖ * ‖y‖) (dist x y * dist x y) := by
  have h0v : h0 = 1.26 := rfl
  have he : upsX (‖x‖ * ‖x‖) (‖y‖ * ‖y‖) (dist x y * dist x y)
      = ((‖x‖ + ‖y‖) ^ 2 - dist x y * dist x y)
        * (dist x y * dist x y - (‖x‖ - ‖y‖) ^ 2) := by
    simp only [upsX]
    ring
  rw [he, show dist x y * dist x y = dist x y ^ 2 from by ring]
  have hs4 : (4 : ℝ) ≤ ‖x‖ + ‖y‖ := by linarith
  have hsum : (4 : ℝ) ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 := sq_le_sq' (by linarith) hs4
  have hdb : dist x y ^ 2 < (4 : ℝ) ^ 2 := sq_lt_sq' (by linarith) h4
  have hdd : (2 : ℝ) ^ 2 ≤ dist x y ^ 2 := sq_le_sq' (by linarith) hd
  have habs : |‖x‖ - ‖y‖| ≤ 2 * h0 - 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hsub : (‖x‖ - ‖y‖) ^ 2 ≤ (2 * h0 - 2) ^ 2 := sq_le_sq' (by linarith) (by linarith)
  have hf1 : (0:ℝ) < (‖x‖ + ‖y‖) ^ 2 - dist x y ^ 2 := by linarith
  have hf2 : (0:ℝ) < dist x y ^ 2 - (‖x‖ - ‖y‖) ^ 2 := by
    have h52 : (2 * h0 - 2) ^ 2 < 4 := by norm_num [h0v]
    linarith
  exact mul_pos hf1 hf2

/-- Helper (proved here 2026-09-28): the Gram-form of `delta_x` with the
Gram entries given directly (`2p = a+b−f`, `2q = a+c−e`, `2r = b+c−d`). -/
private theorem p38_deltaX_gram_aux (a b c d e f p q r : ℝ)
    (hp : 2 * p = a + b - f) (hq : 2 * q = a + c - e) (hr : 2 * r = b + c - d) :
    deltaX a b c d e f =
      4 * (a * (b * c - r ^ 2) - p * (p * c - q * r) + q * (p * r - b * q)) := by
  have hd : d = b + c - 2 * r := by linarith
  have he : e = a + c - 2 * q := by linarith
  have hf : f = a + b - 2 * p := by linarith
  subst hd; subst he; subst hf
  simp only [deltaX]
  ring

/-- Helper (proved here 2026-09-28): `delta_x` is 4× the Gram determinant
of three edge vectors — `det [[a,p,q],[p,b,r],[q,r,c]]` with
`p = (a+b−f)/2`, `q = (a+c−e)/2`, `r = (b+c−d)/2`. Pure algebra. -/
private theorem p38_deltaX_gram (a b c d e f : ℝ) :
    deltaX a b c d e f =
      4 * (a * (b * c - ((b + c - d) / 2) ^ 2)
        - ((a + b - f) / 2) * (((a + b - f) / 2) * c
          - ((a + c - e) / 2) * ((b + c - d) / 2))
        + ((a + c - e) / 2) * (((a + b - f) / 2) * ((b + c - d) / 2)
          - b * ((a + c - e) / 2))) := by
  have hp : 2 * ((a + b - f) / 2) = a + b - f := by ring
  have hq : 2 * ((a + c - e) / 2) = a + c - e := by ring
  have hr : 2 * ((b + c - d) / 2) = b + c - d := by ring
  rw [p38_deltaX_gram_aux a b c d e f ((a + b - f) / 2) ((a + c - e) / 2)
    ((b + c - d) / 2) hp hq hr]

/-- Helper (proved here 2026-09-28): the Gram determinant of three vectors
equals the determinant of the matrix with those rows, squared — hence
nonnegative. -/
private theorem p38_det_gram_eq (u v w : Fin 3 → ℝ) :
    u ⬝ᵥ u * (v ⬝ᵥ v * w ⬝ᵥ w - (v ⬝ᵥ w) ^ 2)
      - (u ⬝ᵥ v) * ((u ⬝ᵥ v) * w ⬝ᵥ w - (u ⬝ᵥ w) * (v ⬝ᵥ w))
      + (u ⬝ᵥ w) * ((u ⬝ᵥ v) * (v ⬝ᵥ w) - v ⬝ᵥ v * (u ⬝ᵥ w))
      = Matrix.det
          (Matrix.of fun i j =>
            (![u, v, w] : Fin 3 → (Fin 3 → ℝ)) i ⬝ᵥ
              (![u, v, w] : Fin 3 → (Fin 3 → ℝ)) j) := by
  rw [Matrix.det_fin_three]
  simp [dotProduct, Matrix.of_apply, mul_comm]
  ring

private theorem p38_det_gram_nn (u v w : Fin 3 → ℝ) :
    0 ≤ u ⬝ᵥ u * (v ⬝ᵥ v * w ⬝ᵥ w - (v ⬝ᵥ w) ^ 2)
      - (u ⬝ᵥ v) * ((u ⬝ᵥ v) * w ⬝ᵥ w - (u ⬝ᵥ w) * (v ⬝ᵥ w))
      + (u ⬝ᵥ w) * ((u ⬝ᵥ v) * (v ⬝ᵥ w) - v ⬝ᵥ v * (u ⬝ᵥ w)) := by
  have hdet := p38_det_gram_eq u v w
  have hGM : (Matrix.of fun i j =>
      (![u, v, w] : Fin 3 → (Fin 3 → ℝ)) i ⬝ᵥ
        (![u, v, w] : Fin 3 → (Fin 3 → ℝ)) j)
      = (Matrix.of fun i j => (![u, v, w] : Fin 3 → (Fin 3 → ℝ)) i j) *
        (Matrix.of fun i j => (![u, v, w] : Fin 3 → (Fin 3 → ℝ)) j i) := by
    ext i j
    simp [Matrix.mul_apply, dotProduct, Matrix.of_apply]
  have hdMt : Matrix.det (Matrix.of fun i j =>
      (![u, v, w] : Fin 3 → (Fin 3 → ℝ)) j i)
      = Matrix.det (Matrix.of fun i j =>
        (![u, v, w] : Fin 3 → (Fin 3 → ℝ)) i j) := by
    rw [← show Matrix.transpose (Matrix.of fun i j =>
          (![u, v, w] : Fin 3 → (Fin 3 → ℝ)) j i)
        = (Matrix.of fun i j => (![u, v, w] : Fin 3 → (Fin 3 → ℝ)) i j) from rfl,
      Matrix.det_transpose]
  rw [hdet, hGM, Matrix.det_mul, hdMt]
  linarith [sq_nonneg (Matrix.det (Matrix.of fun i j =>
    (![u, v, w] : Fin 3 → (Fin 3 → ℝ)) i j)), pow_two (Matrix.det (Matrix.of
    fun i j => (![u, v, w] : Fin 3 → (Fin 3 → ℝ)) i j))]

/-- Helper (2026-09-28): Cayley–Menger nonnegativity for a tetrahedron with
apex `0` — the `DELTA_Y_POS_4POINTS` content (that theorem now cites this
lemma; the copy here is needed because `tau3_taum` precedes it). -/

private theorem p38_deltaY_pos_4 (v0 v1 v2 v3 : V3) :
    0 ≤ deltaY (dist v0 v1) (dist v0 v2) (dist v0 v3) (dist v2 v3)
      (dist v1 v3) (dist v1 v2) := by
  have hA : dist v0 v1 * dist v0 v1
      = ((v1 - v0 : V3) : Fin 3 → ℝ) ⬝ᵥ ((v1 - v0 : V3) : Fin 3 → ℝ) := by
    rw [dist_eq_norm, ← pow_two, norm_sub_rev]
    exact norm_sq_eq_dot (v1 - v0)
  have hB : dist v0 v2 * dist v0 v2
      = ((v2 - v0 : V3) : Fin 3 → ℝ) ⬝ᵥ ((v2 - v0 : V3) : Fin 3 → ℝ) := by
    rw [dist_eq_norm, ← pow_two, norm_sub_rev]
    exact norm_sq_eq_dot (v2 - v0)
  have hC : dist v0 v3 * dist v0 v3
      = ((v3 - v0 : V3) : Fin 3 → ℝ) ⬝ᵥ ((v3 - v0 : V3) : Fin 3 → ℝ) := by
    rw [dist_eq_norm, ← pow_two, norm_sub_rev]
    exact norm_sq_eq_dot (v3 - v0)
  have hP : 2 * (((v1 - v0 : V3) : Fin 3 → ℝ) ⬝ᵥ ((v2 - v0 : V3) : Fin 3 → ℝ))
      = ((v1 - v0 : V3) : Fin 3 → ℝ) ⬝ᵥ ((v1 - v0 : V3) : Fin 3 → ℝ)
        + ((v2 - v0 : V3) : Fin 3 → ℝ) ⬝ᵥ ((v2 - v0 : V3) : Fin 3 → ℝ)
        - dist v1 v2 * dist v1 v2 := by
    have hc := p38_cos_law (v1 - v0) (v2 - v0)
    rw [show ‖(v1 - v0 : V3)‖ = dist v0 v1 from by rw [dist_eq_norm, norm_sub_rev],
      show ‖(v2 - v0 : V3)‖ = dist v0 v2 from by rw [dist_eq_norm, norm_sub_rev]] at hc
    rw [hA, hB] at hc
    rw [show dist v1 v2 = dist (v1 - v0) (v2 - v0) from by
      rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_right]]
    exact hc
  have hQ : 2 * (((v1 - v0 : V3) : Fin 3 → ℝ) ⬝ᵥ ((v3 - v0 : V3) : Fin 3 → ℝ))
      = ((v1 - v0 : V3) : Fin 3 → ℝ) ⬝ᵥ ((v1 - v0 : V3) : Fin 3 → ℝ)
        + ((v3 - v0 : V3) : Fin 3 → ℝ) ⬝ᵥ ((v3 - v0 : V3) : Fin 3 → ℝ)
        - dist v1 v3 * dist v1 v3 := by
    have hc := p38_cos_law (v1 - v0) (v3 - v0)
    rw [show ‖(v1 - v0 : V3)‖ = dist v0 v1 from by rw [dist_eq_norm, norm_sub_rev],
      show ‖(v3 - v0 : V3)‖ = dist v0 v3 from by rw [dist_eq_norm, norm_sub_rev]] at hc
    rw [hA, hC] at hc
    rw [show dist v1 v3 = dist (v1 - v0) (v3 - v0) from by
      rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_right]]
    exact hc
  have hR : 2 * (((v2 - v0 : V3) : Fin 3 → ℝ) ⬝ᵥ ((v3 - v0 : V3) : Fin 3 → ℝ))
      = ((v2 - v0 : V3) : Fin 3 → ℝ) ⬝ᵥ ((v2 - v0 : V3) : Fin 3 → ℝ)
        + ((v3 - v0 : V3) : Fin 3 → ℝ) ⬝ᵥ ((v3 - v0 : V3) : Fin 3 → ℝ)
        - dist v2 v3 * dist v2 v3 := by
    have hc := p38_cos_law (v2 - v0) (v3 - v0)
    rw [show ‖(v2 - v0 : V3)‖ = dist v0 v2 from by rw [dist_eq_norm, norm_sub_rev],
      show ‖(v3 - v0 : V3)‖ = dist v0 v3 from by rw [dist_eq_norm, norm_sub_rev]] at hc
    rw [hB, hC] at hc
    rw [show dist v2 v3 = dist (v2 - v0) (v3 - v0) from by
      rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_right]]
    exact hc
  rw [deltaY, hA, hB, hC,
    p38_deltaX_gram_aux
      (((v1 - v0 : V3) : Fin 3 → ℝ) ⬝ᵥ ((v1 - v0 : V3) : Fin 3 → ℝ))
      (((v2 - v0 : V3) : Fin 3 → ℝ) ⬝ᵥ ((v2 - v0 : V3) : Fin 3 → ℝ))
      (((v3 - v0 : V3) : Fin 3 → ℝ) ⬝ᵥ ((v3 - v0 : V3) : Fin 3 → ℝ))
      (dist v2 v3 * dist v2 v3) (dist v1 v3 * dist v1 v3)
      (dist v1 v2 * dist v1 v2)
      (((v1 - v0 : V3) : Fin 3 → ℝ) ⬝ᵥ ((v2 - v0 : V3) : Fin 3 → ℝ))
      (((v1 - v0 : V3) : Fin 3 → ℝ) ⬝ᵥ ((v3 - v0 : V3) : Fin 3 → ℝ))
      (((v2 - v0 : V3) : Fin 3 → ℝ) ⬝ᵥ ((v3 - v0 : V3) : Fin 3 → ℝ))
      hP hQ hR]
  linarith [p38_det_gram_nn ((v1 - v0 : V3) : Fin 3 → ℝ)
    ((v2 - v0 : V3) : Fin 3 → ℝ) ((v3 - v0 : V3) : Fin 3 → ℝ)]

/-- The `DIHV_EQ_DIH_Y` bridge (2026-09-28): at a tetrahedron with apex `0`,
the geometric dihedral `dihV 0 w1 w2 w3` equals the analytic `dih_y` of the
squared-length box — both angles have cosine
`deltaX4 x / √(4·x1·deltaX x + deltaX4 x²)`.  `hΔy` is the Cayley–Menger
nonnegativity (`p38_deltaY_pos_4`). -/
private theorem p38_dihV_eq_dihY (w1 w2 w3 : V3)
    (hw1 : 0 < ‖w1‖)
    (hΔy : 0 ≤ deltaY ‖w1‖ ‖w2‖ ‖w3‖ (dist w2 w3) (dist w1 w3) (dist w1 w2))
    (hu2 : 0 < upsX (‖w1‖ * ‖w1‖) (‖w2‖ * ‖w2‖) (dist w1 w2 * dist w1 w2))
    (hu3 : 0 < upsX (‖w1‖ * ‖w1‖) (‖w3‖ * ‖w3‖) (dist w1 w3 * dist w1 w3)) :
    dihV 0 w1 w2 w3 =
      dihY ‖w1‖ ‖w2‖ ‖w3‖ (dist w2 w3) (dist w1 w3) (dist w1 w2) := by
  set a : ℝ := ‖w1‖ * ‖w1‖ with ha
  set b : ℝ := ‖w2‖ * ‖w2‖ with hb
  set c : ℝ := ‖w3‖ * ‖w3‖ with hc
  set d : ℝ := dist w2 w3 * dist w2 w3 with hd
  set e : ℝ := dist w1 w3 * dist w1 w3 with he
  set f : ℝ := dist w1 w2 * dist w1 w2 with hf
  set p : ℝ := w1 ⬝ᵥ w2 with hp
  set q : ℝ := w1 ⬝ᵥ w3 with hq
  set r : ℝ := w2 ⬝ᵥ w3 with hr
  have gA : a = w1 ⬝ᵥ w1 := by rw [ha, ← norm_sq_eq_dot, pow_two]
  have gB : b = w2 ⬝ᵥ w2 := by rw [hb, ← norm_sq_eq_dot, pow_two]
  have gC : c = w3 ⬝ᵥ w3 := by rw [hc, ← norm_sq_eq_dot, pow_two]
  have hP' : 2 * p = a + b - f := p38_cos_law w1 w2
  have hQ' : 2 * q = a + c - e := p38_cos_law w1 w3
  have hR' : 2 * r = b + c - d := p38_cos_law w2 w3
  have hU2 : upsX a b f = 4 * (a * b - p * p) := p38_upsX_gram a b f p hP'
  have hU3 : upsX a c e = 4 * (a * c - q * q) := p38_upsX_gram a c e q hQ'
  have hD4 : deltaX4 a b c d e f = 4 * (a * r - p * q) :=
    p38_deltaX4_gram a b c d e f p q r hP' hQ' hR'
  have hUD : 4 * a * deltaX a b c d e f + deltaX4 a b c d e f ^ 2
      = upsX a b f * upsX a c e := p38_ups_delta a b c d e f p q r hP' hQ' hR'
  have hap : (0:ℝ) < a := by positivity
  have hΔx : deltaX a b c d e f
      = deltaY ‖w1‖ ‖w2‖ ‖w3‖ (dist w2 w3) (dist w1 w3) (dist w1 w2) := by
    rw [deltaY, ← ha, ← hb, ← hc, ← hd, ← he, ← hf]
  have hΔ0 : 0 ≤ 4 * a * deltaX a b c d e f := by
    have h1x : 0 ≤ deltaX a b c d e f := by rw [hΔx]; exact hΔy
    exact mul_nonneg (by positivity) h1x
  have hden : 0 < 4 * a * deltaX a b c d e f + deltaX4 a b c d e f ^ 2 := by
    rw [hUD]; exact mul_pos hu2 hu3
  have hdihY : dihY ‖w1‖ ‖w2‖ ‖w3‖ (dist w2 w3) (dist w1 w3) (dist w1 w2)
      = Real.pi / 2 + atn2 (Real.sqrt (4 * a * deltaX a b c d e f))
          (-(deltaX4 a b c d e f)) := by
    rw [dihY, show ‖w1‖ * ‖w1‖ = a from ha.symm, show ‖w2‖ * ‖w2‖ = b from hb.symm,
      show ‖w3‖ * ‖w3‖ = c from hc.symm,
      show dist w2 w3 * dist w2 w3 = d from hd.symm,
      show dist w1 w3 * dist w1 w3 = e from he.symm,
      show dist w1 w2 * dist w1 w2 = f from hf.symm, dihXf]
  have hdihv0 : dihV 0 w1 w2 w3
      = arcV 0 (a • w2 - p • w1) (a • w3 - q • w1) := by
    unfold dihV
    dsimp only
    simp only [sub_zero]
    rw [dotProduct_comm w2 w1, dotProduct_comm w3 w1, ← gA, ← hp, ← hq]
  have harc : arcV 0 (a • w2 - p • w1) (a • w3 - q • w1)
      = Real.arccos (((a • w2 - p • w1 : V3) ⬝ᵥ (a • w3 - q • w1))
        / (dist (a • w2 - p • w1) (0:V3) * dist (a • w3 - q • w1) (0:V3))) := by
    rw [arcV]
    simp only [p38_coe_zero, p38_coe_sub, p38_coe_smul, sub_zero, dist_zero_right]
  have hnum : ((a • w2 - p • w1 : V3) ⬝ᵥ (a • w3 - q • w1)) = a * (a * r - p * q) := by
    simp only [p38_coe_sub, p38_coe_smul]
    simp only [dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct]
    rw [dotProduct_comm w2 w1, ← gA, ← hp, ← hq, ← hr]
    ring
  have hab1 : 0 < a * b - p * p := by linarith
  have hab2 : 0 < a * c - q * q := by linarith
  have hnn2 : ((a • w2 - p • w1 : V3) ⬝ᵥ (a • w2 - p • w1)) = a * (a * b - p * p) := by
    simp only [p38_coe_sub, p38_coe_smul]
    simp only [dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct]
    rw [dotProduct_comm w2 w1, ← gA, ← hp, ← gB]
    ring
  have hnn3 : ((a • w3 - q • w1 : V3) ⬝ᵥ (a • w3 - q • w1)) = a * (a * c - q * q) := by
    simp only [p38_coe_sub, p38_coe_smul]
    simp only [dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct]
    rw [dotProduct_comm w3 w1, ← gA, ← hq, ← gC]
    ring
  have hdist2 : dist (a • w2 - p • w1) (0:V3) = Real.sqrt (a * (a * b - p * p)) := by
    rw [dist_zero_right, ← Real.sqrt_sq (norm_nonneg _), norm_sq_eq_dot]
    exact congrArg Real.sqrt hnn2
  have hdist3 : dist (a • w3 - q • w1) (0:V3) = Real.sqrt (a * (a * c - q * q)) := by
    rw [dist_zero_right, ← Real.sqrt_sq (norm_nonneg _), norm_sq_eq_dot]
    exact congrArg Real.sqrt hnn3
  have hden' : dist (a • w2 - p • w1) (0:V3) * dist (a • w3 - q • w1) (0:V3)
      = a * Real.sqrt ((a * b - p * p) * (a * c - q * q)) := by
    rw [hdist2, hdist3]
    calc Real.sqrt (a * (a * b - p * p)) * Real.sqrt (a * (a * c - q * q))
        = Real.sqrt ((a * (a * b - p * p)) * (a * (a * c - q * q))) :=
          (Real.sqrt_mul (by positivity : (0:ℝ) ≤ a * (a * b - p * p)) _).symm
      _ = Real.sqrt ((a * a) * ((a * b - p * p) * (a * c - q * q))) := by
          rw [show (a * (a * b - p * p)) * (a * (a * c - q * q))
            = (a * a) * ((a * b - p * p) * (a * c - q * q)) from by ring]
      _ = a * Real.sqrt ((a * b - p * p) * (a * c - q * q)) := by
          rw [Real.sqrt_mul (by positivity : (0:ℝ) ≤ a * a),
            Real.sqrt_mul_self (le_of_lt hap)]
  have harg : (a * (a * r - p * q)) / (a * Real.sqrt ((a * b - p * p) * (a * c - q * q)))
      = deltaX4 a b c d e f / Real.sqrt (4 * a * deltaX a b c d e f
        + deltaX4 a b c d e f ^ 2) := by
    rw [hUD, hD4, hU2, hU3]
    have hsq16 : Real.sqrt ((4:ℝ) * (a * b - p * p) * (4 * (a * c - q * q)))
        = 4 * Real.sqrt ((a * b - p * p) * (a * c - q * q)) := by
      rw [show (4:ℝ) * (a * b - p * p) * (4 * (a * c - q * q))
            = 16 * ((a * b - p * p) * (a * c - q * q)) from by ring,
        Real.sqrt_mul (by positivity : (0:ℝ) ≤ 16)]
      have h16 : Real.sqrt 16 = 4 := by norm_num
      rw [h16]
    rw [hsq16]
    have hane : a ≠ 0 := ne_of_gt hap
    have hzne : Real.sqrt ((a * b - p * p) * (a * c - q * q)) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (mul_pos hab1 hab2))
    field_simp [hane, hzne]
  rw [hdihv0, harc, hnum, hden', harg, hdihY]
  have hdens : 0 < (Real.sqrt (4 * a * deltaX a b c d e f)) ^ 2
      + deltaX4 a b c d e f ^ 2 := by
    rw [Real.sq_sqrt hΔ0]
    exact hden
  have hz := p38_atn2_arccos (s := Real.sqrt (4 * a * deltaX a b c d e f))
    (t := deltaX4 a b c d e f) (Real.sqrt_nonneg _) hdens
  rw [show Real.sqrt (4 * a * deltaX a b c d e f)
        * Real.sqrt (4 * a * deltaX a b c d e f)
      = (Real.sqrt (4 * a * deltaX a b c d e f)) ^ 2 from by ring,
    show deltaX4 a b c d e f * deltaX4 a b c d e f
      = deltaX4 a b c d e f ^ 2 from by ring,
    Real.sq_sqrt hΔ0] at hz
  exact hz.symm

/-- The `tau3` = `taum` transfer on the annulus box (2026-09-28): the
composed `DIHV_EQ_DIH_Y` + `taum_dih_y` route.  `hΔ` is the Cayley–Menger
nonnegativity in norm form (`p38_deltaY_pos_4 0 v w u` + `dist_zero_left`). -/
private theorem p38_tau3_eq_taum {v0 v1 v2 : V3}
    (hΔ : ∀ v w u : V3, 0 ≤ deltaY ‖v‖ ‖w‖ ‖u‖ (dist w u) (dist v u) (dist v w))
    (m0 : 2 ≤ ‖v0‖) (m0u : ‖v0‖ ≤ 2 * h0) (m1 : 2 ≤ ‖v1‖) (m1u : ‖v1‖ ≤ 2 * h0)
    (m2 : 2 ≤ ‖v2‖) (m2u : ‖v2‖ ≤ 2 * h0)
    (d01 : 2 ≤ dist v0 v1) (d01u : dist v0 v1 < 4) (d02 : 2 ≤ dist v0 v2)
    (d02u : dist v0 v2 < 4) (d12 : 2 ≤ dist v1 v2) (d12u : dist v1 v2 < 4) :
    tau3 v0 v1 v2 =
      taum ‖v0‖ ‖v1‖ ‖v2‖ (dist v1 v2) (dist v0 v2) (dist v0 v1) := by
  have dc01 : 2 ≤ dist v1 v0 := by rw [dist_comm]; exact d01
  have dc02 : 2 ≤ dist v2 v0 := by rw [dist_comm]; exact d02
  have dc12 : 2 ≤ dist v2 v1 := by rw [dist_comm]; exact d12
  have dc01u : dist v1 v0 < 4 := by rw [dist_comm]; exact d01u
  have dc02u : dist v2 v0 < 4 := by rw [dist_comm]; exact d02u
  have dc12u : dist v2 v1 < 4 := by rw [dist_comm]; exact d12u
  have u01 := p38_upsX_pos_box m0 m0u m1 m1u d01 d01u
  have u02 := p38_upsX_pos_box m0 m0u m2 m2u d02 d02u
  have u12 := p38_upsX_pos_box m1 m1u m2 m2u d12 d12u
  have u10 := p38_upsX_pos_box m1 m1u m0 m0u dc01 dc01u
  have u20 := p38_upsX_pos_box m2 m2u m0 m0u dc02 dc02u
  have u21 := p38_upsX_pos_box m2 m2u m1 m1u dc12 dc12u
  have p0 : 0 < ‖v0‖ := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) m0
  have p1 : 0 < ‖v1‖ := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) m1
  have p2 : 0 < ‖v2‖ := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) m2
  simp only [tau3]
  rw [p38_dihV_eq_dihY v0 v1 v2 p0 (hΔ v0 v1 v2) u01 u02,
      p38_dihV_eq_dihY v1 v2 v0 p1 (hΔ v1 v2 v0) u12 u10,
      p38_dihV_eq_dihY v2 v0 v1 p2 (hΔ v2 v0 v1) u20 u21]
  rw [dist_comm v2 v0, dist_comm v1 v0, dist_comm v2 v1]
  exact (p38_taum_dih_y ‖v0‖ ‖v1‖ ‖v2‖ (dist v1 v2) (dist v0 v2) (dist v0 v1)).symm

/-- HOL `tau3_taum` (terminal.hl:489). -/
theorem tau3_taum (v0 v1 v2 : V3) :
    v0 ∈ ballAnnulus → v1 ∈ ballAnnulus → v2 ∈ ballAnnulus →
    2 ≤ dist v0 v1 → 2 ≤ dist v0 v2 → 2 ≤ dist v1 v2 →
    dist v0 v1 ≤ 3.62 → dist v0 v2 ≤ 3.62 → dist v1 v2 ≤ 3.62 →
    tau3 v0 v1 v2 =
      taum ‖v0‖ ‖v1‖ ‖v2‖ (dist v1 v2) (dist v0 v2) (dist v0 v1) := by
  intro _ _ _ _ _ _ _ _ _
  have hA : v0 ∈ ballAnnulus := by assumption
  have hB : v1 ∈ ballAnnulus := by assumption
  have hC : v2 ∈ ballAnnulus := by assumption
  have h01 : 2 ≤ dist v0 v1 := by assumption
  have h02 : 2 ≤ dist v0 v2 := by assumption
  have h12 : 2 ≤ dist v1 v2 := by assumption
  have h01u : dist v0 v1 ≤ 3.62 := by assumption
  have h02u : dist v0 v2 ≤ 3.62 := by assumption
  have h12u : dist v1 v2 ≤ 3.62 := by assumption
  obtain ⟨n0, n0u⟩ := ballAnnulus_norm_bounds hA
  obtain ⟨n1, n1u⟩ := ballAnnulus_norm_bounds hB
  obtain ⟨n2, n2u⟩ := ballAnnulus_norm_bounds hC
  exact p38_tau3_eq_taum (fun v w u => by
      have h := p38_deltaY_pos_4 0 v w u
      rwa [dist_zero_left, dist_zero_left, dist_zero_left] at h)
    n0 n0u n1 n1u n2 n2u
    h01 (lt_of_le_of_lt h01u (by norm_num : (3.62:ℝ) < 4))
    h02 (lt_of_le_of_lt h02u (by norm_num : (3.62:ℝ) < 4))
    h12 (lt_of_le_of_lt h12u (by norm_num : (3.62:ℝ) < 4))

/-- HOL `tau3_taum_40` (terminal.hl:513): the `< &4` variant. -/
theorem tau3_taum_40 (v0 v1 v2 : V3) :
    v0 ∈ ballAnnulus → v1 ∈ ballAnnulus → v2 ∈ ballAnnulus →
    2 ≤ dist v0 v1 → 2 ≤ dist v0 v2 → 2 ≤ dist v1 v2 →
    dist v0 v1 < 4 → dist v0 v2 < 4 → dist v1 v2 < 4 →
    tau3 v0 v1 v2 =
      taum ‖v0‖ ‖v1‖ ‖v2‖ (dist v1 v2) (dist v0 v2) (dist v0 v1) := by
  intro _ _ _ _ _ _ _ _ _
  have hA : v0 ∈ ballAnnulus := by assumption
  have hB : v1 ∈ ballAnnulus := by assumption
  have hC : v2 ∈ ballAnnulus := by assumption
  have h01 : 2 ≤ dist v0 v1 := by assumption
  have h02 : 2 ≤ dist v0 v2 := by assumption
  have h12 : 2 ≤ dist v1 v2 := by assumption
  have h01u : dist v0 v1 < 4 := by assumption
  have h02u : dist v0 v2 < 4 := by assumption
  have h12u : dist v1 v2 < 4 := by assumption
  obtain ⟨n0, n0u⟩ := ballAnnulus_norm_bounds hA
  obtain ⟨n1, n1u⟩ := ballAnnulus_norm_bounds hB
  obtain ⟨n2, n2u⟩ := ballAnnulus_norm_bounds hC
  exact p38_tau3_eq_taum (fun v w u => by
      have h := p38_deltaY_pos_4 0 v w u
      rwa [dist_zero_left, dist_zero_left, dist_zero_left] at h)
    n0 n0u n1 n1u n2 n2u h01 h01u h02 h02u h12 h12u

/-- HOL `DELTA_Y_POS_4POINTS` (terminal.hl:537). DISCHARGED 2026-09-28:
`delta_y` is 4× the Gram determinant of the three edge vectors `v1 − v0`,
`v2 − v0`, `v3 − v0` (via `p38_deltaX_gram`), the cross terms come from
`‖x − y‖²` dot expansions, and the Gram determinant equals
`det M · det Mᵀ = det M² ≥ 0` (`p38_det_gram_nn`). -/
theorem DELTA_Y_POS_4POINTS (v0 v1 v2 v3 : V3) :
    0 ≤ deltaY (dist v0 v1) (dist v0 v2) (dist v0 v3) (dist v2 v3)
      (dist v1 v3) (dist v1 v2) :=
  p38_deltaY_pos_4 v0 v1 v2 v3

/-! ### The public 4-point `DIHV_EQ_DIH_Y` bridge (fill wave 2026-09-30)

The apex-0 engine `p38_dihV_eq_dihY` is private; the PA21 lane
(`PackingAuto21.GAMMAX_GAMMA2_X`, the TSKAJXY3.hl:2070 assembly) consumes the
bridge in general position.  The two `¬Collinear` premises feed the matching
`0 < ups_x` factors of the engine through the Gram/Lagrange identity — the
`LocalAuto17.lean:183 upsX_pos_of_noncollinear_p17` route (`cross3`-free
re-derivation: the Gram bracket `‖v1‖²‖v2‖² − (v1·v2)²` vanishes exactly in
the Cauchy–Schwarz equality case, i.e. collinearity). -/

/-- Helper (2026-09-30, the LocalAuto17:183 `upsX_pos_of_noncollinear_p17`
twin re-mirrored on this import lane): the Gram determinant `ups_x` of an
origin-apex pair is positive as soon as the pair is non-collinear at the
origin — `ups_x = 4·(‖v1‖²‖v2‖² − (v1·v2)²)` (`p38_cos_law` + `p38_upsX_gram`),
and the bracket is forced positive by the Cauchy–Schwarz equality case. -/
private theorem p38_upsX_pos_noncollinear {v1 v2 : V3}
    (hnc : ¬ Collinear ℝ ({(0:V3), v1, v2} : Set V3)) :
    0 < upsX (‖v1‖ * ‖v1‖) (‖v2‖ * ‖v2‖) (dist v1 v2 * dist v1 v2) := by
  have hv1 : v1 ≠ 0 := by
    intro h; subst h
    exact hnc (by simpa using collinear_pair ℝ (0:V3) v2)
  have hgram : 0 < (‖v1‖ * ‖v1‖) * (‖v2‖ * ‖v2‖) - (v1 ⬝ᵥ v2) * (v1 ⬝ᵥ v2) := by
    by_contra hle
    have hAB : (‖v1‖ * ‖v1‖) * (‖v2‖ * ‖v2‖) ≤ (v1 ⬝ᵥ v2) * (v1 ⬝ᵥ v2) :=
      by linarith [not_lt.mp hle]
    have hcs : |v1 ⬝ᵥ v2| ≤ ‖v1‖ * ‖v2‖ := by
      rw [← inner_eq_dot]
      exact abs_real_inner_le_norm (x := v1) (y := v2)
    have hBA : (v1 ⬝ᵥ v2) * (v1 ⬝ᵥ v2) ≤ (‖v1‖ * ‖v1‖) * (‖v2‖ * ‖v2‖) := by
      calc (v1 ⬝ᵥ v2) * (v1 ⬝ᵥ v2)
          = |v1 ⬝ᵥ v2| * |v1 ⬝ᵥ v2| := (abs_mul_abs_self _).symm
        _ ≤ (‖v1‖ * ‖v2‖) * (‖v1‖ * ‖v2‖) := by
            nlinarith [hcs, abs_nonneg (v1 ⬝ᵥ v2),
              mul_nonneg (norm_nonneg v1) (norm_nonneg v2)]
        _ = (‖v1‖ * ‖v1‖) * (‖v2‖ * ‖v2‖) := by ring
    have hsqm : (‖v1‖ * ‖v2‖) * (‖v1‖ * ‖v2‖)
        = (‖v1‖ * ‖v1‖) * (‖v2‖ * ‖v2‖) := by ring
    have habs : |v1 ⬝ᵥ v2| = ‖v1‖ * ‖v2‖ := by
      refine (mul_self_inj_of_nonneg (abs_nonneg _)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
      rw [abs_mul_abs_self, hsqm]
      linarith
    have hinner : ‖inner ℝ v1 v2‖ = ‖v1‖ * ‖v2‖ := by
      rw [inner_eq_dot, Real.norm_eq_abs]; exact habs
    rcases ((norm_inner_eq_norm_tfae ℝ v1 v2).out 1 3).mp hinner with h0 | ⟨c, hc⟩
    · exact hv1 h0
    · exact hnc (collinear3_iff_smul (v := (0:V3)) (w := v1) (w1 := v2) hv1 |>.mpr
        ⟨c, by simpa using hc⟩)
  rw [p38_upsX_gram (‖v1‖ * ‖v1‖) (‖v2‖ * ‖v2‖) (dist v1 v2 * dist v1 v2)
    (v1 ⬝ᵥ v2) (p38_cos_law v1 v2)]
  linarith

/-- Helper (2026-09-30): `dihV` is translation invariant — the general
tetrahedron reduces to the apex-0 form of `p38_dihV_eq_dihY`. -/
private theorem p38_dihV_sub (v0 v1 v2 v3 : V3) :
    dihV v0 v1 v2 v3 = dihV 0 (v1 - v0) (v2 - v0) (v3 - v0) := by
  unfold dihV
  dsimp only
  simp only [sub_zero]

/-- Helper (2026-09-30): collinearity survives translation — the direction
the 4-point bridge needs (apex-0 triple back to general position). -/
private theorem p38_collinear_sub {v0 v1 v2 : V3}
    (h : Collinear ℝ ({(0:V3), v1 - v0, v2 - v0} : Set V3)) :
    Collinear ℝ ({v0, v1, v2} : Set V3) := by
  rw [collinear_iff_of_mem
    (show (v1 - v0 : V3) ∈ ({(0:V3), v1 - v0, v2 - v0} : Set V3) from by simp)] at h
  obtain ⟨v, hv⟩ := h
  rw [collinear_iff_of_mem (show v1 ∈ ({v0, v1, v2} : Set V3) from by simp)]
  refine ⟨v, fun p hp => ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with hp | hp | hp
  · obtain ⟨r, hr⟩ := hv (0:V3) (by simp)
    refine ⟨r, ?_⟩
    rw [hp]
    show v0 = r • v + v1
    have hr' : (0:V3) = r • v + (v1 - v0) := hr
    linear_combination (norm := module) hr'
  · exact ⟨0, by rw [hp]; simp⟩
  · obtain ⟨r, hr⟩ := hv (v2 - v0) (by simp)
    refine ⟨r, ?_⟩
    rw [hp]
    show v2 = r • v + v1
    have hr' : (v2 - v0 : V3) = r • v + (v1 - v0) := hr
    linear_combination (norm := module) hr'

/-- HOL `DIHV_EQ_DIH_Y` bridge, public 4-point form (2026-09-30; consumer:
PackingAuto21 `GAMMAX_GAMMA2_X`, TSKAJXY3.hl:2070).  At a tetrahedron the
geometric dihedral `dihV v0 v1 v2 v3` equals the analytic `dih_y` of the
squared-length box — both angles have cosine
`deltaX4 x / √(4·x1·deltaX x + deltaX4 x²)`; each `¬Collinear` premise feeds
the matching `0 < ups_x` factor through `p38_upsX_pos_noncollinear`. -/
theorem DIHV_EQ_DIH_Y_4PT (v0 v1 v2 v3 : V3)
    (h2 : ¬ Collinear ℝ ({v0, v1, v2} : Set V3))
    (h3 : ¬ Collinear ℝ ({v0, v1, v3} : Set V3)) :
    dihV v0 v1 v2 v3 =
      dihY (dist v0 v1) (dist v0 v2) (dist v0 v3) (dist v2 v3)
        (dist v1 v3) (dist v1 v2) := by
  have hnc2 : ¬ Collinear ℝ ({(0:V3), v1 - v0, v2 - v0} : Set V3) :=
    fun hc => h2 (p38_collinear_sub hc)
  have hnc3 : ¬ Collinear ℝ ({(0:V3), v1 - v0, v3 - v0} : Set V3) :=
    fun hc => h3 (p38_collinear_sub hc)
  have hw1 : 0 < ‖v1 - v0‖ := by
    refine norm_pos_iff.mpr fun h0 => h2 ?_
    rw [show v1 = v0 from sub_eq_zero.mp h0]
    exact (by simpa using collinear_pair ℝ v0 v2 :
      Collinear ℝ ({v0, v0, v2} : Set V3))
  rw [p38_dihV_sub v0 v1 v2 v3,
    p38_dihV_eq_dihY (v1 - v0) (v2 - v0) (v3 - v0) hw1
      (by
        have h := p38_deltaY_pos_4 (0:V3) (v1 - v0) (v2 - v0) (v3 - v0)
        rwa [dist_zero_left, dist_zero_left, dist_zero_left] at h)
      (p38_upsX_pos_noncollinear hnc2) (p38_upsX_pos_noncollinear hnc3)]
  rw [show ‖v1 - v0‖ = dist v0 v1 from by rw [dist_eq_norm, norm_sub_rev],
    show ‖v2 - v0‖ = dist v0 v2 from by rw [dist_eq_norm, norm_sub_rev],
    show ‖v3 - v0‖ = dist v0 v3 from by rw [dist_eq_norm, norm_sub_rev],
    show dist (v2 - v0) (v3 - v0) = dist v2 v3 from by
      rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_right],
    show dist (v1 - v0) (v3 - v0) = dist v1 v3 from by
      rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_right],
    show dist (v1 - v0) (v2 - v0) = dist v1 v2 from by
      rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_right]]

/-- The 4-point nonnegativity companion (2026-09-30): the geometric `dihV`
is nonnegative at a proper tetrahedron — the bridge `DIHV_EQ_DIH_Y_4PT`
plus `DIH_Y_NN` over the Cayley–Menger `DELTA_Y_POS_4POINTS`. -/
theorem DIHV_NN_4PT (v0 v1 v2 v3 : V3)
    (h2 : ¬ Collinear ℝ ({v0, v1, v2} : Set V3))
    (h3 : ¬ Collinear ℝ ({v0, v1, v3} : Set V3)) :
    0 ≤ dihV v0 v1 v2 v3 := by
  rw [DIHV_EQ_DIH_Y_4PT v0 v1 v2 v3 h2 h3]
  refine DIH_Y_NN _ _ _ _ _ _ (dist_pos.mpr fun h0 => h2 ?_)
    (DELTA_Y_POS_4POINTS v0 v1 v2 v3)
  rw [show v0 = v1 from h0]
  exact (by simpa using collinear_pair ℝ v1 v2 :
    Collinear ℝ ({v1, v1, v2} : Set V3))

/-- HOL `tau3_taum_d` (terminal.hl:549-567).  The six box-bound conjuncts
`&2 <= a01 /\ &2 <= a12 /\ &2 <= a02 /\ b01 <= #3.62 /\ b12 <= #3.62 /\
b02 <= #3.62` (terminal.hl:550) are part of the HOL antecedent; they force
`2 ≤ dist ≤ 3.62` on all three edges, so the box-to-vector transfer rewrites
via `tau3_taum`.  STATEMENT-FIX item 17 (2026-09-28): the r1 port dropped
them, leaving `2 ≤ dist v_i v_j` underivable and the transfer blocked on
degenerate parallel wedges (docs/statement-fix-proposals.md item 17). -/
theorem tau3_taum_d (d a01 a12 a02 b01 b12 b02 : ℝ)
    (h1 : 2 ≤ a01) (h2 : 2 ≤ a12) (h3 : 2 ≤ a02)
    (h4 : b01 ≤ 3.62) (h5 : b12 ≤ 3.62) (h6 : b02 ≤ 3.62)
    (h : ∀ y1 y2 y3 y4 y5 y6 : ℝ,
      2 ≤ y1 → y1 ≤ 2 * h0 → 2 ≤ y2 → y2 ≤ 2 * h0 → 2 ≤ y3 → y3 ≤ 2 * h0 →
      a01 ≤ y6 → y6 ≤ b01 → a12 ≤ y4 → y4 ≤ b12 → a02 ≤ y5 → y5 ≤ b02 →
      0 ≤ deltaY y1 y2 y3 y4 y5 y6 →
      d ≤ taum y1 y2 y3 y4 y5 y6)
    (v0 v1 v2 : V3) :
    2 ≤ ‖v0‖ → ‖v0‖ ≤ 2 * h0 → 2 ≤ ‖v1‖ → ‖v1‖ ≤ 2 * h0 → 2 ≤ ‖v2‖ →
    ‖v2‖ ≤ 2 * h0 → a01 ≤ dist v0 v1 → dist v0 v1 ≤ b01 →
    a12 ≤ dist v1 v2 → dist v1 v2 ≤ b12 → a02 ≤ dist v0 v2 →
    dist v0 v2 ≤ b02 → d ≤ tau3 v0 v1 v2 := by
  intro n0 n0u n1 n1u n2 n2u e01l e01u e12l e12u e02l e02u
  -- Filled 2026-09-28 (item 17): `2 ≤ ‖v_i‖ ≤ 2*h0` puts each `v_i` in
  -- `ballAnnulus`, `tau3_taum v0 v1 v2` transfers the goal to `taum`, and `h`
  -- applies at `y = (‖v0‖, ‖v1‖, ‖v2‖, dist v1 v2, dist v0 v2, dist v0 v1)`
  -- with the Cayley–Menger side condition from `p38_deltaY_pos_4 0 v0 v1 v2`
  -- under `dist_zero_left` (mirrors HOL terminal.hl:570-578).
  have hA : v0 ∈ ballAnnulus := by
    rw [ballAnnulus, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball,
      dist_zero_right]
    exact ⟨n0u, not_lt.mpr n0⟩
  have hB : v1 ∈ ballAnnulus := by
    rw [ballAnnulus, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball,
      dist_zero_right]
    exact ⟨n1u, not_lt.mpr n1⟩
  have hC : v2 ∈ ballAnnulus := by
    rw [ballAnnulus, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball,
      dist_zero_right]
    exact ⟨n2u, not_lt.mpr n2⟩
  have hΔ : 0 ≤ deltaY ‖v0‖ ‖v1‖ ‖v2‖ (dist v1 v2) (dist v0 v2)
      (dist v0 v1) := by
    have hx := p38_deltaY_pos_4 0 v0 v1 v2
    rwa [dist_zero_left, dist_zero_left, dist_zero_left] at hx
  rw [tau3_taum v0 v1 v2 hA hB hC (le_trans h1 e01l) (le_trans h3 e02l)
    (le_trans h2 e12l) (le_trans e01u h4) (le_trans e02u h6) (le_trans e12u h5)]
  exact h ‖v0‖ ‖v1‖ ‖v2‖ (dist v1 v2) (dist v0 v2) (dist v0 v1)
    n0 n0u n1 n1u n2 n2u e01l e01u e12l e12u e02l e02u hΔ

/-- HOL `tau3_taum_dfun` (terminal.hl:584-602): tau3_taum_d with the
edge-correction functional `f`; same six box-bound conjuncts
(terminal.hl:585).  STATEMENT-FIX item 17 (2026-09-28): statement alignment
as tau3_taum_d above (docs/statement-fix-proposals.md item 17). -/
theorem tau3_taum_dfun (d : ℝ) (a01 a12 a02 b01 b12 b02 : ℝ) (f : ℝ → ℝ → ℝ → ℝ)
    (h1 : 2 ≤ a01) (h2 : 2 ≤ a12) (h3 : 2 ≤ a02)
    (h4 : b01 ≤ 3.62) (h5 : b12 ≤ 3.62) (h6 : b02 ≤ 3.62)
    (h : ∀ y1 y2 y3 y4 y5 y6 : ℝ,
      2 ≤ y1 → y1 ≤ 2 * h0 → 2 ≤ y2 → y2 ≤ 2 * h0 → 2 ≤ y3 → y3 ≤ 2 * h0 →
      a01 ≤ y6 → y6 ≤ b01 → a12 ≤ y4 → y4 ≤ b12 → a02 ≤ y5 → y5 ≤ b02 →
      0 ≤ deltaY y1 y2 y3 y4 y5 y6 →
      d + f y4 y5 y6 ≤ taum y1 y2 y3 y4 y5 y6)
    (v0 v1 v2 : V3) :
    2 ≤ ‖v0‖ → ‖v0‖ ≤ 2 * h0 → 2 ≤ ‖v1‖ → ‖v1‖ ≤ 2 * h0 → 2 ≤ ‖v2‖ →
    ‖v2‖ ≤ 2 * h0 → a01 ≤ dist v0 v1 → dist v0 v1 ≤ b01 →
    a12 ≤ dist v1 v2 → dist v1 v2 ≤ b12 → a02 ≤ dist v0 v2 →
    dist v0 v2 ≤ b02 → d + f (dist v1 v2) (dist v0 v2) (dist v0 v1) ≤ tau3 v0 v1 v2 := by
  intro n0 n0u n1 n1u n2 n2u e01l e01u e12l e12u e02l e02u
  -- Filled 2026-09-28 (item 17): as `tau3_taum_d` above — `ballAnnulus`
  -- membership from the norm bounds, transfer via `tau3_taum v0 v1 v2`, then
  -- `h` at `y = (‖v0‖, ‖v1‖, ‖v2‖, dist v1 v2, dist v0 v2, dist v0 v1)` with
  -- the deltaY side condition from `p38_deltaY_pos_4 0 v0 v1 v2` under
  -- `dist_zero_left` (mirrors HOL terminal.hl:605-613).
  have hA : v0 ∈ ballAnnulus := by
    rw [ballAnnulus, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball,
      dist_zero_right]
    exact ⟨n0u, not_lt.mpr n0⟩
  have hB : v1 ∈ ballAnnulus := by
    rw [ballAnnulus, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball,
      dist_zero_right]
    exact ⟨n1u, not_lt.mpr n1⟩
  have hC : v2 ∈ ballAnnulus := by
    rw [ballAnnulus, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball,
      dist_zero_right]
    exact ⟨n2u, not_lt.mpr n2⟩
  have hΔ : 0 ≤ deltaY ‖v0‖ ‖v1‖ ‖v2‖ (dist v1 v2) (dist v0 v2)
      (dist v0 v1) := by
    have hx := p38_deltaY_pos_4 0 v0 v1 v2
    rwa [dist_zero_left, dist_zero_left, dist_zero_left] at hx
  rw [tau3_taum v0 v1 v2 hA hB hC (le_trans h1 e01l) (le_trans h3 e02l)
    (le_trans h2 e12l) (le_trans e01u h4) (le_trans e02u h6) (le_trans e12u h5)]
  exact h ‖v0‖ ‖v1‖ ‖v2‖ (dist v1 v2) (dist v0 v2) (dist v0 v1)
    n0 n0u n1 n1u n2 n2u e01l e01u e12l e12u e02l e02u hΔ

/-- HOL `taustar_taum` (terminal.hl:618). -/
theorem taustar_taum (d : ℝ) (a b : ℕ → ℕ → ℝ) (h1 : 2 ≤ a 0 1) (h2 : 2 ≤ a 1 2)
    (h3 : 2 ≤ a 0 2) (h4 : b 0 1 ≤ 3.62) (h5 : b 1 2 ≤ 3.62) (h6 : b 0 2 ≤ 3.62)
    (h : ∀ y1 y2 y3 y4 y5 y6 : ℝ,
      2 ≤ y1 → y1 ≤ 2 * h0 → 2 ≤ y2 → y2 ≤ 2 * h0 → 2 ≤ y3 → y3 ≤ 2 * h0 →
      a 0 1 ≤ y6 → y6 ≤ b 0 1 → a 1 2 ≤ y4 → y4 ≤ b 1 2 →
      a 0 2 ≤ y5 → y5 ≤ b 0 2 →
      0 ≤ deltaY y1 y2 y3 y4 y5 y6 →
      d ≤ taum y1 y2 y3 y4 y5 y6)
    (vv : ℕ → V3) (hbb : BBsV39 (mkUnadornedV39 3 d a b) vv) :
    0 ≤ taustarV39 (mkUnadornedV39 3 d a b) vv := by
  -- PROVED 2026-11-12: HOL terminal.hl:618 = `taustar3` (LA38:566) applied to
  -- the box-to-vector transfer `tau3_taum_d` (LA38:1492); the old
  -- "BLOCKED: DIHV_EQ_DIH_Y + taum_dih_y" note was stale (both upstream
  -- pieces are already true here).
  exact taustar3 d a b
    (tau3_taum_d d (a 0 1) (a 1 2) (a 0 2) (b 0 1) (b 1 2) (b 0 2)
      h1 h2 h3 h4 h5 h6 h) vv hbb

/-- Helper (2026-09-28): `setSum` over the `{i | i < 3 ∧ f i (i+1)}` index
set evaluates to the three-way `if`. -/
private theorem p38_setSum3 (f : ℕ → ℕ → Prop) (g : ℕ → ℝ) :
    setSum {i | i < 3 ∧ f i (i + 1)} g
      = (if f 0 1 then g 0 else 0) + (if f 1 2 then g 1 else 0)
        + (if f 2 3 then g 2 else 0) := by
  rw [setSum]
  have hfin : Set.Finite {i | i < 3 ∧ f i (i + 1)} :=
    Set.Finite.subset (Set.finite_Iio 3) (fun _ hx => hx.1)
  rw [dif_pos hfin]
  have hF : hfin.toFinset = Finset.filter (fun i => f i (i + 1)) (Finset.range 3) := by
    ext i
    simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq, Finset.mem_filter,
      Finset.mem_range]
  rw [hF, Finset.sum_filter,
    Finset.sum_range_succ (fun i => (if f i (i + 1) then g i else 0)) 2,
    Finset.sum_range_succ (fun i => (if f i (i + 1) then g i else 0)) 1,
    Finset.sum_range_succ (fun i => (if f i (i + 1) then g i else 0)) 0]
  simp only [Finset.sum_empty, Nat.reduceAdd, zero_add]
  ring

/-- HOL `taustar_taum_dfun` (terminal.hl:642). -/
theorem taustar_taum_dfun (d : ℝ) (a b : ℕ → ℕ → ℝ) (f : ℕ → ℕ → Prop)
    (h1 : 2 ≤ a 0 1) (h2 : 2 ≤ a 1 2) (h3 : 2 ≤ a 0 2) (h4 : b 0 1 ≤ 3.62)
    (h5 : b 1 2 ≤ 3.62) (h6 : b 0 2 ≤ 3.62)
    (h : ∀ y1 y2 y3 y4 y5 y6 : ℝ,
      2 ≤ y1 → y1 ≤ 2 * h0 → 2 ≤ y2 → y2 ≤ 2 * h0 → 2 ≤ y3 → y3 ≤ 2 * h0 →
      a 0 1 ≤ y6 → y6 ≤ b 0 1 → a 1 2 ≤ y4 → y4 ≤ b 1 2 →
      a 0 2 ≤ y5 → y5 ≤ b 0 2 →
      0 ≤ deltaY y1 y2 y3 y4 y5 y6 →
      d + 0.1 * (if isEarV39 (ScsV39.mk 3 d a a b b f (fun _ => False)
          (fun _ => False) (fun _ => False)) then 1 else -1) *
        ((if f 0 1 then cstab - y6 else 0) + (if f 1 2 then cstab - y4 else 0) +
        (if f 2 3 then cstab - y5 else 0) + 0) ≤ taum y1 y2 y3 y4 y5 y6)
    (vv : ℕ → V3) (hbb : BBsV39 (ScsV39.mk 3 d a a b b f (fun _ => False)
      (fun _ => False) (fun _ => False)) vv) :
    0 ≤ taustarV39 (ScsV39.mk 3 d a a b b f (fun _ => False) (fun _ => False)
      (fun _ => False)) vv := by
  -- PROVED 2026-11-12: HOL terminal.hl:642 = `taustar3_fun` (LA38:591) fed by
  -- `tau3_taum_dfun` (LA38:1536); `f (dist v1 v2) (dist v0 v2) (dist v0 v1)`
  -- lands in the hypothesis's `(y4, y5, y6)` slots, and the only shape
  -- mismatch — `dist v2 v0` vs `dist v0 v2` — is HOL's `DIST_SYM`.
  refine taustar3_fun d a b f ?_ vv hbb
  intro v0 v1 v2 n0 n0u n1 n1u n2 n2u e01l e01u e12l e12u e02l e02u
  rw [dist_comm v2 v0]
  exact tau3_taum_dfun d (a 0 1) (a 1 2) (a 0 2) (b 0 1) (b 1 2) (b 0 2)
    (fun y4 y5 y6 => 0.1 * (if isEarV39 (ScsV39.mk 3 d a a b b f (fun _ => False)
      (fun _ => False) (fun _ => False)) then 1 else -1) *
      ((if f 0 1 then cstab - y6 else 0) + (if f 1 2 then cstab - y4 else 0) +
       (if f 2 3 then cstab - y5 else 0) + 0))
    h1 h2 h3 h4 h5 h6 h v0 v1 v2 n0 n0u n1 n1u n2 n2u e01l e01u e12l e12u
    e02l e02u

/-! ## Section D: taum symmetry and the funlist/periodicity kit
(terminal.hl:684-1211) -/

/-- HOL `taum_sym2` (terminal.hl:684). DISCHARGED 2026-09-20: `taum` sums
`ly`-weighted `dihY` terms over the three edges from the origin; the vertex
transpositions permute those three terms, and each permuted `dihY` is related
to the original by `dihY_swap23_p38`. -/
theorem taum_sym2 (y1 y2 y3 y4 y5 y6 : ℝ) :
    taum y1 y2 y3 y4 y5 y6 = taum y2 y1 y3 y5 y4 y6 ∧
    taum y1 y2 y3 y4 y5 y6 = taum y1 y3 y2 y4 y6 y5 := by
  have e1 : dihY y2 y1 y3 y5 y4 y6 = dihY y2 y3 y1 y5 y6 y4 :=
    dihY_swap23_p38 _ _ _ _ _ _
  have e2 : dihY y1 y3 y2 y4 y6 y5 = dihY y1 y2 y3 y4 y5 y6 :=
    dihY_swap23_p38 _ _ _ _ _ _
  have e3 : dihY y3 y2 y1 y6 y5 y4 = dihY y3 y1 y2 y6 y4 y5 :=
    dihY_swap23_p38 _ _ _ _ _ _
  constructor
  · simp only [taum, solY, lnazim, e1, e2, e3]
    ring
  · simp only [taum, solY, lnazim, e1, e2, e3]
    ring

/-- HOL `MOD_4_EXPLICIT` (terminal.hl:697). -/
theorem MOD_4_EXPLICIT :
    0 % 4 = 0 ∧ 1 % 4 = 1 ∧ 2 % 4 = 2 ∧ 3 % 4 = 3 ∧ 4 % 4 = 0 ∧ 5 % 4 = 1 ∧
    6 % 4 = 2 := by
  norm_num

/-- HOL `FUNLIST_EXPLICIT` (terminal.hl:707). -/
theorem FUNLIST_EXPLICIT :
    (∀ data d k i j, funlistV39 data d k i j =
      if i % k = j % k then 0
      else assocdV39 (psort k (i, j)) (data.map fun p => (psort k p.1, p.2)) d) ∧
    (∀ (A : Type u) (data : List ((ℕ × ℕ) × A)) (u u' : A) (k i j : ℕ),
      funlistAV39 data u u' k i j =
      if i % k = j % k then u
      else assocdV39 (psort k (i, j)) (data.map fun p => (psort k p.1, p.2)) u') ∧
    0 % 3 = 0 ∧ 1 % 3 = 1 ∧ 2 % 3 = 2 ∧ 3 % 3 = 0 ∧
    (∀ x : ℝ, x = x) ∧ (0 : ℕ) ≠ 1 ∧ (0 : ℕ) ≠ 2 ∧ (1 : ℕ) ≠ 2 ∧
    (0 : ℕ) ≠ 3 ∧ (1 : ℕ) ≠ 3 ∧ (2 : ℕ) ≠ 3 ∧
    psort 3 (0, 1) = (0, 1) ∧ psort 3 (0, 2) = (0, 2) ∧ psort 3 (1, 2) = (1, 2) ∧
    psort 3 (2, 3) = (0, 2) ∧ psort 4 (0, 1) = (0, 1) ∧ psort 4 (0, 2) = (0, 2) ∧
    psort 4 (0, 3) = (0, 3) ∧ psort 4 (1, 2) = (1, 2) ∧ psort 4 (1, 3) = (1, 3) ∧
    psort 4 (2, 3) = (2, 3) ∧ psort 4 (1, 0) = (0, 1) ∧ psort 4 (2, 0) = (0, 2) ∧
    psort 4 (3, 0) = (0, 3) ∧ psort 4 (2, 1) = (1, 2) ∧ psort 4 (3, 1) = (1, 3) ∧
    psort 4 (3, 2) = (2, 3) := by
  repeat' first
    | constructor
    | (intros; rfl)
    | norm_num
    | exact fun _ => rfl
    | simp [psort]

/-- HOL `periodic2_funlist` (terminal.hl:772). -/
theorem periodic2_funlist (a : List ((ℕ × ℕ) × ℝ)) (a0 : ℝ) (k : ℕ) :
    Periodic2 (funlistV39 a a0 k) k := by
  intro i j
  constructor <;> simp [funlistV39, psort, Nat.add_mod_left]

/-- HOL `periodic2_funlistA` (terminal.hl:789). -/
theorem periodic2_funlistA {A : Type u} (j1 : List ((ℕ × ℕ) × A)) (j' j'' : A)
    (k : ℕ) : Periodic2 (funlistAV39 j1 j' j'' k) k := by
  intro i j
  constructor <;> simp [funlistAV39, psort, Nat.add_mod_left]

/-- HOL `psort_sym` (terminal.hl:806). -/
theorem psort_sym (k i j : ℕ) : psort k (i, j) = psort k (j, i) := by
  simp only [psort]
  split <;> rename_i h1 <;> split <;> rename_i h2 <;>
    first | rfl | (simp at h1 h2; omega) |
      (have := Nat.le_antisymm h1 h2; simp [this])

/-- HOL `funlist_sym` (terminal.hl:817). -/
theorem funlist_sym (k : ℕ) (a : List ((ℕ × ℕ) × ℝ)) (a0 : ℝ) (i j : ℕ) :
    funlistV39 a a0 k i j = funlistV39 a a0 k j i := by
  simp only [funlistV39, psort_sym, eq_comm (a := i % k) (b := j % k)]

/-- HOL `funlistA_sym` (terminal.hl:830). -/
theorem funlistA_sym {A : Type u} (k : ℕ) (a : List ((ℕ × ℕ) × A)) (a0 a1 : A)
    (i j : ℕ) : funlistAV39 a a0 a1 k i j = funlistAV39 a a0 a1 k j i := by
  simp only [funlistAV39, psort_sym, eq_comm (a := i % k) (b := j % k)]

/-- HOL `funlist_diag` (terminal.hl:843). -/
theorem funlist_diag (a : List ((ℕ × ℕ) × ℝ)) (a0 : ℝ) (k i : ℕ) :
    funlistV39 a a0 k i i = 0 := by
  simp [funlistV39]

/-- HOL `funlistA_diag` (terminal.hl:851). -/
theorem funlistA_diag {A : Type u} (j1 : List ((ℕ × ℕ) × A)) (j2 j3 : A) (k i : ℕ) :
    funlistAV39 j1 j2 j3 k i i = j2 := by
  simp [funlistAV39]

/-- HOL `funlistA_empty` (terminal.hl:859; the HOL `F` diagonal at the
`Prop` instance). -/
theorem funlistA_empty (k : ℕ) :
    funlistAV39 [] False False (A := Prop) k = fun _ _ => False := by
  funext i j
  simp [funlistAV39, assocdV39]

/-- HOL `is_scs_funlist` (terminal.hl:1002). -/
theorem is_scs_funlist (k : ℕ) (d a0 b0 : ℝ) (j0 : Prop)
    (a : List ((ℕ × ℕ) × ℝ)) (b : List ((ℕ × ℕ) × ℝ))
    (j1 : List ((ℕ × ℕ) × Prop)) (u u' u'' : ℕ → Prop)
    (h1 : d < 0.9) (h2 : 3 ≤ k) (h3 : k ≤ 6)
    (h4 : Periodic u k) (h5 : Periodic u' k) (h6 : Periodic u'' k)
    (h7 : ∀ i j : ℕ, i < j ∧ j < k →
      funlistV39 a a0 k i j ≤ funlistV39 b b0 k i j)
    (h8 : ∀ i j : ℕ, i < j ∧ j < k → 2 ≤ funlistV39 a a0 k i j)
    (h9 : ∀ i : ℕ, i < 3 ∧ k = 3 → funlistV39 b b0 k i (i + 1) < 4)
    (h10 : ∀ i : ℕ, i < k ∧ 3 < k → funlistV39 b b0 k i (i + 1) ≤ cstab)
    (h11 : ∀ i j : ℕ, i < j ∧ j < k ∧ funlistAV39 j1 False j0 k i j →
      funlistV39 a a0 k i j = Real.sqrt 8 ∧ funlistV39 b b0 k i j = cstab)
    (h12 : ∀ i j : ℕ, i < j ∧ j < k ∧ funlistAV39 j1 False j0 k i j →
      j = i + 1 ∨ (i = 0 ∧ j + 1 = k))
    (h13 : {i : ℕ | i < k ∧ (2 * h0 < funlistV39 b b0 k i (i + 1) ∨
        2 < funlistV39 a a0 k i (i + 1))}.ncard + k ≤ 6) :
    isScsV39 (ScsV39.mk k d (funlistV39 a a0 k) (funlistV39 a a0 k)
      (funlistV39 b b0 k) (funlistV39 b b0 k) (funlistAV39 j1 False j0 k)
      u u' u'') := by
  have hk0 : k ≠ 0 := fun hc => by rw [hc] at h2; norm_num at h2
  have hFred : ∀ i j : ℕ, funlistV39 a a0 k i j =
      funlistV39 a a0 k (i % k) (j % k) :=
    fun i j => by simp only [funlistV39, psort, Nat.mod_mod]
  have hGred : ∀ i j : ℕ, funlistV39 b b0 k i j =
      funlistV39 b b0 k (i % k) (j % k) :=
    fun i j => by simp only [funlistV39, psort, Nat.mod_mod]
  have hJred : ∀ i j : ℕ, funlistAV39 j1 False j0 k i j ↔
      funlistAV39 j1 False j0 k (i % k) (j % k) :=
    fun i j => by simp only [funlistAV39, psort, Nat.mod_mod]
  refine ⟨h1, h2, h3, h4, h5, h6, h6, periodic2_funlist a a0 k,
    periodic2_funlist a a0 k, periodic2_funlist b b0 k,
    periodic2_funlist b b0 k, periodic2_funlistA j1 False j0 k,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [ScsV39.mk]
  · intro i j
    exact ⟨funlist_sym k a a0 i j, funlist_sym k a a0 i j,
      funlist_sym k b b0 i j, funlist_sym k b b0 i j,
      funlistA_sym k j1 False j0 i j⟩
  · intro i j
    rw [hFred i j, hGred i j]
    rcases Nat.lt_trichotomy (i % k) (j % k) with hlt | heq | hgt
    · exact ⟨le_refl _, h7 _ _ ⟨hlt, Nat.mod_lt _ (Nat.pos_of_ne_zero hk0)⟩,
        le_refl _⟩
    · rw [heq, funlist_diag, funlist_diag]
      exact ⟨le_refl _, le_refl _, le_refl _⟩
    · rw [funlist_sym k a a0, funlist_sym k b b0]
      exact ⟨le_refl _, h7 _ _ ⟨hgt, Nat.mod_lt _ (Nat.pos_of_ne_zero hk0)⟩,
        le_refl _⟩
  · intro i
    exact funlist_diag a a0 k i
  · intro i j hijk
    obtain ⟨hik, hjk, hne⟩ := hijk
    rw [hFred i j, Nat.mod_eq_of_lt hik, Nat.mod_eq_of_lt hjk]
    rcases Nat.lt_trichotomy i j with hlt | heq | hgt
    · exact h8 i j ⟨hlt, hjk⟩
    · exact absurd heq hne
    · rw [funlist_sym k a a0]
      exact h8 j i ⟨hgt, hik⟩
  · intro i hk3
    subst hk3
    have hb : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
    rw [hGred i (i + 1)]
    rcases hb with h0 | h1 | h2'
    · rw [h0, show (i + 1) % 3 = 1 by omega]
      exact h9 0 ⟨by norm_num, rfl⟩
    · rw [h1, show (i + 1) % 3 = 2 by omega]
      exact h9 1 ⟨by norm_num, rfl⟩
    · rw [h2', show (i + 1) % 3 = 0 by omega]
      have hx : funlistV39 b b0 3 2 0 = funlistV39 b b0 3 2 (2 + 1) := by
        simp [funlistV39, psort]
      rw [hx]
      exact h9 2 ⟨by norm_num, rfl⟩
  · intro i hik
    have hred : funlistV39 b b0 k i (i + 1) =
        funlistV39 b b0 k (i % k) (i % k + 1) := by
      simp only [funlistV39, psort, Nat.add_mod, Nat.mod_mod]
    rw [hred]
    exact h10 _ ⟨Nat.mod_lt i (Nat.pos_of_ne_zero hk0), hik⟩
  · intro i j hjJ
    rw [hJred i j] at hjJ
    have key : ∀ p q : ℕ, p < k → q < k →
        funlistAV39 j1 False j0 k p q →
        q % k = (p + 1) % k ∨ p % k = (q + 1) % k := by
      intro p q hpk hqk hJ
      rw [Nat.mod_eq_of_lt hpk, Nat.mod_eq_of_lt hqk]
      simp only [funlistAV39, Nat.mod_mod] at hJ
      by_cases he : p = q
      · subst he
        simp at hJ
      · rcases Nat.lt_trichotomy p q with hlt | heq | hgt
        · rcases h12 p q ⟨hlt, hqk, hJ⟩ with heq' | hwrap
          · left
            rw [heq', Nat.mod_eq_of_lt (by omega : p + 1 < k)]
          · obtain ⟨hp0, hq1⟩ := hwrap
            subst hp0
            subst hq1
            right
            simp
        · exact absurd heq he
        · have hJqp : funlistAV39 j1 False j0 k q p := by
            rw [funlistA_sym k j1 False j0]
            exact hJ
          rcases h12 q p ⟨hgt, hpk, hJqp⟩ with heq'' | hwrap
          · right
            rw [heq'', Nat.mod_eq_of_lt (by omega : q + 1 < k)]
          · obtain ⟨hq0, hp1⟩ := hwrap
            subst hq0
            subst hp1
            left
            simp
    have hred := key (i % k) (j % k) (Nat.mod_lt i (Nat.pos_of_ne_zero hk0))
      (Nat.mod_lt j (Nat.pos_of_ne_zero hk0)) hjJ
    rwa [Nat.mod_mod, Nat.mod_mod, Nat.mod_add_mod, Nat.mod_add_mod] at hred
  · intro i j hjJ
    rw [hJred i j] at hjJ
    rw [hFred i j, hGred i j]
    have hik := Nat.mod_lt i (Nat.pos_of_ne_zero hk0)
    have hjk := Nat.mod_lt j (Nat.pos_of_ne_zero hk0)
    rcases Nat.lt_trichotomy (i % k) (j % k) with hlt | heq | hgt
    · exact h11 _ _ ⟨hlt, hjk, hjJ⟩
    · rw [heq] at hjJ
      simp only [funlistAV39, Nat.mod_mod, reduceIte] at hjJ
    · have hJqp : funlistAV39 j1 False j0 k (j % k) (i % k) := by
        rw [funlistA_sym k j1 False j0]
        exact hjJ
      obtain ⟨e1, e2⟩ := h11 (j % k) (i % k) ⟨hgt, hik, hJqp⟩
      rw [funlist_sym k a a0, funlist_sym k b b0]
      exact ⟨e1, e2⟩
  · exact h13

/-- HOL `is_ear_scs3` (terminal.hl:1103). DISCHARGED 2026-09-20: the
`is_ear_v39` unfolding — `unadorned_v39`/`k = 3`/`d = 0.11` are `rfl` for the
`scs_v39 (3, #0.11, a, a, b, b, jf, {}, {}, {})` record. -/
theorem is_ear_scs3 (a b : ℕ → ℕ → ℝ) (jf : ℕ → ℕ → Prop) :
    isEarV39 (ScsV39.mk 3 0.11 a a b b jf (fun _ => False) (fun _ => False)
      (fun _ => False)) ↔
    isScsV39 (ScsV39.mk 3 0.11 a a b b jf (fun _ => False) (fun _ => False)
      (fun _ => False)) ∧ (∀ i, b i i = 0) ∧
    (∃ i, {j | j < 3 ∧ jf j (j + 1)} = {i} ∧ a i (i + 1) = Real.sqrt 8 ∧
      b i (i + 1) = cstab ∧
      (∀ j, j < 3 ∧ j ≠ i → a j (j + 1) = 2 ∧ b j (j + 1) = 2 * h0)) := by
  constructor
  · intro h
    unfold isEarV39 at h
    obtain ⟨hscs, -, -, -, hdiag, hex⟩ := h
    exact ⟨hscs, hdiag, hex⟩
  · rintro ⟨hscs, hdiag, hex⟩
    refine ⟨hscs, ?_, rfl, rfl, hdiag, hex⟩
    unfold unadornedV39
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- HOL `is_scs_scs3` (terminal.hl:1126). -/
theorem is_scs_scs3 (d : ℝ) (a : List ((ℕ × ℕ) × ℝ)) (a0 : ℝ)
    (b : List ((ℕ × ℕ) × ℝ)) (b0 : ℝ) (jf : List ((ℕ × ℕ) × Prop)) (j0 : Prop)
    (h1 : d < 0.9)
    (h2 : funlistV39 a a0 3 0 1 ≤ funlistV39 b b0 3 0 1)
    (h3 : funlistV39 a a0 3 0 2 ≤ funlistV39 b b0 3 0 2)
    (h4 : funlistV39 a a0 3 1 2 ≤ funlistV39 b b0 3 1 2)
    (h5 : 2 ≤ funlistV39 a a0 3 0 1)
    (h6 : 2 ≤ funlistV39 a a0 3 1 2)
    (h7 : 2 ≤ funlistV39 a a0 3 0 2)
    (h8 : funlistV39 b b0 3 0 1 < 4)
    (h9 : funlistV39 b b0 3 0 2 < 4)
    (h10 : funlistV39 b b0 3 1 2 < 4)
    (h11 : ∀ i j : ℕ, i < j ∧ j < 3 ∧ funlistAV39 jf False j0 3 i j →
      funlistV39 a a0 3 i j = Real.sqrt 8 ∧ funlistV39 b b0 3 i j = cstab) :
    isScsV39 (ScsV39.mk 3 d (funlistV39 a a0 3) (funlistV39 a a0 3)
      (funlistV39 b b0 3) (funlistV39 b b0 3)       (funlistAV39 jf False j0 3)
      (fun _ => False) (fun _ => False) (fun _ => False)) := by
  refine is_scs_funlist 3 d a0 b0 j0 a b jf (fun _ => False) (fun _ => False)
    (fun _ => False) h1 (by norm_num) (by norm_num)
    (periodic_empty _) (periodic_empty _) (periodic_empty _) ?_ ?_ ?_ ?_ h11 ?_ ?_
  · rintro i j ⟨hij, hj3⟩
    rcases (by omega : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2)) with
      h01 | h02 | h12'
    · obtain ⟨rfl, rfl⟩ := h01
      exact h2
    · obtain ⟨rfl, rfl⟩ := h02
      exact h3
    · obtain ⟨rfl, rfl⟩ := h12'
      exact h4
  · rintro i j ⟨hij, hj3⟩
    rcases (by omega : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2)) with
      h01 | h02 | h12'
    · obtain ⟨rfl, rfl⟩ := h01
      exact h5
    · obtain ⟨rfl, rfl⟩ := h02
      exact h7
    · obtain ⟨rfl, rfl⟩ := h12'
      exact h6
  · rintro i ⟨hi, -⟩
    have hb : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hb with h0 | h1' | h2'
    · subst h0; exact h8
    · subst h1'; exact h10
    · subst h2'
      have hx : funlistV39 b b0 3 2 (2 + 1) = funlistV39 b b0 3 0 2 := by
        simp [funlistV39, psort]
      rw [hx]
      exact h9
  · rintro i ⟨-, h3lt⟩
    exact absurd h3lt (by norm_num)
  · rintro i j ⟨hij, hj3⟩
    rcases (by omega : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2)) with
      h01 | h02 | h12'
    · obtain ⟨rfl, rfl⟩ := h01
      exact Or.inl rfl
    · obtain ⟨rfl, rfl⟩ := h02
      exact Or.inr ⟨rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := h12'
      exact Or.inl rfl
  · have hnc : {i | i < 3 ∧ (2 * h0 < funlistV39 b b0 3 i (i + 1) ∨
        2 < funlistV39 a a0 3 i (i + 1))}.ncard ≤ ({0, 1, 2} : Set ℕ).ncard := by
      refine Set.ncard_le_ncard ?_ ?_
      · intro x hx
        simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
        obtain ⟨hx1, -⟩ := hx
        omega
      · exact Set.toFinite _
    have h3 : ({0, 1, 2} : Set ℕ).ncard = 3 := by simp
    omega

/-- HOL `is_scs_ear_3603097872` (terminal.hl:1186). -/
theorem is_scs_ear_3603097872 :
    isScsV39 (ScsV39.mk 3 0.11
      (funlistV39 [((0, 1), Real.sqrt 8)] 2 3) (funlistV39 [((0, 1), Real.sqrt 8)] 2 3)
      (funlistV39 [((0, 1), cstab)] (2 * h0) 3) (funlistV39 [((0, 1), cstab)] (2 * h0) 3)
      (funlistAV39 [((0, 1), True)] False False 3)
      (fun _ => False) (fun _ => False) (fun _ => False)) := by
  have hF01 : funlistV39 [((0, 1), Real.sqrt 8)] 2 3 0 1 = Real.sqrt 8 := by
    simp [funlistV39, psort, assocdV39]
  have hG01 : funlistV39 [((0, 1), cstab)] (2 * h0) 3 0 1 = cstab := by
    simp [funlistV39, psort, assocdV39]
  have hF12 : funlistV39 [((0, 1), Real.sqrt 8)] 2 3 1 2 = 2 := by
    simp [funlistV39, psort, assocdV39]
  have hG12 : funlistV39 [((0, 1), cstab)] (2 * h0) 3 1 2 = 2 * h0 := by
    simp [funlistV39, psort, assocdV39]
  refine is_scs_scs3 0.11 [((0, 1), Real.sqrt 8)] 2 [((0, 1), cstab)] (2 * h0)
    [((0, 1), True)] False (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hF01, hG01]
    exact (Real.sqrt_le_left (by norm_num [cstab])).mpr
      (by norm_num : (8:ℝ) ≤ (3.01:ℝ) ^ 2)
  · show (2:ℝ) ≤ 2 * h0
    norm_num [h0]
  · show (2:ℝ) ≤ 2 * h0
    norm_num [h0]
  · rw [hF01]
    have h8sq : (2.828427:ℝ) ^ 2 < 8 := by norm_num
    exact le_trans (by norm_num : (2:ℝ) ≤ 2.828427)
      (le_of_lt ((Real.lt_sqrt (by norm_num)).mpr h8sq))
  · show (2:ℝ) ≤ 2
    norm_num
  · show (2:ℝ) ≤ 2
    norm_num
  · show (cstab:ℝ) < 4
    norm_num [cstab]
  · show (2 * h0:ℝ) < 4
    norm_num [h0]
  · show (2 * h0:ℝ) < 4
    norm_num [h0]
  · rintro i j ⟨hij, hJ⟩
    rcases (by omega : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2)) with
      h01 | h02 | h12'
    · obtain ⟨rfl, rfl⟩ := h01
      exact ⟨hF01, hG01⟩
    · obtain ⟨rfl, rfl⟩ := h02
      simp [funlistAV39, psort, assocdV39] at hJ
    · obtain ⟨rfl, rfl⟩ := h12'
      simp [funlistAV39, psort, assocdV39] at hJ

/-- HOL `REAL_FINITE_MIN_EXISTS` (terminal.hl:1213); the name is taken by an
imported twin, so the `_p38` suffix is used. -/
theorem REAL_FINITE_MIN_EXISTS_p38 (S : Set ℝ) (hfin : S.Finite)
    (hne : S.Nonempty) :
    ∃ m, m ∈ S ∧ ∀ x ∈ S, m ≤ x := by
  exact ⟨sInf S, hne.csInf_mem hfin, fun x hx => csInf_le hfin.bddBelow hx⟩

/-- HOL `REAL_WLOG_SQUARE_LEMMA` (terminal.hl:1217). -/
theorem REAL_WLOG_SQUARE_LEMMA (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop)
    (hrot : ∀ y1 y2 y3 y4 y5 y6 : ℝ,
      P y1 y2 y3 y4 y5 y6 = P y2 y3 y4 y1 y6 y5)
    (hmax : ∀ y1 y2 y3 y4 y5 y6 : ℝ, y2 ≤ y1 → y3 ≤ y1 → y4 ≤ y1 →
      P y1 y2 y3 y4 y5 y6) :
    ∀ y1 y2 y3 y4 y5 y6 : ℝ, P y1 y2 y3 y4 y5 y6 := by
  intro y1 y2 y3 y4 y5 y6
  have r1 : P y1 y2 y3 y4 y5 y6 = P y2 y3 y4 y1 y6 y5 := hrot _ _ _ _ _ _
  have r2 : P y2 y3 y4 y1 y6 y5 = P y3 y4 y1 y2 y5 y6 := hrot _ _ _ _ _ _
  have r3 : P y3 y4 y1 y2 y5 y6 = P y4 y1 y2 y3 y6 y5 := hrot _ _ _ _ _ _
  rcases le_total y2 y1 with h21 | h12
  · rcases le_total y3 y1 with h31 | h13
    · rcases le_total y4 y1 with h41 | h14
      · exact hmax _ _ _ _ _ _ h21 h31 h41
      · rw [r1, r2, r3]
        exact hmax _ _ _ _ _ _ h14 (le_trans h21 h14)
          (le_trans h31 h14)
    · rcases le_total y4 y3 with h43 | h34
      · rw [r1, r2]
        exact hmax _ _ _ _ _ _ h43 h13 (le_trans h21 h13)
      · rw [r1, r2, r3]
        exact hmax _ _ _ _ _ _ (h13.trans h34)
          (h21.trans (h13.trans h34)) h34
  · rcases le_total y3 y2 with h32 | h23
    · rcases le_total y4 y2 with h42 | h24
      · rw [r1]
        exact hmax _ _ _ _ _ _ h32 h42 h12
      · rw [r1, r2, r3]
        exact hmax _ _ _ _ _ _ (h12.trans h24) h24 (h32.trans h24)
    · rcases le_total y4 y3 with h43 | h34
      · rw [r1, r2]
        exact hmax _ _ _ _ _ _ h43 (h12.trans h23) h23
      · rw [r1, r2, r3]
        exact hmax _ _ _ _ _ _ (h12.trans (h23.trans h34))
          (h23.trans h34) h34

/-- HOL `REAL_WLOG_SQUARE2_LEMMA` (terminal.hl:1237). -/
theorem REAL_WLOG_SQUARE2_LEMMA (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop)
    (hrot : ∀ y1 y2 y3 y4 y5 y6 : ℝ,
      P y1 y2 y3 y4 y5 y6 = P y2 y3 y4 y1 y6 y5 ∧
      P y1 y2 y3 y4 y5 y6 = P y1 y4 y3 y2 y6 y5)
    (hmax : ∀ y1 y2 y3 y4 y5 y6 : ℝ, y2 ≤ y1 → y3 ≤ y1 → y4 ≤ y1 → y4 ≤ y2 →
      P y1 y2 y3 y4 y5 y6) :
    ∀ y1 y2 y3 y4 y5 y6 : ℝ, P y1 y2 y3 y4 y5 y6 := by
  intro y1 y2 y3 y4 y5 y6
  have rot1 : P y1 y2 y3 y4 y5 y6 = P y2 y3 y4 y1 y6 y5 := hrot _ _ _ _ _ _ |>.1
  have rot2 : P y2 y3 y4 y1 y6 y5 = P y3 y4 y1 y2 y5 y6 := hrot _ _ _ _ _ _ |>.1
  have rot3 : P y3 y4 y1 y2 y5 y6 = P y4 y1 y2 y3 y6 y5 := hrot _ _ _ _ _ _ |>.1
  have ref1 : P y1 y2 y3 y4 y5 y6 = P y1 y4 y3 y2 y6 y5 := hrot _ _ _ _ _ _ |>.2
  have ref2 : P y2 y3 y4 y1 y6 y5 = P y2 y1 y4 y3 y5 y6 := hrot _ _ _ _ _ _ |>.2
  have ref3 : P y3 y4 y1 y2 y5 y6 = P y3 y2 y1 y4 y6 y5 := hrot _ _ _ _ _ _ |>.2
  have ref4 : P y4 y1 y2 y3 y6 y5 = P y4 y3 y2 y1 y5 y6 := hrot _ _ _ _ _ _ |>.2
  rcases le_total y2 y1 with h21 | h12
  · rcases le_total y3 y1 with h31 | h13
    · rcases le_total y4 y1 with h41 | h14
      · rcases le_total y4 y2 with h42 | h24
        · -- head y1, direct
          exact hmax _ _ _ _ _ _ h21 h31 h41 h42
        · -- head y1, reflected (2nd = y4, 4th = y2)
          rw [ref1]
          exact hmax _ _ _ _ _ _ h41 h31 h21 h24
      · -- y1 ≤ y4: head y4 (three rotations); middle pair (y1, y3)
        rcases le_total y3 y1 with h31' | h13'
        · rw [rot1, rot2, rot3]
          exact hmax _ _ _ _ _ _ h14 (h21.trans h14) (h31.trans h14) h31'
        · rw [rot1, rot2, rot3, ref4]
          exact hmax _ _ _ _ _ _ (h31.trans h14) (h21.trans h14) h14 h13'
    · -- y1 ≤ y3
      rcases le_total y4 y1 with h41 | h14
      · -- head y3 (two rotations); middle pair (y4, y2)
        rcases le_total y2 y4 with h42' | h24'
        · rw [rot1, rot2]
          exact hmax _ _ _ _ _ _ (h41.trans h13) h13 (h21.trans h13) h42'
        · rw [rot1, rot2, ref3]
          exact hmax _ _ _ _ _ _ (h21.trans h13) h13 (h41.trans h13) h24'
      · -- y1 ≤ y4: compare y3, y4
        rcases le_total y4 y3 with h43 | h34
        · -- head y3; middle pair (y4, y2)
          rcases le_total y2 y4 with h42' | h24'
          · rw [rot1, rot2]
            exact hmax _ _ _ _ _ _ h43 h13 (h21.trans h13) h42'
          · rw [rot1, rot2, ref3]
            exact hmax _ _ _ _ _ _ (h21.trans h13) h13 h43 h24'
        · -- head y4; middle pair (y1, y3)
          rcases le_total y3 y1 with h31' | h13'
          · rw [rot1, rot2, rot3]
            exact hmax _ _ _ _ _ _ h14 (h21.trans h14) h34 h31'
          · rw [rot1, rot2, rot3, ref4]
            exact hmax _ _ _ _ _ _ h34 (h21.trans h14) h14 h13'
  · -- y2 ≤ y1
    rcases le_total y3 y2 with h32 | h23
    · rcases le_total y4 y2 with h42 | h24
      · -- head y2 (one rotation); middle pair (y3, y1)
        rcases le_total y1 y3 with h13' | h31'
        · rw [rot1]
          exact hmax _ _ _ _ _ _ h32 h42 h12 h13'
        · rw [rot1, ref2]
          exact hmax _ _ _ _ _ _ h12 h42 h32 h31'
      · -- y2 ≤ y4: head y4; middle pair (y1, y3)
        rcases le_total y3 y1 with h31' | h13'
        · rw [rot1, rot2, rot3]
          exact hmax _ _ _ _ _ _ (h12.trans h24) h24 (h32.trans h24) h31'
        · rw [rot1, rot2, rot3, ref4]
          exact hmax _ _ _ _ _ _ (h32.trans h24) h24 (h12.trans h24) h13'
    · -- y2 ≤ y3
      rcases le_total y4 y3 with h43 | h34
      · -- head y3 (two rotations); middle pair (y4, y2)
        rcases le_total y2 y4 with h42' | h24'
        · rw [rot1, rot2]
          exact hmax _ _ _ _ _ _ h43 (h12.trans h23) h23 h42'
        · rw [rot1, rot2, ref3]
          exact hmax _ _ _ _ _ _ h23 (h12.trans h23) h43 h24'
      · -- y3 ≤ y4: head y4; middle pair (y1, y3)
        rcases le_total y3 y1 with h31' | h13'
        · rw [rot1, rot2, rot3]
          exact hmax _ _ _ _ _ _ (h12.trans (h23.trans h34))
            (h23.trans h34) h34 h31'
        · rw [rot1, rot2, rot3, ref4]
          exact hmax _ _ _ _ _ _ h34 (h23.trans h34)
            (h12.trans (h23.trans h34)) h13'

/-! ## Section E: the fan / azim bank (terminal.hl:1254-2230) -/

/-! ### Proof-fill kit (2026-09-28): periodic-cycle helpers shared by the
`EE_vv`/`tau_fun_azim`/`vv_rho_node1`/`ITER_vv_rho_node1`/`vv_azim_le`/
`convex_local_fan_azim_le_pi` discharges. -/

/-- Helper (proved here 2026-09-28): transfer of a successor-residue
equality back to the indices. -/
private theorem nat_succ_mod_p38 {k : ℕ} (hk : 0 < k) {a b : ℕ}
    (h : (a + 1) % k = (b + 1) % k) : a % k = b % k := by
  have e1 : a % k = (a + k) % k := (Nat.add_mod_right a k).symm
  have e2 : a + k = a + 1 + (k - 1) := by omega
  have e3 : b + k = b + 1 + (k - 1) := by omega
  rw [e1, e2, Nat.add_mod, h, ← Nat.add_mod, ← e3, Nat.add_mod_right]

/-- Helper (proved here 2026-09-28): transfer of a successor-residue
equality with a plain residue target to the shifted index. -/
private theorem nat_pred_mod_p38 {k : ℕ} (hk : 0 < k) {a b : ℕ}
    (h : (a + 1) % k = b % k) : a % k = (b + (k - 1)) % k := by
  have e1 : a % k = (a + k) % k := (Nat.add_mod_right a k).symm
  have e2 : a + k = a + 1 + (k - 1) := by omega
  rw [e1, e2, Nat.add_mod, h]
  exact (Nat.add_mod b (k - 1) k).symm

/-- Helper (proved here 2026-09-28): `vv` only sees the residue along one
period (the `Oxl_def.periodic_mod` down-pass; kept local because
`periodic_vv_inj` sits later in the file). -/
private theorem cycle_vv_mod_p38 {vv : ℕ → V3} {k : ℕ} (hper : Periodic vv k)
    (hk0 : 0 < k) (a : ℕ) : vv a = vv (a % k) := by
  have hdown : ∀ a : ℕ, vv a = vv (a % k) := by
    intro a
    induction a using Nat.strong_induction_on with
    | _ a ih =>
      rcases Nat.lt_or_ge a k with hak | hak
      · rw [Nat.mod_eq_of_lt hak]
      · rw [show a = (a - k) + k by omega, hper (a - k), ih (a - k) (by omega),
          Nat.add_mod_right]
  exact hdown a

/-- Helper (proved here 2026-09-28): equal vertices give equal residues. -/
private theorem cycle_mod_inj_p38 {vv : ℕ → V3} {k : ℕ} (hper : Periodic vv k)
    (hk0 : 0 < k) (hinj : ∀ i j : ℕ, i < k ∧ j < k ∧ vv i = vv j → i = j)
    {a b : ℕ} (h : vv a = vv b) : a % k = b % k := by
  rw [cycle_vv_mod_p38 hper hk0 a, cycle_vv_mod_p38 hper hk0 b] at h
  exact hinj (a % k) (b % k) ⟨Nat.mod_lt a (by omega), Nat.mod_lt b (by omega), h⟩

/-- Helper (proved here 2026-09-28): equal residues give equal vertices. -/
private theorem cycle_mod_congr_p38 {vv : ℕ → V3} {k : ℕ} (hper : Periodic vv k)
    (hk0 : 0 < k) {a b : ℕ} (h : a % k = b % k) : vv a = vv b := by
  rw [cycle_vv_mod_p38 hper hk0 a, h, cycle_vv_mod_p38 hper hk0 b]

/-- Helper (proved here 2026-09-28): the cycle successor is never the same
vertex once `3 ≤ k`. -/
private theorem cycle_succ_ne_p38 {vv : ℕ → V3} {k : ℕ} (hper : Periodic vv k)
    (hk : 3 ≤ k) (hinj : ∀ i j : ℕ, i < k ∧ j < k ∧ vv i = vv j → i = j)
    (j : ℕ) : vv (j + 1) ≠ vv j := by
  have hk0 : 0 < k := by omega
  intro he
  have h4 : (j % k + 1) % k = j % k := by
    rw [Nat.mod_add_mod j k 1, cycle_mod_inj_p38 hper hk0 hinj he]
  have hr : j % k < k := Nat.mod_lt j hk0
  rcases Nat.lt_or_ge (j % k + 1) k with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at h4; omega
  · rw [Nat.mod_eq_sub_mod hge] at h4
    rw [Nat.mod_eq_of_lt (by omega : j % k + 1 - k < k)] at h4
    omega

/-- Helper (proved here 2026-09-28): the two cycle neighbours of `vv i` are
distinct once `3 ≤ k`. -/
private theorem cycle_edge_ne_p38 {vv : ℕ → V3} {k : ℕ} (hper : Periodic vv k)
    (hk : 3 ≤ k) (hinj : ∀ i j : ℕ, i < k ∧ j < k ∧ vv i = vv j → i = j)
    (i : ℕ) : vv (i + 1) ≠ vv (i + (k - 1)) := by
  have hk0 : 0 < k := by omega
  intro he
  have hres := cycle_mod_inj_p38 hper hk0 hinj he
  have h2 : (i + 2) % k = i % k := by
    have t1 : (i + 2) % k = ((i + 1) % k + 1) % k :=
      (Nat.mod_add_mod (i + 1) k 1).symm
    rw [t1, hres, Nat.mod_add_mod (i + (k - 1)) k 1,
      show i + (k - 1) + 1 = i + k by omega, Nat.add_mod_right]
  have hr : i % k < k := Nat.mod_lt i hk0
  have h3 : (i % k + 2) % k = i % k := by
    rw [Nat.mod_add_mod i k 2]; exact h2
  rcases Nat.lt_or_ge (i % k + 2) k with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at h3; omega
  · rw [Nat.mod_eq_sub_mod hge] at h3
    rw [Nat.mod_eq_of_lt (by omega : i % k + 2 - k < k)] at h3
    omega

/-- HOL `EE_vv` (terminal.hl:1254). DISCHARGED 2026-09-28: both inclusions
reduce, over the dart-pair equality `{vv j, vv (j + 1)} = {vv i, ww}`, to
`periodic_vv_inj` residue transfers (the degenerate singletons force
`vv (j + 1) = vv j`, excluded by `cycle_succ_ne_p38`). -/
theorem EE_vv (vv : ℕ → V3) (k i : ℕ) (hper : Periodic vv k) (hk : 3 ≤ k)
    (hinj : ∀ i j : ℕ, i < k ∧ j < k ∧ vv i = vv j → i = j) :
    ee (vv i) (Set.range fun i => {vv i, vv (i + 1)}) =
      {vv (i + 1), vv (i + (k - 1))} := by
  have hk0 : 0 < k := by omega
  have hsucc := cycle_succ_ne_p38 hper hk hinj
  ext ww
  simp only [ee, Set.mem_setOf_eq, Set.mem_range, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨j, hj⟩
    -- hj : {vv j, vv (j + 1)} = {vv i, ww}
    have hvj : vv j = vv i ∨ vv j = ww := by
      have hm : vv j ∈ ({vv i, ww} : Set V3) := by rw [← hj]; simp
      simpa using hm
    have hvj1 : vv (j + 1) = vv i ∨ vv (j + 1) = ww := by
      have hm : vv (j + 1) ∈ ({vv i, ww} : Set V3) := by rw [← hj]; simp
      simpa using hm
    have hww : ww = vv j ∨ ww = vv (j + 1) := by
      have hm : ww ∈ ({vv j, vv (j + 1)} : Set V3) := by rw [hj]; simp
      simpa using hm
    rcases hvj with hAv | hAv
    · rcases hww with hBw | hBw
      · -- ww = vv j: the dart pair collapses to a singleton
        exfalso
        rw [← hAv] at hvj1
        rcases hvj1 with h | h
        · exact absurd h (hsucc j)
        · exact absurd (h.trans hBw) (hsucc j)
      · -- ww = vv (j + 1): residue transfer to the cycle successor
        refine Or.inl ?_
        have e1 : j % k = i % k := cycle_mod_inj_p38 hper hk0 hinj hAv
        have e2 : (j + 1) % k = (i + 1) % k := by
          rw [← Nat.mod_add_mod j k 1, e1, Nat.mod_add_mod i k 1]
        exact hBw.trans (cycle_mod_congr_p38 hper hk0 e2)
    · -- vv j = ww
      rcases hvj1 with hAv1 | hAv1
      · -- vv (j + 1) = vv i: residue transfer to the cycle predecessor
        refine Or.inr ?_
        have e1 : (j + 1) % k = i % k := cycle_mod_inj_p38 hper hk0 hinj hAv1
        have e2 : j % k = (i + (k - 1)) % k := nat_pred_mod_p38 hk0 e1
        exact hAv.symm.trans (cycle_mod_congr_p38 hper hk0 e2)
      · -- vv (j + 1) = ww = vv j: singleton clash again
        exfalso
        exact absurd (hAv1.trans hAv.symm) (hsucc j)
  · rintro (rfl | hw)
    · exact ⟨i, rfl⟩
    · refine ⟨i + (k - 1), ?_⟩
      have hlast : vv ((i + (k - 1)) + 1) = vv i := by
        rw [show (i + (k - 1)) + 1 = i + k by omega, hper i]
      rw [hlast, hw, Set.pair_comm]

/-- Helper (proved here 2026-09-28): the cycle edge set has exactly two
elements. -/
private theorem cycle_ee_ncard_p38 (vv : ℕ → V3) (k i : ℕ) (hper : Periodic vv k)
    (hk : 3 ≤ k) (hinj : ∀ i j : ℕ, i < k ∧ j < k ∧ vv i = vv j → i = j) :
    (ee (vv i) (Set.range fun i => {vv i, vv (i + 1)})).ncard = 2 := by
  rw [EE_vv vv k i hper hk hinj]
  exact Set.ncard_pair (cycle_edge_ne_p38 hper hk hinj i)

/-- Helper (proved here 2026-09-28): `set_of_edge` over `Set.univ` is `ee`. -/
private theorem setOfEdge_univ_p38 (v : V3) (E : Set (Set V3)) :
    Kepler.Text.Fan.setOfEdge v Set.univ E = ee v E := by
  ext w
  simp [Kepler.Text.Fan.setOfEdge, ee]

/-- Helper (proved here 2026-09-28): the fan successor `sigmaFan` at a cycle
dart is the predecessor vertex `vv (i + (k - 1))` (the azim-minimal neighbour
is unique on the two-point edge set). -/
private theorem cycle_sigma_fan_p38 (vv : ℕ → V3) (k i : ℕ) (hper : Periodic vv k)
    (hk : 3 ≤ k) (hinj : ∀ i j : ℕ, i < k ∧ j < k ∧ vv i = vv j → i = j) :
    Kepler.Text.Fan.sigmaFan 0 Set.univ (Set.range fun i => {vv i, vv (i + 1)}) (vv i)
      (vv (i + 1)) = vv (i + (k - 1)) := by
  set E : Set (Set V3) := Set.range fun i => {vv i, vv (i + 1)} with hEd
  have hE := EE_vv vv k i hper hk hinj
  have hne := cycle_edge_ne_p38 hper hk hinj i
  have hsoe : Kepler.Text.Fan.setOfEdge (vv i) Set.univ E = ee (vv i) E :=
    setOfEdge_univ_p38 (vv i) E
  have hcond : Kepler.Text.Fan.setOfEdge (vv i) Set.univ E ≠ {vv (i + 1)} := by
    intro hc
    rw [hsoe, hE] at hc
    have hmem : vv (i + (k - 1)) ∈ ({vv (i + 1)} : Set V3) := by rw [← hc]; simp
    rw [Set.mem_singleton_iff] at hmem
    exact hne hmem.symm
  have key : ∀ w, w ∈ Kepler.Text.Fan.setOfEdge (vv i) Set.univ E ∧ w ≠ vv (i + 1) ∧
      (∀ w1 ∈ Kepler.Text.Fan.setOfEdge (vv i) Set.univ E, w1 ≠ vv (i + 1) →
        azim 0 (vv i) (vv (i + 1)) w ≤ azim 0 (vv i) (vv (i + 1)) w1) →
      w = vv (i + (k - 1)) := by
    rw [hsoe, hE]
    rintro w ⟨hmem, hne2, -⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h | h
    · exact absurd h hne2
    · exact h
  have hex : ∃ y, y ∈ Kepler.Text.Fan.setOfEdge (vv i) Set.univ E ∧ y ≠ vv (i + 1) ∧
      (∀ w1 ∈ Kepler.Text.Fan.setOfEdge (vv i) Set.univ E, w1 ≠ vv (i + 1) →
        azim 0 (vv i) (vv (i + 1)) y ≤ azim 0 (vv i) (vv (i + 1)) w1) := by
    refine ⟨vv (i + (k - 1)), ?_, hne.symm, ?_⟩
    · rw [hsoe, hE]; simp
    · rintro w1 hmem hne1
      rw [hsoe, hE] at hmem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with h | h
      · exact absurd h hne1
      · rw [h]
  simp only [Kepler.Text.Fan.sigmaFan]
  split
  · next hc => exact absurd hc hcond
  · next =>
    have heps := Classical.epsilon_spec_aux inferInstance _ hex
    exact key _ heps

/-- Helper (proved here 2026-09-28): `azim_in_fan` at a cycle dart is the
azimuth onto the cycle predecessor. -/
private theorem cycle_azim_in_fan_p38 (vv : ℕ → V3) (k i : ℕ) (hper : Periodic vv k)
    (hk : 3 ≤ k) (hinj : ∀ i j : ℕ, i < k ∧ j < k ∧ vv i = vv j → i = j) :
    azimInFan (vv i, vv (i + 1)) (Set.range fun i => {vv i, vv (i + 1)})
      = azim 0 (vv i) (vv (i + 1)) (vv (i + (k - 1))) := by
  have hnc := cycle_ee_ncard_p38 vv k i hper hk hinj
  have hs := cycle_sigma_fan_p38 vv k i hper hk hinj
  rw [azimInFan, if_pos (show 1 < (ee (vv i) (Set.range fun i => {vv i, vv (i + 1)})).ncard
    from by rw [hnc]; norm_num), hs]

/-- Helper (proved here 2026-09-28): the cycle dart at index `i` is the dart
of the reduced index. -/
private theorem cycle_dart_mod_p38 {vv : ℕ → V3} {k : ℕ} (hper : Periodic vv k)
    (hk0 : 0 < k) (i : ℕ) :
    (vv i, vv (i + 1)) = (vv (i % k), vv (i % k + 1)) := by
  have h1 : vv i = vv (i % k) := cycle_vv_mod_p38 hper hk0 i
  have h2 : vv (i + 1) = vv (i % k + 1) := by
    have e1 : vv (i + 1) = vv ((i + 1) % k) := cycle_vv_mod_p38 hper hk0 (i + 1)
    have e2 : (i + 1) % k = (i % k + 1) % k := (Nat.mod_add_mod i k 1).symm
    rw [e1, e2, ← cycle_vv_mod_p38 hper hk0]
  rw [h1, h2]

/-- Helper (proved here 2026-09-28): the dart range is the image of one
period. -/
private theorem cycle_dart_image_p38 {vv : ℕ → V3} {k : ℕ} (hper : Periodic vv k)
    (hk0 : 0 < k) :
    Set.range (fun i => (vv i, vv (i + 1))) =
      (fun i => (vv i, vv (i + 1))) '' {i | i < k} := by
  ext p
  simp only [Set.mem_range, Set.mem_image, Set.mem_setOf_eq]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i % k, Nat.mod_lt i hk0, (cycle_dart_mod_p38 hper hk0 i).symm⟩
  · rintro ⟨i, -, rfl⟩
    exact Set.mem_range_self i

/-- Helper (proved here 2026-09-28): the dart map is injective on one
period. -/
private theorem cycle_dart_inj_p38 {vv : ℕ → V3} {k : ℕ} (hk : 3 ≤ k)
    (hinj : ∀ i j : ℕ, i < k ∧ j < k ∧ vv i = vv j → i = j) :
    Set.InjOn (fun i => (vv i, vv (i + 1))) (↑(Finset.range k) : Set ℕ) := by
  intro a ha b hb hab
  rw [Finset.mem_coe, Finset.mem_range] at ha hb
  rw [Prod.mk.injEq] at hab
  exact hinj a b ⟨ha, hb, hab.1⟩

/-- Helper (proved here 2026-09-28): the dart range has `k` elements. -/
private theorem cycle_dart_ncard_p38 {vv : ℕ → V3} {k : ℕ} (hper : Periodic vv k)
    (hk : 3 ≤ k) (hinj : ∀ i j : ℕ, i < k ∧ j < k ∧ vv i = vv j → i = j) :
    (Set.range fun i => (vv i, vv (i + 1))).ncard = k := by
  have hk0 : 0 < k := by omega
  rw [cycle_dart_image_p38 hper hk0,
    show (({i | i < k} : Set ℕ) : Set ℕ) = (↑(Finset.range k) : Set ℕ) from by
      rw [Finset.coe_range]; rfl,
    Set.InjOn.ncard_image (cycle_dart_inj_p38 hk hinj), Set.ncard_coe_finset,
    Finset.card_range]

/-- Helper (proved here 2026-09-28): `setSum` over the cycle dart range
reindexes to a sum over `Finset.range k`. -/
private theorem cycle_dart_sum_p38 {g : V3 × V3 → ℝ} {vv : ℕ → V3} {k : ℕ}
    (hper : Periodic vv k) (hk : 3 ≤ k)
    (hinj : ∀ i j : ℕ, i < k ∧ j < k ∧ vv i = vv j → i = j) :
    setSum (Set.range fun i => (vv i, vv (i + 1))) g
      = ∑ i ∈ Finset.range k, g (vv i, vv (i + 1)) := by
  have hk0 : 0 < k := by omega
  have hfin : (Set.range fun i => (vv i, vv (i + 1))).Finite := by
    rw [cycle_dart_image_p38 hper hk0]
    exact Set.Finite.image _ (Set.toFinite _)
  rw [setSumDifpos_p38 g hfin]
  have hto : hfin.toFinset =
      Finset.image (fun i => (vv i, vv (i + 1))) (Finset.range k) := by
    ext p
    rw [Set.Finite.mem_toFinset hfin, Set.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨i, -, rfl⟩
      exact ⟨i % k, Finset.mem_range.mpr (Nat.mod_lt i hk0),
        (cycle_dart_mod_p38 hper hk0 i).symm⟩
    · rintro ⟨i, -, rfl⟩
      exact ⟨i, rfl⟩
  rw [hto, Finset.sum_image (cycle_dart_inj_p38 hk hinj)]

/-- HOL `tau_fun_azim` (terminal.hl:1316). DISCHARGED 2026-09-28: the dart
range has `k` elements and the `setSum` reindexes over one period
(`cycle_dart_sum_p38`, `cycle_dart_ncard_p38`); each `azim_in_fan` value is
the azimuth onto `vv (i + (k - 1))` via `EE_vv` + `cycle_sigma_fan_p38`
(`cycle_azim_in_fan_p38`). -/
theorem tau_fun_azim (vv : ℕ → V3) (k : ℕ) (hper : Periodic vv k) (hk : 3 ≤ k)
    (hinj : ∀ i j : ℕ, i < k ∧ j < k ∧ vv i = vv j → i = j) :
    tauFun (Set.range vv) (Set.range fun i => {vv i, vv (i + 1)})
        (Set.range fun i => (vv i, vv (i + 1))) =
      setSum {i | i < k}
          (fun i => rhoFun ‖vv i‖ * azim 0 (vv i) (vv (i + 1)) (vv (i + (k - 1)))) -
        (Real.pi + sol0) * (k - 2) := by
  have hnc := cycle_dart_ncard_p38 hper hk hinj
  have hrhs : setSum {i | i < k}
      (fun i => rhoFun ‖vv i‖ * azim 0 (vv i) (vv (i + 1)) (vv (i + (k - 1))))
      = ∑ i ∈ Finset.range k,
        (rhoFun ‖vv i‖ * azim 0 (vv i) (vv (i + 1)) (vv (i + (k - 1)))) := by
    have hfin : ({i | i < k} : Set ℕ).Finite := Set.toFinite _
    rw [setSumDifpos_p38 _ hfin]
    have hto : hfin.toFinset = Finset.range k := by
      ext j
      rw [Set.Finite.mem_toFinset hfin, Set.mem_setOf_eq, Finset.mem_range]
    rw [hto]
  show setSum (Set.range fun i => (vv i, vv (i + 1)))
      (fun e => rhoFun ‖e.1‖ * azimInFan e (Set.range fun i => {vv i, vv (i + 1)})) -
    (Real.pi + sol0) *
      (((Set.range fun i => (vv i, vv (i + 1))).ncard - 2 : ℕ) : ℝ) = _
  have hkcast : ((k : ℝ) - 2) = ((k - 2 : ℕ) : ℝ) :=
    (Nat.cast_sub (show 2 ≤ k by omega)).symm
  have hsum : (∑ i ∈ Finset.range k,
      (fun e => rhoFun ‖e.1‖ * azimInFan e (Set.range fun i => {vv i, vv (i + 1)}))
        (vv i, vv (i + 1)))
      = ∑ i ∈ Finset.range k,
        (rhoFun ‖vv i‖ * azim 0 (vv i) (vv (i + 1)) (vv (i + (k - 1)))) := by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only []
    rw [cycle_azim_in_fan_p38 vv k j hper hk hinj]
  rw [cycle_dart_sum_p38 hper hk hinj, hnc, hrhs, hkcast, hsum]

/-- HOL `vv_rho_node1` (terminal.hl:1382). DISCHARGED 2026-09-28: the dart
`(vv i, vv (i + 1))` is the unique `FF`-dart out of `vv i` (residue transfer
via `periodic_vv_inj`), so the defining `Classical.epsilon` picks it. -/
theorem vv_rho_node1 (vv : ℕ → V3) (k : ℕ) (hper : Periodic vv k) (hk : 3 ≤ k)
    (hinj : ∀ i j : ℕ, i < k ∧ j < k ∧ vv i = vv j → i = j)
    (i : ℕ) :
    rhoNode1 (Set.range fun i => (vv i, vv (i + 1))) (vv i) = vv (i + 1) := by
  have hk0 : 0 < k := by omega
  have hspec : ∀ w, (vv i, w) ∈ Set.range (fun i => (vv i, vv (i + 1))) →
      w = vv (i + 1) := by
    rintro w ⟨j, hj⟩
    rw [Prod.mk.injEq] at hj
    obtain ⟨hj1, hj2⟩ := hj
    have e1 : j % k = i % k := cycle_mod_inj_p38 hper hk0 hinj hj1
    have e2 : (j + 1) % k = (i + 1) % k := by
      rw [← Nat.mod_add_mod j k 1, e1, Nat.mod_add_mod i k 1]
    exact hj2.symm.trans (cycle_mod_congr_p38 hper hk0 e2)
  show Classical.epsilon
      (fun w => (vv i, w) ∈ Set.range (fun i => (vv i, vv (i + 1)))) = vv (i + 1)
  have heps := Classical.epsilon_spec_aux inferInstance
    (fun w => (vv i, w) ∈ Set.range (fun i => (vv i, vv (i + 1))))
    ⟨vv (i + 1), Set.mem_range_self i⟩
  exact hspec _ heps

/-- HOL `ITER_vv_rho_node1` (terminal.hl:1418). DISCHARGED 2026-09-28 by
induction on `j` over `vv_rho_node1` (`vv (i + j + 1) = vv (i + (j + 1))` is
`omega` on the index). -/
theorem ITER_vv_rho_node1 (vv : ℕ → V3) (k j : ℕ) (hper : Periodic vv k)
    (hk : 3 ≤ k) (hinj : ∀ i j : ℕ, i < k ∧ j < k ∧ vv i = vv j → i = j)
    (i : ℕ) :
    (rhoNode1 (Set.range fun i => (vv i, vv (i + 1))))^[j] (vv i) = vv (i + j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, vv_rho_node1 vv k hper hk hinj (i + j)]
    congr 1

/-- HOL `PRIOR_TO_LESS_THAN_PI_LEMMA_ALT` (terminal.hl:1440). -/
theorem PRIOR_TO_LESS_THAN_PI_LEMMA_ALT (V : Set V3) (E : Set (Set V3))
    (FF : Set (V3 × V3)) (v : V3) (hcf : ConvexLocalFan V E FF) (hv : v ∈ V)
    (w : V3) (hw : w ∈ V) :
    azim 0 v (rhoNode1 FF v) w ≤
      azim 0 v (rhoNode1 FF v)
        (azimCycle_p18 (ee v E) 0 v (rhoNode1 FF v)) := by
  sorry -- DISCHARGES: prior-to-less-than-pi fan lemma
  -- BLOCKED: needs LOCAL_FAN_RHO_NODE_PROS2 ((v, rhoNode1 FF v) in FF;
    -- hypermap-orbit content, unported).
    -- LocalFan; hypermap-orbit content, unported)

/-- HOL `vv_azim_le` (terminal.hl:1452). DISCHARGED 2026-09-28: the convex
local fan wedge condition at the dart `(vv i, vv (i + 1))` (whose edge set
has two elements, so `wedge_in_fan_ge` is the `wedgeGe` sector) reads off as
the claim once `sigmaFan` is computed (`cycle_sigma_fan_p38`). -/
theorem vv_azim_le (vv : ℕ → V3) (k i j : ℕ)
    (hper : Periodic vv k) (hk : 3 ≤ k)
    (hsub : Set.range vv ⊆ ballAnnulus)
    (hd1 : dist (vv i) (vv (i + 1)) < 4)
    (hd2 : dist (vv i) (vv (i + (k - 1))) < 4)
    (hd3 : dist (vv i) (vv j) < 4)
    (hmod : ¬(i % k = j % k))
    (hsep : ∀ i j : ℕ, ¬(vv i = vv j) → 2 ≤ dist (vv i) (vv j))
    (hcf : ConvexLocalFan (Set.range vv)
      (Set.range fun i => {vv i, vv (i + 1)}) (Set.range fun i => (vv i, vv (i + 1))))
    (hinj : ∀ i j : ℕ, i < k ∧ j < k ∧ vv i = vv j → i = j) :
    azim 0 (vv i) (vv (i + 1)) (vv j) ≤
      azim 0 (vv i) (vv (i + 1)) (vv (i + k - 1)) := by
  have hnc := cycle_ee_ncard_p38 vv k i hper hk hinj
  have hin : vv j ∈ wedgeInFanGe (vv i, vv (i + 1))
      (Set.range fun i => {vv i, vv (i + 1)}) :=
    (hcf.2 _ (Set.mem_range_self i)).2 (Set.mem_range_self j)
  rw [wedgeInFanGe, if_pos (show 1 < (ee (vv i, vv (i + 1)).1
      (Set.range fun i => {vv i, vv (i + 1)})).ncard from by
        rw [cycle_ee_ncard_p38 vv k i hper hk hinj]; norm_num)] at hin
  simp only [wedgeGe, Set.mem_setOf_eq] at hin
  rw [cycle_sigma_fan_p38 vv k i hper hk hinj] at hin
  rw [show i + k - 1 = i + (k - 1) by omega]
  exact hin.2

/-- Helper (proved here 2026-09-28): `(i + c) % k ≠ i % k` whenever `2 ≤ k`
and `c` is not a multiple of `k`. -/
private theorem p38_mod_add_ne {k c i : ℕ} (hk : 2 ≤ k) (hc : ¬(c % k = 0)) :
    (i + c) % k ≠ i % k := by
  have h1 : (i + c) % k = (i % k + c % k) % k := Nat.add_mod i c k
  have hilt : i % k < k := Nat.mod_lt i (by omega)
  have hclt : c % k < k := Nat.mod_lt c (by omega)
  rw [h1]
  rcases Nat.lt_or_ge (i % k + c % k) k with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt]
    intro hcon
    exact hc (by omega)
  · have h2 : (i % k + c % k) % k = i % k + c % k - k := by
      have h3 : i % k + c % k - k < k := by omega
      have hx : i % k + c % k = (i % k + c % k - k) + k := by omega
      conv_lhs => rw [hx]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt h3]
    rw [h2]
    intro hcon
    exact hc (by omega)

set_option maxHeartbeats 10000000 in
/-- HOL `vv_split_azim` (terminal.hl:1492). DISCHARGED 2026-09-28: this is
`sum4_azim_fan` (TopologyFan, now on the import lane) applied over the
in-file `vv_azim_le` ordering, with the three non-collinearity side
conditions read off `NONPARALLEL_BALL_ANNULUS40_ALT` from the annulus box. -/
theorem vv_split_azim (vv : ℕ → V3) (k i j : ℕ)
    (hper : Periodic vv k) (hk : 3 ≤ k)
    (hsub : Set.range vv ⊆ ballAnnulus)
    (hd1 : dist (vv i) (vv (i + 1)) < 4)
    (hd2 : dist (vv i) (vv (i + (k - 1))) < 4)
    (hd3 : dist (vv i) (vv j) < 4)
    (hmod : ¬(i % k = j % k))
    (hsep : ∀ i j : ℕ, ¬(vv i = vv j) → 2 ≤ dist (vv i) (vv j))
    (hcf : ConvexLocalFan (Set.range vv)
      (Set.range fun i => {vv i, vv (i + 1)}) (Set.range fun i => (vv i, vv (i + 1))))
    (hinj : ∀ i j : ℕ, i < k ∧ j < k ∧ vv i = vv j → i = j) :
    azim 0 (vv i) (vv (i + 1)) (vv (i + k - 1)) =
      azim 0 (vv i) (vv (i + 1)) (vv j) +
        azim 0 (vv i) (vv j) (vv (i + k - 1)) := by
  have hk0 : ¬(k = 0) := by omega
  have hk2 : 2 ≤ k := by omega
  have h1mod : 1 % k = 1 := Nat.mod_eq_of_lt (by omega)
  have hkm1 : (k - 1) % k = k - 1 := Nat.mod_eq_of_lt (by omega)
  have hdown : ∀ a : ℕ, vv a = vv (a % k) := by
    intro a
    induction a using Nat.strong_induction_on with
    | _ a ih =>
      rcases Nat.lt_or_ge a k with hak | hak
      · rw [Nat.mod_eq_of_lt hak]
      · rw [show a = (a - k) + k by omega, hper (a - k), ih (a - k) (by omega),
          Nat.add_mod_right]
  have hcoll : ∀ m n : ℕ, 2 ≤ dist (vv m) (vv n) → dist (vv m) (vv n) < 4 →
      ¬ Collinear3 0 (vv m) (vv n) :=
    fun m n hge hlt => NONPARALLEL_BALL_ANNULUS40_ALT (vv m) (vv n) hge hlt
      (hsub (Set.mem_range_self m)) (hsub (Set.mem_range_self n))
  have hne0 : vv i ≠ 0 := by
    obtain ⟨hb, _⟩ := ballAnnulus_norm_bounds (hsub (Set.mem_range_self i))
    intro he
    rw [he] at hb
    rw [norm_zero] at hb
    linarith
  have hpv : ∀ m n : ℕ, vv m = vv n ↔ m % k = n % k := by
    intro m n
    constructor
    · intro he
      refine hinj (m % k) (n % k) ⟨Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega), ?_⟩
      rw [← hdown m, ← hdown n, he]
    · intro h
      rw [hdown m, hdown n, h]
  have hsucc : ¬(vv i = vv (i + 1)) := fun he =>
    p38_mod_add_ne (k := k) (c := 1) (i := i) hk2
      (by rw [h1mod]; omega) (hpv _ _ |>.mp he).symm
  have hik : (i + (k - 1) : ℕ) = i + k - 1 := by omega
  have hge1 : 2 ≤ dist (vv i) (vv (i + 1)) := hsep i (i + 1) hsucc
  have hgej : 2 ≤ dist (vv i) (vv j) := hsep i j
    (fun he => hmod (hpv i j |>.mp he))
  have hgeik : 2 ≤ dist (vv i) (vv (i + k - 1)) := by
    have h := hsep i (i + (k - 1)) (fun he =>
      p38_mod_add_ne (k := k) (c := k - 1) (i := i) hk2
        (by rw [hkm1]; omega) (hpv _ _ |>.mp he).symm)
    rwa [hik] at h
  have hd2k : dist (vv i) (vv (i + k - 1)) < 4 := by
    rw [← hik]
    exact hd2
  exact sum4_azim_fan (x := 0) (v := vv i) (u := vv (i + 1)) (w1 := vv j)
    (w2 := vv (i + k - 1)) hne0 (hcoll i (i + 1) hge1 hd1) (hcoll i j hgej hd3)
    (hcoll i (i + k - 1) hgeik hd2k)
    (vv_azim_le vv k i j hper hk hsub hd1 hd2 hd3 hmod hsep hcf hinj)

/-- HOL `EGHNAVX1_ALT` (terminal.hl:1536). -/
theorem EGHNAVX1_ALT (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3))
    (bta : ℕ → ℝ) (v0 : V3) (ww : ℕ → V3) (k : ℕ)
    (hcf : ConvexLocalFan V E FF) (hv0 : v0 ∈ V) (hcard : Nat.card V = k)
    (hnc : ∀ v, v ∈ V ∧ v ≠ v0 → ¬ Collinear ℝ ({0, v0, v} : Set V3))
    (hiter : ∀ i : ℕ, (rhoNode1 FF)^[i] v0 = ww i)
    (hbta : ∀ i : ℕ, azim 0 v0 (ww 1) (ww i) = bta i)
    (i j : ℕ) (hij : i < j ∧ j < k) :
    bta i ≤ bta j := by
  sorry -- DISCHARGES: monotone azim sequence around a fan vertex
  -- BLOCKED: needs Local_lemmas.EGHNAVX (deep monotonicity, unported).

/-- HOL `vv_split_azim_generic` (terminal.hl:1552). -/
theorem vv_split_azim_generic (vv : ℕ → V3) (k i j j' : ℕ)
    (hper : Periodic vv k) (hk : 3 ≤ k) (hj : 0 < j) (hjj : j < j') (hj'k : j' < k)
    (hgen : Generic (Set.range vv) (Set.range fun i => {vv i, vv (i + 1)}))
    (hcf : ConvexLocalFan (Set.range vv)
      (Set.range fun i => {vv i, vv (i + 1)}) (Set.range fun i => (vv i, vv (i + 1))))
    (hinj : ∀ a b : ℕ, a < k ∧ b < k ∧ vv a = vv b → a = b) :
    azim 0 (vv i) (vv (i + 1)) (vv (i + j')) =
      azim 0 (vv i) (vv (i + 1)) (vv (i + j)) +
        azim 0 (vv i) (vv (i + j)) (vv (i + j')) := by
  sorry -- DISCHARGES: generic azim splitting
  -- BLOCKED: needs EGHNAVX1_ALT + sum4_azim_fan (TopologyFan lane).
    -- sum4_azim_fan (TopologyFan lane)

/-! ### The 5-point Cayley–Menger identity (HOL `CAYLEYR_5POINTS`,
collect_geom2.hl:210-265, the Nov 14 2014 redo) and the `enclosed` quadratic
machinery (`LTCTBAN`/`GJWYYPS`/`DISCRIMINANT_OF_CAY` inlined without
`cayleytr`: the linear coefficient is recovered from the values at `0`, `1`).
DISCHARGED 2026-11-14 (enclosed4-final-w1). -/

/-- HOL `LTCTBAN` (collect_geom.hl:1981-1985) with the `cayleytr` coefficient
inlined: `cayleyR` is quadratic in its last argument with leading coefficient
`ups_x x12 x13 x23` (polynomial identity). -/
private theorem p38_cayleyR_quadratic (x12 x13 x14 x15 x23 x24 x25 x34 x35 t : ℝ) :
    cayleyR x12 x13 x14 x15 x23 x24 x25 x34 x35 t =
      upsX x12 x13 x23 * t ^ 2
        + (cayleyR x12 x13 x14 x15 x23 x24 x25 x34 x35 1
          - cayleyR x12 x13 x14 x15 x23 x24 x25 x34 x35 0 - upsX x12 x13 x23) * t
        + cayleyR x12 x13 x14 x15 x23 x24 x25 x34 x35 0 := by
  set_option maxRecDepth 65536 in
  unfold cayleyR upsX
  ring

/-- HOL `GJWYYPS`/`DISCRIMINANT_OF_CAY` (collect_geom.hl:2284-2344) with the
`cayleytr` coefficient inlined (HOL: `cayleytr(...,0)^2 - 4 * ups_x x12 x13 x23
* cayleyR(...,0) = 16 * delta .. * delta ..`; the two factors are
`delta_x12 x13 x14 x23 x24 x34` and `delta_x12 x13 x15 x23 x25 x35`, rendered
here in `delta_y`-form at the square roots). Polynomial identity. -/
private theorem p38_cayleyR_disc5 (y12 y13 y14 y15 y23 y24 y25 y34 y35 : ℝ) :
    (cayleyR (y12 * y12) (y13 * y13) (y14 * y14) (y15 * y15) (y23 * y23)
          (y24 * y24) (y25 * y25) (y34 * y34) (y35 * y35) 1
        - cayleyR (y12 * y12) (y13 * y13) (y14 * y14) (y15 * y15) (y23 * y23)
          (y24 * y24) (y25 * y25) (y34 * y34) (y35 * y35) 0
        - upsX (y12 * y12) (y13 * y13) (y23 * y23)) ^ 2
    - 4 * upsX (y12 * y12) (y13 * y13) (y23 * y23)
        * cayleyR (y12 * y12) (y13 * y13) (y14 * y14) (y15 * y15) (y23 * y23)
          (y24 * y24) (y25 * y25) (y34 * y34) (y35 * y35) 0
      = 16 * deltaY y12 y13 y14 y34 y24 y23 * deltaY y12 y13 y15 y35 y25 y23 := by
  set_option maxRecDepth 65536 in
  unfold cayleyR upsX deltaY deltaX
  ring

/-- HOL `quadratic_root_plus_disc0_eq` (Tame_lemmas): the root at vanishing
discriminant. -/
private theorem p38_quadRootPlus_disc0 {a b c x : ℝ} (ha : a ≠ 0)
    (hD : b ^ 2 - 4 * a * c = 0) (hx : a * x ^ 2 + b * x + c = 0) :
    quadraticRootPlus a b c = x := by
  have h1 : (2 * a * x + b) ^ 2 = 0 := by
    linear_combination (norm := ring_nf) 4 * a * hx + hD
  have h2 : 2 * a * x + b = 0 := sq_eq_zero_iff.1 h1
  have hxv : x = -b / (2 * a) :=
    ((div_eq_iff (mul_ne_zero two_ne_zero ha)).2 (by linarith)).symm
  rw [show quadraticRootPlus a b c = (-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a) from rfl,
    hD, Real.sqrt_zero, add_zero, hxv]

/-- HOL `quadratic_root_plus_gt_eq` (Tame_lemmas): `quadraticRootPlus` is the
larger root, given a strictly smaller second root of the quadratic. -/
private theorem p38_quadRootPlus_gt {a b c x y : ℝ} (ha : 0 < a)
    (hD : 0 ≤ b ^ 2 - 4 * a * c) (hx : a * x ^ 2 + b * x + c = 0)
    (hy : a * y ^ 2 + b * y + c = 0) (hlt : y < x) :
    quadraticRootPlus a b c = x := by
  have hkey : ∀ z : ℝ, a * z ^ 2 + b * z + c = 0 →
      z = (-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a) ∨
        z = (-b - Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a) := by
    intro z hz
    have h1 : (2 * a * z + b) ^ 2 = b ^ 2 - 4 * a * c := by
      linear_combination (norm := ring_nf) 4 * a * hz
    have h2 : Real.sqrt (b ^ 2 - 4 * a * c) = |2 * a * z + b| := by
      rw [← h1, Real.sqrt_sq_eq_abs]
    rw [h2]
    rcases abs_cases (2 * a * z + b) with ⟨habs, -⟩ | ⟨habs, -⟩
    · left
      rw [habs]
      field_simp
      ring
    · right
      rw [habs]
      field_simp
      ring
  rcases hkey x hx with hrx | hrx <;> rcases hkey y hy with hry | hry
  · rw [show quadraticRootPlus a b c = (-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a) from rfl,
      hrx]
  · rw [show quadraticRootPlus a b c = (-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a) from rfl,
      hrx]
  · rw [hrx, hry] at hlt
    have hs : 0 ≤ Real.sqrt (b ^ 2 - 4 * a * c) := Real.sqrt_nonneg _
    have hle : (-b - Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)
        ≤ (-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith
  · rw [hrx, hry] at hlt
    exact absurd hlt (lt_irrefl _)

/-- `ups_x` at the three Gram values is `4 * |u ⨯₃ v|^2` (HOL
`NORM_CROSS_PRODUCT_UPS_X`, collect_geom2.hl:925). Componentwise identity. -/
private theorem p38_upsX_dot (u v : Fin 3 → ℝ) :
    upsX (u ⬝ᵥ u) (v ⬝ᵥ v) ((v - u) ⬝ᵥ (v - u))
      = 4 * ((crossProduct u) v ⬝ᵥ (crossProduct u) v) := by
  rw [cross_apply]
  simp only [upsX, dotProduct_sub, sub_dotProduct, dotProduct, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Pi.sub_apply]
  ring

/-- `chi_msb [0, a, b] v` rendered as a dot product with the cross product of
the stem (HOL `chi_msb` at the stem `[0; a; b]`, leaf_cell.hl:781-782). -/
private theorem p38_chi_dot (a b v : V3) :
    chiMsb [0, a, b] v
      = v ⬝ᵥ (WithLp.toLp 2 (crossProduct ((a : V3) : Fin 3 → ℝ) ((b : V3) : Fin 3 → ℝ)) : V3) := by
  simp only [chiMsb, List.getElem!_cons_succ, List.getElem!_cons_zero, sub_zero]
  exact dotProduct_comm _ _

/-- HOL `reflection` (tame_lemmas): reflection in the plane through `0`
normal to `n`. -/
private noncomputable def p38_reflection (n x : V3) : V3 :=
  x - (2 * (x ⬝ᵥ n) / (n ⬝ᵥ n)) • n

/-- HOL `reflection_dot` (tame_lemmas): `(reflection n x) dot n = --(x dot n)`. -/
private theorem p38_reflection_dot {n x : V3} (hn : n ≠ 0) :
    p38_reflection n x ⬝ᵥ n = -(x ⬝ᵥ n) := by
  have hs : n.ofLp ⬝ᵥ n.ofLp ≠ 0 := by
    have h : ‖n‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_pos_iff.mpr hn).ne'
    rwa [Kepler.Geom.norm_sq_eq_dot] at h
  unfold p38_reflection
  simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, sub_dotProduct, smul_dotProduct,
    smul_eq_mul, div_mul_cancel₀ _ hs]
  ring

/-- HOL `dist_reflection_special` (tame_lemmas): points of the mirror plane
keep their distance. -/
private theorem p38_dist_reflection_special {n x y : V3} (hy : y ⬝ᵥ n = 0) :
    dist (p38_reflection n x) y = dist x y := by
  by_cases hs : n ⬝ᵥ n = 0
  · have hn0 : n = 0 := by
      by_contra h
      have hnn : n ⬝ᵥ n ≠ 0 := by
        have h2 : ‖n‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_pos_iff.mpr h).ne'
        rwa [Kepler.Geom.norm_sq_eq_dot] at h2
      exact hnn hs
    rw [hn0]
    simp [p38_reflection]
  · have hs' : n.ofLp ⬝ᵥ n.ofLp ≠ 0 := hs
    calc dist (p38_reflection n x) y
        = Real.sqrt (dist (p38_reflection n x) y ^ 2) := (Real.sqrt_sq dist_nonneg).symm
      _ = Real.sqrt (dist x y ^ 2) := by
        congr 1
        rw [dist_eq_norm, dist_eq_norm, Kepler.Geom.norm_sq_eq_dot,
          Kepler.Geom.norm_sq_eq_dot]
        unfold p38_reflection
        simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, sub_dotProduct, dotProduct_sub,
          smul_dotProduct, dotProduct_smul, smul_eq_mul]
        rw [hy, dotProduct_comm n.ofLp y.ofLp, hy, dotProduct_comm n.ofLp x.ofLp]
        field_simp
        ring
      _ = dist x y := Real.sqrt_sq dist_nonneg

/-- HOL `dist_reflection_lemma` (tame_lemmas): the squared distance after
reflection. -/
private theorem p38_dist_reflection_lemma {n x y : V3} (hn : n ≠ 0) :
    dist (p38_reflection n x) y ^ 2
      = dist x y ^ 2 + 4 * (y ⬝ᵥ n) * (x ⬝ᵥ n) / (n ⬝ᵥ n) := by
  have hs : n.ofLp ⬝ᵥ n.ofLp ≠ 0 := by
    have h : ‖n‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_pos_iff.mpr hn).ne'
    rwa [Kepler.Geom.norm_sq_eq_dot] at h
  rw [dist_eq_norm, dist_eq_norm, Kepler.Geom.norm_sq_eq_dot,
    Kepler.Geom.norm_sq_eq_dot]
  unfold p38_reflection
  simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, sub_dotProduct, dotProduct_sub,
    smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm n.ofLp y.ofLp, dotProduct_comm n.ofLp x.ofLp]
  field_simp
  ring

/-- HOL `coplanar_delta_y_zero` forward direction (IUNBUIG.hl:144): coplanar
points have vanishing `delta_y`. Private re-proof (LocalAuto21's
`coplanar_delta_y_zero_p18` is unimportable here: cycle). -/
private theorem p38_coplanar_deltaY_zero (u₀ u₁ u₂ u₃ : V3)
    (hc : Coplanar ({u₀, u₁, u₂, u₃} : Set V3)) :
    deltaY (dist u₀ u₁) (dist u₀ u₂) (dist u₀ u₃) (dist u₂ u₃) (dist u₁ u₃)
        (dist u₁ u₂) = 0 := by
  have hdelta : deltaY (dist u₀ u₁) (dist u₀ u₂) (dist u₀ u₃) (dist u₂ u₃)
        (dist u₁ u₃) (dist u₁ u₂)
      = deltaP (dist u₀ u₁ ^ 2) (dist u₀ u₂ ^ 2) (dist u₀ u₃ ^ 2)
          (dist u₁ u₂ ^ 2) (dist u₁ u₃ ^ 2) (dist u₂ u₃ ^ 2) := by
    simp only [deltaY, pow_two, delta_delta_x]
  have hnn : 0 ≤ deltaP (dist u₀ u₁ ^ 2) (dist u₀ u₂ ^ 2) (dist u₀ u₃ ^ 2)
      (dist u₁ u₂ ^ 2) (dist u₁ u₃ ^ 2) (dist u₂ u₃ ^ 2) := by
    rw [← hdelta]
    exact DELTA_Y_POS_4POINTS u₀ u₁ u₂ u₃
  have hpos := POS_EQ_NOT_COPLANANR u₀ u₁ u₂ u₃
  have hnlt : ¬ 0 < deltaP (dist u₀ u₁ ^ 2) (dist u₀ u₂ ^ 2) (dist u₀ u₃ ^ 2)
      (dist u₁ u₂ ^ 2) (dist u₁ u₃ ^ 2) (dist u₂ u₃ ^ 2) := by
    intro hp
    exact (hpos.mp hp) (coplanar_eq_coplanar_alt.mp hc)
  rw [hdelta]
  linarith

/-- HOL `lemma_span4_cases` (collect_geom2.hl:118-136): among four points of
`V3` one is a linear combination of the other three (generic case from
`finrank V3 = 3`; degenerate cases by explicit coefficients). -/
private theorem p38_span4_cases (a b c d : V3) :
    (∃ u v w : ℝ, a = u • b + v • c + w • d) ∨
    (∃ u v w : ℝ, b = u • c + v • d + w • a) ∨
    (∃ u v w : ℝ, c = u • d + v • a + w • b) ∨
    (∃ u v w : ℝ, d = u • a + v • b + w • c) := by
  by_cases h : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d
  · have hli : ¬ LinearIndependent ℝ ![a, b, c, d] := by
      intro hli
      have hle := hli.fintype_card_le_finrank
      have hrk : Module.finrank ℝ V3 = 3 := by
        rw [finrank_euclideanSpace]; simp
      rw [show Fintype.card (Fin 4) = 4 from rfl, hrk] at hle
      exact absurd hle (by norm_num)
    obtain ⟨f, g, hfg, ⟨i₀, hi₀⟩⟩ := Fintype.not_linearIndependent_iffₛ.1 hli
    set c' := f - g with hc'def
    have hcne : c' i₀ ≠ 0 := sub_ne_zero.mpr hi₀
    have hsum : (∑ i, c' i • ![a, b, c, d] i) = 0 := by
      have e1 : (∑ i, c' i • ![a, b, c, d] i)
          = (∑ i, f i • ![a, b, c, d] i) - ∑ i, g i • ![a, b, c, d] i := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => sub_smul _ _ _
      rw [e1, hfg, sub_self]
    have hunfold : c' 0 • a + c' 1 • b + c' 2 • c + c' 3 • d = 0 := by
      rw [Fin.sum_univ_four] at hsum
      simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] using hsum
    fin_cases i₀
    · have hcne0 : c' 0 ≠ 0 := hcne
      refine Or.inl ⟨-((c' 0)⁻¹ * c' 1), -((c' 0)⁻¹ * c' 2), -((c' 0)⁻¹ * c' 3), ?_⟩
      have e1 : c' 0 • a + (c' 1 • b + (c' 2 • c + c' 3 • d)) = 0 := by
        rw [show c' 0 • a + (c' 1 • b + (c' 2 • c + c' 3 • d)) = c' 0 • a + c' 1 • b + c' 2 • c + c' 3 • d from by module]
        exact hunfold
      have h3 : a = (c' 0)⁻¹ • (c' 0 • a) := (inv_smul_smul₀ hcne0 a).symm
      rw [(add_eq_zero_iff_eq_neg).1 e1] at h3
      rw [h3]
      simp only [smul_neg, smul_add, smul_smul, neg_add, neg_smul]
      module
    · have hcne0 : c' 1 ≠ 0 := hcne
      refine Or.inr (Or.inl ⟨-((c' 1)⁻¹ * c' 2), -((c' 1)⁻¹ * c' 3),
        -((c' 1)⁻¹ * c' 0), ?_⟩)
      have e1 : c' 1 • b + (c' 2 • c + (c' 3 • d + c' 0 • a)) = 0 := by
        rw [show c' 1 • b + (c' 2 • c + (c' 3 • d + c' 0 • a)) = c' 0 • a + c' 1 • b + c' 2 • c + c' 3 • d from by module]
        exact hunfold
      have h3 : b = (c' 1)⁻¹ • (c' 1 • b) := (inv_smul_smul₀ hcne0 b).symm
      rw [(add_eq_zero_iff_eq_neg).1 e1] at h3
      rw [h3]
      simp only [smul_neg, smul_add, smul_smul, neg_add, neg_smul]
      module
    · have hcne0 : c' 2 ≠ 0 := hcne
      refine Or.inr (Or.inr (Or.inl ⟨-((c' 2)⁻¹ * c' 3), -((c' 2)⁻¹ * c' 0),
        -((c' 2)⁻¹ * c' 1), ?_⟩))
      have e1 : c' 2 • c + (c' 3 • d + (c' 0 • a + c' 1 • b)) = 0 := by
        rw [show c' 2 • c + (c' 3 • d + (c' 0 • a + c' 1 • b)) = c' 0 • a + c' 1 • b + c' 2 • c + c' 3 • d from by module]
        exact hunfold
      have h3 : c = (c' 2)⁻¹ • (c' 2 • c) := (inv_smul_smul₀ hcne0 c).symm
      rw [(add_eq_zero_iff_eq_neg).1 e1] at h3
      rw [h3]
      simp only [smul_neg, smul_add, smul_smul, neg_add, neg_smul]
      module
    · have hcne0 : c' 3 ≠ 0 := hcne
      refine Or.inr (Or.inr (Or.inr ⟨-((c' 3)⁻¹ * c' 0), -((c' 3)⁻¹ * c' 1),
        -((c' 3)⁻¹ * c' 2), ?_⟩))
      have e1 : c' 3 • d + (c' 0 • a + (c' 1 • b + c' 2 • c)) = 0 := by
        rw [show c' 3 • d + (c' 0 • a + (c' 1 • b + c' 2 • c)) = c' 0 • a + c' 1 • b + c' 2 • c + c' 3 • d from by module]
        exact hunfold
      have h3 : d = (c' 3)⁻¹ • (c' 3 • d) := (inv_smul_smul₀ hcne0 d).symm
      rw [(add_eq_zero_iff_eq_neg).1 e1] at h3
      rw [h3]
      simp only [smul_neg, smul_add, smul_smul, neg_add, neg_smul]
      module
  · by_cases hab : a = b
    · exact Or.inr (Or.inl ⟨0, 0, 1, by rw [hab]; simp⟩)
    by_cases hac : a = c
    · exact Or.inr (Or.inr (Or.inl ⟨0, 1, 0, by rw [hac]; simp⟩))
    by_cases had : a = d
    · exact Or.inr (Or.inr (Or.inr ⟨1, 0, 0, by rw [had]; simp⟩))
    by_cases hbc : b = c
    · exact Or.inr (Or.inr (Or.inl ⟨0, 0, 1, by rw [hbc]; simp⟩))
    by_cases hbd : b = d
    · exact Or.inr (Or.inr (Or.inr ⟨0, 1, 0, by rw [hbd]; simp⟩))
    by_cases hcd : c = d
    · exact Or.inr (Or.inr (Or.inr ⟨0, 0, 1, by rw [hcd]; simp⟩))
    · exact absurd ⟨hab, hac, had, hbc, hbd, hcd⟩ h

/-- HOL `CAYLEYR_5POINTS_SIMPLE` (collect_geom2.hl:176-206): the determinant
vanishes when the fifth point is a linear combination of the other three
measured from the origin (pure polynomial identity after rendering every
squared distance as a dot product). -/
private theorem p38_cayleyR_5points_simple (x2 x3 x4 : V3) (t2 t3 t4 : ℝ) :
    cayleyR (dist 0 x2 ^ 2) (dist 0 x3 ^ 2) (dist 0 x4 ^ 2)
      (dist 0 (t2 • x2 + t3 • x3 + t4 • x4) ^ 2) (dist x2 x3 ^ 2) (dist x2 x4 ^ 2)
      (dist x2 (t2 • x2 + t3 • x3 + t4 • x4) ^ 2) (dist x3 x4 ^ 2)
      (dist x3 (t2 • x2 + t3 • x3 + t4 • x4) ^ 2)
      (dist x4 (t2 • x2 + t3 • x3 + t4 • x4) ^ 2) = 0 := by
  have e0 : ∀ u : V3, dist 0 u ^ 2 = ((u : V3) : Fin 3 → ℝ) ⬝ᵥ ((u : V3) : Fin 3 → ℝ) := by
    intro u
    rw [dist_zero_left, Kepler.Geom.norm_sq_eq_dot]
  have euv : ∀ u v : V3, dist u v ^ 2 =
      ((((u : V3) : Fin 3 → ℝ) - ((v : V3) : Fin 3 → ℝ)) ⬝ᵥ
        (((u : V3) : Fin 3 → ℝ) - ((v : V3) : Fin 3 → ℝ))) := by
    intro u v
    rw [dist_eq_norm, Kepler.Geom.norm_sq_eq_dot, WithLp.ofLp_sub]
  rw [e0, e0, e0, e0, euv, euv, euv, euv, euv, euv,
    show (((t2 • x2 + t3 • x3 + t4 • x4 : V3) : Fin 3 → ℝ))
        = t2 • ((x2 : V3) : Fin 3 → ℝ) + t3 • ((x3 : V3) : Fin 3 → ℝ)
          + t4 • ((x4 : V3) : Fin 3 → ℝ) from by
      rw [WithLp.ofLp_add, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_smul,
        WithLp.ofLp_smul]]
  simp only [dotProduct_sub, sub_dotProduct, dotProduct_add, add_dotProduct,
    dotProduct_smul, smul_dotProduct]
  rw [dotProduct_comm ((x3 : V3) : Fin 3 → ℝ) ((x2 : V3) : Fin 3 → ℝ),
    dotProduct_comm ((x4 : V3) : Fin 3 → ℝ) ((x2 : V3) : Fin 3 → ℝ),
    dotProduct_comm ((x4 : V3) : Fin 3 → ℝ) ((x3 : V3) : Fin 3 → ℝ)]
  set_option maxRecDepth 65536 in
  unfold cayleyR
  ring

/-- The three cyclic slot permutations of `cayleyR` used by
`CAYLEYR_5POINTS` (HOL `TYPIFY_GOAL_THEN` steps, collect_geom2.hl:238-262);
polynomial identities. -/
private theorem p38_cayleyR_perm2 (x20 x30 x40 x50 x23 x24 x25 x34 x35 x45 : ℝ) :
    cayleyR x20 x30 x40 x50 x23 x24 x25 x34 x35 x45
      = cayleyR x30 x40 x50 x20 x34 x35 x23 x45 x24 x25 := by
  set_option maxRecDepth 65536 in
  unfold cayleyR
  ring

private theorem p38_cayleyR_perm3 (x20 x30 x40 x50 x23 x24 x25 x34 x35 x45 : ℝ) :
    cayleyR x20 x30 x40 x50 x23 x24 x25 x34 x35 x45
      = cayleyR x40 x50 x20 x30 x45 x24 x34 x25 x35 x23 := by
  set_option maxRecDepth 65536 in
  unfold cayleyR
  ring

private theorem p38_cayleyR_perm4 (x20 x30 x40 x50 x23 x24 x25 x34 x35 x45 : ℝ) :
    cayleyR x20 x30 x40 x50 x23 x24 x25 x34 x35 x45
      = cayleyR x50 x20 x30 x40 x25 x35 x45 x23 x24 x34 := by
  set_option maxRecDepth 65536 in
  unfold cayleyR
  ring

/-- HOL `CAYLEYR_5POINTS` (collect_geom2.hl:210-265, the Nov 14 2014 redo):
the 5-vertex Cayley–Menger determinant vanishes at the ten pairwise squared
distances of any five points of `V3`. Route: translate the base point to the
origin (HOL `CAYLEYR_5POINTS_WLOG_0`), the span-4 case split (HOL
`lemma_span4_cases`), the polynomial core (HOL `CAYLEYR_5POINTS_SIMPLE`), and
the three cyclic permutation identities to line the slots up. -/
theorem CAYLEYR_5POINTS (x1 x2 x3 x4 x5 : V3) :
    cayleyR (dist x1 x2 ^ 2) (dist x1 x3 ^ 2) (dist x1 x4 ^ 2) (dist x1 x5 ^ 2)
      (dist x2 x3 ^ 2) (dist x2 x4 ^ 2) (dist x2 x5 ^ 2) (dist x3 x4 ^ 2)
      (dist x3 x5 ^ 2) (dist x4 x5 ^ 2) = 0 := by
  have hdist : ∀ a b : V3, dist (a - x1) (b - x1) ^ 2 = dist a b ^ 2 := by
    intro a b
    rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_right]
  have h0 : ∀ a : V3, dist 0 (a - x1) ^ 2 = dist x1 a ^ 2 := by
    intro a
    rw [dist_zero_left, dist_eq_norm, norm_sub_rev]
  have hkey : ∀ a b c d : V3,
      cayleyR (dist 0 a ^ 2) (dist 0 b ^ 2) (dist 0 c ^ 2) (dist 0 d ^ 2)
        (dist a b ^ 2) (dist a c ^ 2) (dist a d ^ 2) (dist b c ^ 2)
        (dist b d ^ 2) (dist c d ^ 2) = 0 := by
    intro a b c d
    rcases p38_span4_cases a b c d with (⟨u, v, w, hd⟩ | ⟨u, v, w, hd⟩ | ⟨u, v, w, hd⟩ | ⟨u, v, w, hd⟩)
    · -- a = u • b + v • c + w • d: apply the core at (b, c, d), permute
      rw [p38_cayleyR_perm2]
      have hs := p38_cayleyR_5points_simple b c d u v w
      rw [← hd] at hs
      rw [dist_comm b a, dist_comm c a, dist_comm d a] at hs
      exact hs
    · -- b = u • c + v • d + w • a: apply the core at (c, d, a), permute
      rw [p38_cayleyR_perm3]
      have hs := p38_cayleyR_5points_simple c d a u v w
      rw [← hd] at hs
      rw [dist_comm c a, dist_comm c b, dist_comm d a, dist_comm d b] at hs
      exact hs
    · -- c = u • d + v • a + w • b: apply the core at (d, a, b), permute
      rw [p38_cayleyR_perm4]
      have hs := p38_cayleyR_5points_simple d a b u v w
      rw [← hd] at hs
      rw [dist_comm d a, dist_comm d b, dist_comm d c] at hs
      exact hs
    · -- d = u • a + v • b + w • c: apply the core at (a, b, c) directly
      rw [hd]
      exact p38_cayleyR_5points_simple a b c u v w
  have h := hkey (x2 - x1) (x3 - x1) (x4 - x1) (x5 - x1)
  rw [hdist, hdist, hdist, hdist, hdist, hdist, h0, h0, h0, h0] at h
  exact h

/-- `th3a` (fan.hl:368): non-collinearity gives `Disjoint {x, v} {u}`.
Private copy (LocalFanStepW36 is unimportable here: cycle). -/
private theorem p38_th3a {x v u : V3} (h : ¬ Collinear3 x v u) :
    Disjoint ({x, v} : Set V3) {u} := by
  have hux : u ≠ x := fun he => h (by
    rw [he]
    show Collinear ℝ ({x, v, x} : Set V3)
    have hset : ({x, v, x} : Set V3) = {x, v} := by
      ext q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [hset]; exact collinear_pair ℝ x v)
  have huv : u ≠ v := fun he => h (by
    rw [he]
    show Collinear ℝ ({x, v, v} : Set V3)
    have hset : ({x, v, v} : Set V3) = {x, v} := by
      ext q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [hset]; exact collinear_pair ℝ x v)
  rw [Set.disjoint_singleton_right]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  exact ⟨hux, huv⟩

/-- HOL `muR_ALT` (terminal.hl:1610): `rfl` by the `muRP38` definition. -/
theorem muR_ALT (y1 y2 y3 y4 y5 y6 y7 y8 y9 : ℝ) :
    muRP38 y1 y2 y3 y4 y5 y6 y7 y8 y9 =
      cayleyRP38 (y6 * y6) (y5 * y5) (y1 * y1) (y7 * y7) (y4 * y4) (y2 * y2)
        (y8 * y8) (y3 * y3) (y9 * y9) :=
  rfl

set_option linter.constructorNameAsVariable false in
/-- HOL `enclosed4_lemma` (terminal.hl:1623-1740). DISCHARGED 2026-11-14:
`muR` is a quadratic in the squared `dist v1 v3` with leading coefficient
`ups_x (‖v0‖²) (‖v2‖²) (dist v0 v2²)` (HOL `LTCTBAN`, coefficient inlined
via the values at `0` and `1` — the tree has no `cayleytr` body);
`CAYLEYR_5POINTS` at `(0, v0, v2, v1, v3)` makes `dist v1 v3 ^ 2` a root;
the discriminant is `16 * delta_y * delta_y` (HOL `DISCRIMINANT_OF_CAY`)
with both factors nonnegative (HOL `delta_y_pos`); at discriminant zero
`quadratic_root_plus_disc0_eq` applies directly, else the reflection
`v1'` of `v1` in the plane `span{v0, v2}` (HOL `reflection`,
`dist_reflection_special`, `dist_reflection_lemma`) supplies a strictly
smaller second root (`chi_msb` signs, HOL `CHI_MSB_COPLANAR` direction via
`coplanar_delta_y_zero`) and `quadratic_root_plus_gt_eq` pins the larger
root to `dist v1 v3 ^ 2`. -/
theorem enclosed4_lemma (v0 v1 v2 v3 : V3) :
    0 < upsX (‖v0‖ * ‖v0‖) (‖v2‖ * ‖v2‖) (dist v0 v2 * dist v0 v2) →
      chiMsb [0, v0, v2] v1 * chiMsb [0, v0, v2] v3 ≤ 0 →
      dist v1 v3 =
        enclosedP38 ‖v1‖ (dist v0 v1) (dist v1 v2) (dist v0 v2) ‖v2‖ ‖v0‖
          ‖v3‖ (dist v0 v3) (dist v2 v3) := by
  set_option maxRecDepth 65536 in
  intro h1 h2
  set a := upsX (‖v0‖ * ‖v0‖) (‖v2‖ * ‖v2‖) (dist v0 v2 * dist v0 v2) with hadef
  set c := cayleyR (‖v0‖ * ‖v0‖) (‖v2‖ * ‖v2‖) (‖v1‖ * ‖v1‖) (‖v3‖ * ‖v3‖)
      (dist v0 v2 * dist v0 v2) (dist v0 v1 * dist v0 v1) (dist v0 v3 * dist v0 v3)
      (dist v1 v2 * dist v1 v2) (dist v2 v3 * dist v2 v3) 0 with hcdef
  set L := cayleyR (‖v0‖ * ‖v0‖) (‖v2‖ * ‖v2‖) (‖v1‖ * ‖v1‖) (‖v3‖ * ‖v3‖)
      (dist v0 v2 * dist v0 v2) (dist v0 v1 * dist v0 v1) (dist v0 v3 * dist v0 v3)
      (dist v1 v2 * dist v1 v2) (dist v2 v3 * dist v2 v3) 1 - c - a with hLdef
  set x45v := dist v1 v3 * dist v1 v3 with hx45def
  have ha_pos : 0 < a := h1
  have hquad : ∀ t : ℝ, muRP38 ‖v1‖ (dist v0 v1) (dist v1 v2) (dist v0 v2) ‖v2‖
      ‖v0‖ ‖v3‖ (dist v0 v3) (dist v2 v3) t = a * t ^ 2 + L * t + c := by
    intro t
    exact p38_cayleyR_quadratic _ _ _ _ _ _ _ _ _ t
  have hcm := CAYLEYR_5POINTS 0 v0 v2 v1 v3
  rw [dist_zero_left, dist_zero_left, dist_zero_left, dist_zero_left, pow_two,
    pow_two, pow_two, pow_two, pow_two, pow_two, pow_two, pow_two, pow_two,
    pow_two, dist_comm v2 v1] at hcm
  have ht0 : a * x45v ^ 2 + L * x45v + c = 0 := by
    rw [← hquad x45v]
    exact hcm
  have habc : abcOfQuadraticP38 (muRP38 ‖v1‖ (dist v0 v1) (dist v1 v2)
      (dist v0 v2) ‖v2‖ ‖v0‖ ‖v3‖ (dist v0 v3) (dist v2 v3)) = (a, L, c) := by
    unfold abcOfQuadraticP38
    rw [hquad 1, hquad (-1), hquad 0]
    simp only [Prod.mk.injEq]
    exact ⟨by ring, by ring, by ring⟩
  have hdisc : L ^ 2 - 4 * a * c
      = 16 * deltaY ‖v0‖ ‖v2‖ ‖v1‖ (dist v1 v2) (dist v0 v1) (dist v0 v2)
        * deltaY ‖v0‖ ‖v2‖ ‖v3‖ (dist v2 v3) (dist v0 v3) (dist v0 v2) := by
    rw [hLdef, hcdef, hadef]
    exact p38_cayleyR_disc5 ‖v0‖ ‖v2‖ ‖v1‖ ‖v3‖ (dist v0 v2) (dist v0 v1)
      (dist v0 v3) (dist v1 v2) (dist v2 v3)
  have hd1v : 0 ≤ deltaY ‖v0‖ ‖v2‖ ‖v1‖ (dist v1 v2) (dist v0 v1) (dist v0 v2) := by
    have h := DELTA_Y_POS_4POINTS 0 v0 v2 v1
    rwa [dist_zero_left, dist_zero_left, dist_zero_left, dist_comm v2 v1] at h
  have hd2v : 0 ≤ deltaY ‖v0‖ ‖v2‖ ‖v3‖ (dist v2 v3) (dist v0 v3) (dist v0 v2) := by
    have h := DELTA_Y_POS_4POINTS 0 v0 v2 v3
    rwa [dist_zero_left, dist_zero_left, dist_zero_left] at h
  have hdisc_nn : 0 ≤ L ^ 2 - 4 * a * c := by
    rw [hdisc]
    exact mul_nonneg (mul_nonneg (by norm_num) hd1v) hd2v
  by_cases hd0 : L ^ 2 - 4 * a * c = 0
  · have hroot : quadraticRootPlus a L c = x45v :=
      p38_quadRootPlus_disc0 (ne_of_gt ha_pos) hd0 ht0
    unfold enclosedP38
    simp only [habc]
    rw [hroot, Real.sqrt_mul_self dist_nonneg]
  · have hdpos : 0 < L ^ 2 - 4 * a * c := lt_of_le_of_ne hdisc_nn (Ne.symm hd0)
    have hprod0 : chiMsb [0, v0, v2] v1 * chiMsb [0, v0, v2] v3 ≠ 0 := by
      intro hz
      rcases mul_eq_zero.mp hz with h1z | h3z
      · have hcop : Coplanar ({0, v0, v2, v1} : Set V3) :=
          (CHI_MSB_COPLANAR 0 v0 v2 v1).mpr h1z
        have hdz := p38_coplanar_deltaY_zero 0 v0 v2 v1 hcop
        rw [dist_zero_left, dist_zero_left, dist_zero_left, dist_comm v2 v1] at hdz
        rw [hdisc] at hd0
        have hz16 : (16:ℝ) * deltaY ‖v0‖ ‖v2‖ ‖v1‖ (dist v1 v2) (dist v0 v1)
            (dist v0 v2) * deltaY ‖v0‖ ‖v2‖ ‖v3‖ (dist v2 v3) (dist v0 v3)
            (dist v0 v2) = 0 := by
          rw [hdz, mul_zero, zero_mul]
        exact absurd hz16 hd0
      · have hcop : Coplanar ({0, v0, v2, v3} : Set V3) :=
          (CHI_MSB_COPLANAR 0 v0 v2 v3).mpr h3z
        have hdz := p38_coplanar_deltaY_zero 0 v0 v2 v3 hcop
        rw [dist_zero_left, dist_zero_left, dist_zero_left] at hdz
        rw [hdisc] at hd0
        exact absurd (mul_eq_zero.mpr (Or.inr hdz)) hd0
    have hprod_neg : (v1 ⬝ᵥ (WithLp.toLp 2
          (crossProduct ((v0 : V3) : Fin 3 → ℝ) ((v2 : V3) : Fin 3 → ℝ)) : V3))
        * (v3 ⬝ᵥ (WithLp.toLp 2
          (crossProduct ((v0 : V3) : Fin 3 → ℝ) ((v2 : V3) : Fin 3 → ℝ)) : V3)) < 0 := by
      rw [← p38_chi_dot v0 v2 v3, ← p38_chi_dot v0 v2 v1]
      exact lt_of_le_of_ne h2 hprod0
    have hn0 : (WithLp.toLp 2 (crossProduct ((v0 : V3) : Fin 3 → ℝ)
          ((v2 : V3) : Fin 3 → ℝ)) : V3) ≠ 0 := by
      intro hz
      have e1 : (WithLp.toLp 2 (crossProduct ((v0 : V3) : Fin 3 → ℝ)
            ((v2 : V3) : Fin 3 → ℝ)) : V3) ⬝ᵥ
          (WithLp.toLp 2 (crossProduct ((v0 : V3) : Fin 3 → ℝ)
            ((v2 : V3) : Fin 3 → ℝ)) : V3) = a / 4 := by
        have e0 : ‖v0‖ * ‖v0‖ = ((v0 : V3) : Fin 3 → ℝ) ⬝ᵥ ((v0 : V3) : Fin 3 → ℝ) := by
          rw [← pow_two, Kepler.Geom.norm_sq_eq_dot]
        have e2 : ‖v2‖ * ‖v2‖ = ((v2 : V3) : Fin 3 → ℝ) ⬝ᵥ ((v2 : V3) : Fin 3 → ℝ) := by
          rw [← pow_two, Kepler.Geom.norm_sq_eq_dot]
        have e3 : dist v0 v2 * dist v0 v2
            = (((v2 : V3) : Fin 3 → ℝ) - ((v0 : V3) : Fin 3 → ℝ)) ⬝ᵥ
              (((v2 : V3) : Fin 3 → ℝ) - ((v0 : V3) : Fin 3 → ℝ)) := by
          rw [← pow_two, dist_eq_norm, norm_sub_rev, Kepler.Geom.norm_sq_eq_dot,
            WithLp.ofLp_sub]
        rw [hadef, e0, e2, e3, coe_toLp, p38_upsX_dot]
        ring
      rw [hz, WithLp.ofLp_zero, zero_dotProduct] at e1
      linarith
    have hnn_pos : 0 < (WithLp.toLp 2 (crossProduct ((v0 : V3) : Fin 3 → ℝ)
          ((v2 : V3) : Fin 3 → ℝ)) : V3) ⬝ᵥ
        (WithLp.toLp 2 (crossProduct ((v0 : V3) : Fin 3 → ℝ)
          ((v2 : V3) : Fin 3 → ℝ)) : V3) := by
      rw [← Kepler.Geom.norm_sq_eq_dot]
      exact pow_pos (norm_pos_iff.mpr hn0) 2
    have hv0n : v0 ⬝ᵥ (WithLp.toLp 2 (crossProduct ((v0 : V3) : Fin 3 → ℝ)
          ((v2 : V3) : Fin 3 → ℝ)) : V3) = 0 := by
      rw [coe_toLp]
      exact dot_self_cross _ _
    have hv2n : v2 ⬝ᵥ (WithLp.toLp 2 (crossProduct ((v0 : V3) : Fin 3 → ℝ)
          ((v2 : V3) : Fin 3 → ℝ)) : V3) = 0 := dot_cross_self _ _
    have h0n : (0 : V3) ⬝ᵥ (WithLp.toLp 2 (crossProduct ((v0 : V3) : Fin 3 → ℝ)
          ((v2 : V3) : Fin 3 → ℝ)) : V3) = 0 := zero_dotProduct _
    have e14 : dist 0 (p38_reflection (WithLp.toLp 2 (crossProduct ((v0 : V3) : Fin 3 → ℝ)
            ((v2 : V3) : Fin 3 → ℝ)) : V3) v1) ^ 2 = ‖v1‖ * ‖v1‖ := by
      rw [dist_comm 0, p38_dist_reflection_special h0n, dist_zero_right, pow_two]
    have e24 : dist v0 (p38_reflection (WithLp.toLp 2 (crossProduct ((v0 : V3) : Fin 3 → ℝ)
            ((v2 : V3) : Fin 3 → ℝ)) : V3) v1) ^ 2
        = dist v0 v1 * dist v0 v1 := by
      rw [dist_comm v0, p38_dist_reflection_special hv0n, dist_comm v1 v0, pow_two]
    have e34 : dist v2 (p38_reflection (WithLp.toLp 2 (crossProduct ((v0 : V3) : Fin 3 → ℝ)
            ((v2 : V3) : Fin 3 → ℝ)) : V3) v1) ^ 2
        = dist v1 v2 * dist v1 v2 := by
      rw [dist_comm v2, p38_dist_reflection_special hv2n, pow_two]
    have hcm2 := CAYLEYR_5POINTS 0 v0 v2 (p38_reflection (WithLp.toLp 2
        (crossProduct ((v0 : V3) : Fin 3 → ℝ) ((v2 : V3) : Fin 3 → ℝ)) : V3) v1) v3
    rw [e14, e24, e34, dist_zero_left, dist_zero_left, dist_zero_left,
      pow_two, pow_two, pow_two, pow_two, pow_two, pow_two, pow_two] at hcm2
    have ht0r : a * (dist (p38_reflection (WithLp.toLp 2 (crossProduct ((v0 : V3) : Fin 3 → ℝ)
            ((v2 : V3) : Fin 3 → ℝ)) : V3) v1) v3
          * dist (p38_reflection (WithLp.toLp 2 (crossProduct ((v0 : V3) : Fin 3 → ℝ)
            ((v2 : V3) : Fin 3 → ℝ)) : V3) v1) v3) ^ 2
        + L * (dist (p38_reflection (WithLp.toLp 2 (crossProduct ((v0 : V3) : Fin 3 → ℝ)
            ((v2 : V3) : Fin 3 → ℝ)) : V3) v1) v3
          * dist (p38_reflection (WithLp.toLp 2 (crossProduct ((v0 : V3) : Fin 3 → ℝ)
            ((v2 : V3) : Fin 3 → ℝ)) : V3) v1) v3) + c = 0 := by
      rw [← hquad (dist (p38_reflection (WithLp.toLp 2 (crossProduct ((v0 : V3) : Fin 3 → ℝ)
            ((v2 : V3) : Fin 3 → ℝ)) : V3) v1) v3
          * dist (p38_reflection (WithLp.toLp 2 (crossProduct ((v0 : V3) : Fin 3 → ℝ)
            ((v2 : V3) : Fin 3 → ℝ)) : V3) v1) v3)]
      exact hcm2
    have hyx : dist (p38_reflection (WithLp.toLp 2 (crossProduct ((v0 : V3) : Fin 3 → ℝ)
            ((v2 : V3) : Fin 3 → ℝ)) : V3) v1) v3
        * dist (p38_reflection (WithLp.toLp 2 (crossProduct ((v0 : V3) : Fin 3 → ℝ)
            ((v2 : V3) : Fin 3 → ℝ)) : V3) v1) v3 < x45v := by
      have he : dist (p38_reflection (WithLp.toLp 2 (crossProduct ((v0 : V3) : Fin 3 → ℝ) ((v2 : V3) : Fin 3 → ℝ)) : V3) v1) v3 ^ 2
          = dist v1 v3 ^ 2 + 4 * (v3 ⬝ᵥ (WithLp.toLp 2 (crossProduct ((v0 : V3) : Fin 3 → ℝ) ((v2 : V3) : Fin 3 → ℝ)) : V3)) * (v1 ⬝ᵥ (WithLp.toLp 2 (crossProduct ((v0 : V3) : Fin 3 → ℝ) ((v2 : V3) : Fin 3 → ℝ)) : V3)) / ((WithLp.toLp 2 (crossProduct ((v0 : V3) : Fin 3 → ℝ) ((v2 : V3) : Fin 3 → ℝ)) : V3) ⬝ᵥ (WithLp.toLp 2 (crossProduct ((v0 : V3) : Fin 3 → ℝ) ((v2 : V3) : Fin 3 → ℝ)) : V3)) :=
        p38_dist_reflection_lemma hn0
      rw [pow_two, pow_two, ← hx45def] at he
      have hT : 4 * (v3 ⬝ᵥ (WithLp.toLp 2 (crossProduct ((v0 : V3) : Fin 3 → ℝ) ((v2 : V3) : Fin 3 → ℝ)) : V3)) * (v1 ⬝ᵥ (WithLp.toLp 2 (crossProduct ((v0 : V3) : Fin 3 → ℝ) ((v2 : V3) : Fin 3 → ℝ)) : V3)) < 0 := by
        nlinarith [hprod_neg]
      have h4 : 4 * (v3 ⬝ᵥ (WithLp.toLp 2 (crossProduct ((v0 : V3) : Fin 3 → ℝ) ((v2 : V3) : Fin 3 → ℝ)) : V3)) * (v1 ⬝ᵥ (WithLp.toLp 2 (crossProduct ((v0 : V3) : Fin 3 → ℝ) ((v2 : V3) : Fin 3 → ℝ)) : V3)) / ((WithLp.toLp 2 (crossProduct ((v0 : V3) : Fin 3 → ℝ) ((v2 : V3) : Fin 3 → ℝ)) : V3) ⬝ᵥ (WithLp.toLp 2 (crossProduct ((v0 : V3) : Fin 3 → ℝ) ((v2 : V3) : Fin 3 → ℝ)) : V3)) < 0 :=
        div_neg_of_neg_of_pos hT hnn_pos
      nlinarith [he, h4]
    have hroot : quadraticRootPlus a L c = x45v :=
      p38_quadRootPlus_gt ha_pos hdisc_nn ht0 ht0r hyx
    unfold enclosedP38
    simp only [habc]
    rw [hroot, Real.sqrt_mul_self dist_nonneg]

/-- Helper (private, 2026-11-14): `azim_in_fan` (LA1, `sigmaFan` body) =
`azim_in_fan_p2` (LA2, `EE`+`azim_cycle` body) on fan darts — verbatim
route of LA14's W7 bridge (f): `EE_elim` identifies the guard sets,
`AZIM_CYCLE_EQ_SIGMA_FAN_ALT` identifies the successor. -/
private theorem azimInFan_eq_azimInFan_p2_p38 {V : Set V3} {E : Set (Set V3)}
    (hfan : Fan.FAN 0 V E) {d : V3 × V3} (hd : d ∈ Fan.dart1OfFan V E) :
    azimInFan d E = azimInFan_p2 d E := by
  have hw : d.2 ∈ Fan.setOfEdge d.1 V E := by
    rw [← Fan.properties_of_setOfEdge_fan 0 V E d.1 d.2 hfan]
    exact hd
  have hso : Fan.setOfEdge d.1 Set.univ E = Fan.setOfEdge d.1 V E := by
    rw [← EE_elim hfan d.1]
    simp [Fan.setOfEdge, EE_p2]
  have hsf : Fan.sigmaFan 0 Set.univ E d.1 d.2 = Fan.sigmaFan 0 V E d.1 d.2 := by
    unfold Fan.sigmaFan
    rw [hso]
  unfold azimInFan azimInFan_p2
  by_cases hnc : 1 < (ee d.1 E).ncard
  · rw [if_pos hnc, if_pos (show 1 < (EE_p2 d.1 E).ncard from hnc), hsf,
      EE_elim hfan d.1]
    exact congrArg (azim 0 d.1 d.2) (AZIM_CYCLE_EQ_SIGMA_FAN_ALT hfan hw).symm
  · rw [if_neg hnc, if_neg (show ¬(1 < (EE_p2 d.1 E).ncard) from hnc)]

/-- Helper (private, 2026-11-14): matching `wedge_in_fan_ge` bridge (LA14's
W7 bridge (g), same route). -/
private theorem wedgeInFanGe_eq_wedgeInFanGe_p2_p38 {V : Set V3}
    {E : Set (Set V3)} (hfan : Fan.FAN 0 V E) {d : V3 × V3}
    (hd : d ∈ Fan.dart1OfFan V E) :
    wedgeInFanGe d E = wedgeInFanGe_p2 d E := by
  have hw : d.2 ∈ Fan.setOfEdge d.1 V E := by
    rw [← Fan.properties_of_setOfEdge_fan 0 V E d.1 d.2 hfan]
    exact hd
  have hso : Fan.setOfEdge d.1 Set.univ E = Fan.setOfEdge d.1 V E := by
    rw [← EE_elim hfan d.1]
    simp [Fan.setOfEdge, EE_p2]
  have hsf : Fan.sigmaFan 0 Set.univ E d.1 d.2 = Fan.sigmaFan 0 V E d.1 d.2 := by
    unfold Fan.sigmaFan
    rw [hso]
  have hee : ee d.1 E = Fan.setOfEdge d.1 V E := by
    rw [← EE_elim hfan d.1]
    rfl
  unfold wedgeInFanGe wedgeInFanGe_p2
  rw [hee, EE_elim hfan d.1, hsf, AZIM_CYCLE_EQ_SIGMA_FAN_ALT hfan hw]
  rfl

/-- HOL `IN_V_IMP_AZIM_LESS_PI_ALT` (terminal.hl:1768). DISCHARGED
2026-11-14: the LA5 route of `Local_lemmas.IN_V_IMP_AZIM_LESS_PI` behind the
`localFanEquiv_p35` bridge — `(v, rho v)` is a dart (`LOCAL_FAN_RHO_NODE_PROS2`),
the convex wedge condition puts `w` in the `wedgeGe` sector at that dart
(`DETERMINE_WEDGE_IN_FAN` via the `_p38` wedge bridge), the sector bound
reads off `azimInFan` (`LOFA_DETERMINE_AZIM_IN_FA` via the `_p38`
azimInFan bridge), and the convex conjunct bounds it by `pi`. -/
theorem IN_V_IMP_AZIM_LESS_PI_ALT (V : Set V3) (E : Set (Set V3))
    (FF : Set (V3 × V3)) (v : V3) (hcf : ConvexLocalFan V E FF) (hv : v ∈ V)
    (w : V3) (hw : w ∈ V) :
    azim 0 v (rhoNode1 FF v) w ≤ Real.pi := by
  have hlf : LocalFan V E FF := hcf.1
  have hlf2 : localFan_p2 V E FF :=
    localFan_p2.of_localFan_p3 (localFanEquiv_p35.mp hlf)
  obtain ⟨hfan, -, -, -, -, hsub, -⟩ := localFan_data hlf
  have hdart : (v, rhoNode1_p2 FF v) ∈ FF := (LOCAL_FAN_RHO_NODE_PROS2 hlf2).2 v hv
  have hd1 : (v, rhoNode1_p2 FF v) ∈ Fan.dart1OfFan V E := hsub hdart
  have hwedge : w ∈ wedgeInFanGe (v, rhoNode1_p2 FF v) E := (hcf.2 _ hdart).2 hw
  rw [wedgeInFanGe_eq_wedgeInFanGe_p2_p38 hfan hd1,
    DETERMINE_WEDGE_IN_FAN hlf2 hdart] at hwedge
  have hle1 : azim 0 v (rhoNode1_p2 FF v) w ≤
      azim 0 v (rhoNode1_p2 FF v) (azimCycle_p2 (EE_p2 v E) 0 v (rhoNode1_p2 FF v)) :=
    (WEDGE_GE_AZIM_LE w 0 v (rhoNode1_p2 FF v)
      (azimCycle_p2 (EE_p2 v E) 0 v (rhoNode1_p2 FF v))).mp hwedge
  have hmid : azim 0 v (rhoNode1_p2 FF v)
      (azimCycle_p2 (EE_p2 v E) 0 v (rhoNode1_p2 FF v)) =
      azimInFan (v, rhoNode1_p2 FF v) E := by
    rw [azimInFan_eq_azimInFan_p2_p38 hfan hd1]
    exact (LOFA_DETERMINE_AZIM_IN_FA hlf2 hdart).symm
  have hle3 : azimInFan (v, rhoNode1_p2 FF v) E ≤ Real.pi := (hcf.2 _ hdart).1
  rw [hmid] at hle1
  exact le_trans hle1 hle3

/-- HOL `vv_enclosed4` (terminal.hl:1777-1930). DISCHARGED 2026-11-14: the
two `enclosed4_lemma` hypotheses are fed as follows — the `ups_x`
positivity from `NONPARALLEL_BALL_ANNULUS40_ALT` (the annulus points are
never collinear with the origin) via `not_col_eq_upsX_pos_p21`; the
`chi_msb` product via a wedge/azim dichotomy: with `azim < pi`
(`IN_V_IMP_AZIM_LESS_PI_ALT` + `vv_rho_node1`, `vv_azim_le`,
`WEDGE_GE_EQ_AFF_GE`, `AFF_GE_2_2`) the affine combination expansion of
`vv (i + 2)` gives product `-t3 * t4 * chi² ≤ 0` (HOL
`chi_msb_swap_23`/`chi_msb_additive_d`); with `azim = pi` (`LDURDPN`) the
intersection point of `line[0, vv i]` with `conv0 {vv (i+1), vv (i+3)}`
vanishes under `chi_msb [0, vv i, vv (i+2)]` (HOL
`AFFINE_IMP_CHI_MSB_0`), giving `t3 chi_a + t4 chi_b = 0` with positive
weights. -/
theorem vv_enclosed4 (vv : ℕ → V3) (i : ℕ)
    (hper : Periodic vv 4)
    (hd1 : dist (vv i) (vv (i + 1)) < 4)
    (hd2 : dist (vv i) (vv (i + 3)) < 4)
    (hsep : ∀ i j : ℕ, ¬(vv i = vv j) → 2 ≤ dist (vv i) (vv j))
    (hsub : Set.range vv ⊆ ballAnnulus)
    (hd3 : dist (vv i) (vv (i + 2)) < 4)
    (hcf : ConvexLocalFan (Set.range vv)
      (Set.range fun i => {vv i, vv (i + 1)}) (Set.range fun i => (vv i, vv (i + 1))))
    (hinj : ∀ i j : ℕ, i < 4 ∧ j < 4 ∧ vv i = vv j → i = j) :
    dist (vv (i + 1)) (vv (i + 3)) =
      enclosedP38 ‖vv (i + 1)‖ (dist (vv i) (vv (i + 1)))
        (dist (vv (i + 1)) (vv (i + 2))) (dist (vv i) (vv (i + 2))) ‖vv (i + 2)‖
        ‖vv i‖ ‖vv (i + 3)‖ (dist (vv i) (vv (i + 3)))
        (dist (vv (i + 2)) (vv (i + 3))) := by
  have hball : ∀ j : ℕ, vv j ∈ ballAnnulus := fun j => hsub (Set.mem_range_self j)
  have hk0 : (0 : ℕ) < 4 := by norm_num
  have h02 : vv i ≠ vv (i + 2) := by
    intro h
    have e := cycle_mod_inj_p38 hper hk0 hinj h
    omega
  have h01 : vv i ≠ vv (i + 1) := by
    intro h
    have e := cycle_mod_inj_p38 hper hk0 hinj h
    omega
  have h03 : vv i ≠ vv (i + 3) := by
    intro h
    have e := cycle_mod_inj_p38 hper hk0 hinj h
    omega
  have hdsep02 : 2 ≤ dist (vv i) (vv (i + 2)) := hsep i (i + 2) h02
  have hnc01 : ¬ Collinear3 0 (vv i) (vv (i + 1)) :=
    NONPARALLEL_BALL_ANNULUS40_ALT (vv i) (vv (i + 1)) (hsep i (i + 1) h01) hd1
      (hball i) (hball (i + 1))
  have hnc03 : ¬ Collinear3 0 (vv i) (vv (i + 3)) :=
    NONPARALLEL_BALL_ANNULUS40_ALT (vv i) (vv (i + 3)) (hsep i (i + 3) h03) hd2
      (hball i) (hball (i + 3))
  have hnc02 : ¬ Collinear3 0 (vv i) (vv (i + 2)) :=
    NONPARALLEL_BALL_ANNULUS40_ALT (vv i) (vv (i + 2)) hdsep02 hd3
      (hball i) (hball (i + 2))
  refine enclosed4_lemma (vv i) (vv (i + 1)) (vv (i + 2)) (vv (i + 3)) ?_ ?_
  · have h := (not_col_eq_upsX_pos_p21 0 (vv i) (vv (i + 2))).mp hnc02
    rwa [dist_zero_left, dist_zero_left, pow_two, pow_two, pow_two] at h
  · by_cases hchi1 : chiMsb [0, vv i, vv (i + 2)] (vv (i + 1)) = 0
    · rw [hchi1, zero_mul]
    · by_cases hchi3 : chiMsb [0, vv i, vv (i + 2)] (vv (i + 3)) = 0
      · rw [hchi3, mul_zero]
      · have hvi : vv i ∈ Set.range vv := Set.mem_range_self i
        have hv3 : vv (i + 3) ∈ Set.range vv := Set.mem_range_self (i + 3)
        have haz_le : azim 0 (vv i) (vv (i + 1)) (vv (i + 3)) ≤ Real.pi := by
          have h := IN_V_IMP_AZIM_LESS_PI_ALT (Set.range vv)
            (Set.range fun i => {vv i, vv (i + 1)}) (Set.range fun i => (vv i, vv (i + 1)))
            (vv i) hcf hvi (vv (i + 3)) hv3
          rw [vv_rho_node1 vv 4 hper (by norm_num) hinj i] at h
          exact h
        have hmod2 : ¬(i % 4 = (i + 2) % 4) := by omega
        have hwedge : vv (i + 2) ∈ wedgeGe_p2 0 (vv i) (vv (i + 1)) (vv (i + 3)) := by
          refine (WEDGE_GE_AZIM_LE _ _ _ _ _).mpr ?_
          rw [show i + 3 = i + 4 - 1 by omega]
          exact vv_azim_le vv 4 i (i + 2) hper (by norm_num) hsub hd1
            (by rw [show i + (4 - 1) = i + 3 by omega]; exact hd2) hd3 hmod2 hsep hcf hinj
        by_cases hlt : azim 0 (vv i) (vv (i + 1)) (vv (i + 3)) < Real.pi
        · have hdisj1 : Disjoint ({0, vv i} : Set V3) ({vv (i + 1)} : Set V3) :=
            p38_th3a hnc01
          have hdisj2 : Disjoint ({0, vv i} : Set V3) ({vv (i + 3)} : Set V3) :=
            p38_th3a hnc03
          have hdisj : Disjoint ({0, vv i} : Set V3)
              ({vv (i + 1), vv (i + 3)} : Set V3) := by
            have e : ({vv (i + 1), vv (i + 3)} : Set V3)
                = {vv (i + 1)} ∪ {vv (i + 3)} := by
              rw [Set.insert_eq]
            rw [e]
            exact hdisj1.union_right hdisj2
          rw [WEDGE_GE_EQ_AFF_GE hlt hnc01 hnc03,
            AFF_GE_2_2 _ _ _ _ hdisj, Set.mem_setOf_eq] at hwedge
          obtain ⟨t1, t2, t3, t4, ht3, ht4, hsum, heq⟩ := hwedge
          have hF1 : chiMsb [0, vv i, vv (i + 2)] (vv (i + 1))
              = -t4 * chiMsb [0, vv i, vv (i + 1)] (vv (i + 3)) := by
            rw [heq, chi_msb_swap_23,
              chi_msb_additive_d 0 (vv i) (vv (i + 1)) (vv (i + 3)) t1 t2 t3 t4 hsum]
            ring
          have hE : t1 • (0 : V3) + t2 • vv i + t3 • vv (i + 1) + t4 • vv (i + 3)
              = t1 • (0 : V3) + t2 • vv i + t4 • vv (i + 3) + t3 • vv (i + 1) := by
            module
          have hF2 : chiMsb [0, vv i, vv (i + 2)] (vv (i + 3))
              = t3 * chiMsb [0, vv i, vv (i + 1)] (vv (i + 3)) := by
            rw [heq, chi_msb_swap_23, hE,
              chi_msb_additive_d 0 (vv i) (vv (i + 3)) (vv (i + 1)) t1 t2 t4 t3
                (by linarith : t1 + t2 + t4 + t3 = 1),
              chi_msb_swap_23]
            ring
          rw [hF1, hF2]
          have hnn : 0 ≤ t3 * t4 * chiMsb [0, vv i, vv (i + 1)] (vv (i + 3)) ^ 2 :=
            mul_nonneg (mul_nonneg ht3 ht4) (sq_nonneg _)
          nlinarith [hnn]
        · have hge : Real.pi ≤ azim 0 (vv i) (vv (i + 1)) (vv (i + 3)) := not_lt.mp hlt
          have hpi : azim 0 (vv i) (vv (i + 1)) (vv (i + 3)) = Real.pi := by
            linarith
          obtain ⟨-, hne⟩ := (LDURDPN hnc01 hnc03).mp hpi
          obtain ⟨z, hz⟩ := (Set.nonempty_iff_ne_empty).2 hne
          have hz1 : z ∈ line[ℝ, 0, vv i] := hz.1
          have hz2 : z ∈ conv0_p2 ({vv (i + 1), vv (i + 3)} : Set V3) := hz.2
          have hab : vv (i + 1) ≠ vv (i + 3) := by
            intro h
            have e := cycle_mod_inj_p38 hper hk0 hinj h
            omega
          obtain ⟨r, hr⟩ := (mem_affineSpan_pair_iff_exists_lineMap_eq).mp hz1
          have hr' : r • vv i = z := by
            have h2 : (AffineMap.lineMap (0 : V3) (vv i)) r = r • vv i := by
              rw [AffineMap.lineMap_apply]
              simp
            rw [← h2]
            exact hr
          have hz2' : Affsign (fun x : ℝ => 0 < x) ∅ ({vv (i + 1), vv (i + 3)} : Set V3) z :=
            hz2
          unfold Affsign at hz2'
          obtain ⟨ff, ffin, hfz, hfpos, hfsum⟩ := hz2'
          have h1f : ffin.toFinset = ({vv (i + 1), vv (i + 3)} : Finset V3) := by
            ext x
            simpa [Set.mem_insert_iff, Set.mem_singleton_iff, hab,
              Set.Finite.mem_toFinset] using x
          rw [h1f, Finset.sum_insert (by simp [hab] : vv (i + 1) ∉ ({vv (i + 3)} : Finset V3)),
            Finset.sum_singleton] at hfz hfsum
          have hfa : 0 < ff (vv (i + 1)) := hfpos _ (by simp)
          have hfb : 0 < ff (vv (i + 3)) := hfpos _ (by simp)
          have hzchi : chiMsb [0, vv i, vv (i + 2)] z = 0 := by
            apply AFFINE_IMP_CHI_MSB_0 [0, vv i, vv (i + 2)] z rfl
            rw [show setOfList [0, vv i, vv (i + 2)] = ({0, vv i, vv (i + 2)} : Set V3) from by
              ext t
              simp [setOfList]]
            exact affineSpan_mono ℝ (by
              intro x hx
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
              rcases hx with h | h
              · exact Or.inl h
              · exact Or.inr (Or.inl h)) hz1
          have hadd := CHI_MSB_ADDITIVE [0, vv i, vv (i + 2)] (vv (i + 1)) (vv (i + 3))
            (ff (vv (i + 1))) (ff (vv (i + 3))) hfsum
          rw [← hfz, hzchi] at hadd
          have hP : ff (vv (i + 1)) * chiMsb [0, vv i, vv (i + 2)] (vv (i + 1))
              + ff (vv (i + 3)) * chiMsb [0, vv i, vv (i + 2)] (vv (i + 3)) = 0 := by
            linarith
          have hM : ff (vv (i + 1)) * ff (vv (i + 3))
              * (chiMsb [0, vv i, vv (i + 2)] (vv (i + 1))
                * chiMsb [0, vv i, vv (i + 2)] (vv (i + 3)))
              = -(ff (vv (i + 1)) * chiMsb [0, vv i, vv (i + 2)] (vv (i + 1))) ^ 2 := by
            linear_combination (ff (vv (i + 1)) * chiMsb [0, vv i, vv (i + 2)] (vv (i + 1))) * hP
          have h4 : ff (vv (i + 1)) * ff (vv (i + 3))
              * (chiMsb [0, vv i, vv (i + 2)] (vv (i + 1))
                * chiMsb [0, vv i, vv (i + 2)] (vv (i + 3))) ≤ 0 := by
            rw [hM]
            exact neg_nonpos.mpr (sq_nonneg _)
          nlinarith [h4, mul_pos hfa hfb]

/-- HOL `enclosed_sym` (terminal.hl:1930). -/
theorem enclosed_sym (y1 y2 y3 y4 y5 y6 y7 y8 y9 : ℝ) :
    enclosedP38 y1 y5 y6 y4 y2 y3 y7 y8 y9 =
      enclosedP38 y1 y6 y5 y4 y3 y2 y7 y9 y8 := by
  have h : abcOfQuadraticP38 (muRP38 y1 y5 y6 y4 y2 y3 y7 y8 y9) =
      abcOfQuadraticP38 (muRP38 y1 y6 y5 y4 y3 y2 y7 y9 y8) := by
    set_option maxRecDepth 65536 in
    unfold abcOfQuadraticP38 muRP38 cayleyRP38 cayleyR
    ext <;> ring
  exact congrArg (fun a : ℝ × ℝ × ℝ =>
    Real.sqrt (quadraticRootPlus a.1 a.2.1 a.2.2)) h

/-- HOL `enclosed_sym2` (terminal.hl:1946). -/
theorem enclosed_sym2 (y1 y2 y3 y4 y5 y6 y7 y8 y9 : ℝ) :
    enclosedP38 y1 y5 y6 y4 y2 y3 y7 y8 y9 =
      enclosedP38 y7 y8 y9 y4 y2 y3 y1 y5 y6 := by
  have h : abcOfQuadraticP38 (muRP38 y1 y5 y6 y4 y2 y3 y7 y8 y9) =
      abcOfQuadraticP38 (muRP38 y7 y8 y9 y4 y2 y3 y1 y5 y6) := by
    set_option maxRecDepth 65536 in
    unfold abcOfQuadraticP38 muRP38 cayleyRP38 cayleyR
    ext <;> ring
  exact congrArg (fun a : ℝ × ℝ × ℝ =>
    Real.sqrt (quadraticRootPlus a.1 a.2.1 a.2.2)) h

/-- HOL `convex_local_fan_azim_le_pi` (terminal.hl:1962). DISCHARGED
2026-09-28: the second `convex_local_fan` conjunct gives
`azim_in_fan (vv i, vv (i + 1)) ≤ pi`, and `cycle_azim_in_fan_p38` computes
that value as the claim. -/
theorem convex_local_fan_azim_le_pi (vv : ℕ → V3) (k i : ℕ)
    (hper : Periodic vv k) (hk : 3 ≤ k)
    (hinj : ∀ i j : ℕ, i < k ∧ j < k ∧ vv i = vv j → i = j)
    (hcf : ConvexLocalFan (Set.range vv)
      (Set.range fun i => {vv i, vv (i + 1)}) (Set.range fun i => (vv i, vv (i + 1))))
    (hsub : Set.range vv ⊆ ballAnnulus) :
    azim 0 (vv i) (vv (i + 1)) (vv (i + k - 1)) ≤ Real.pi := by
  have hle := (hcf.2 _ (Set.mem_range_self i)).1
  rw [cycle_azim_in_fan_p38 vv k i hper hk hinj] at hle
  rw [show i + k - 1 = i + (k - 1) by omega]
  exact hle

/-- Helper (proved here 2026-09-28): the `AZIM_LE_PI_EQ_DIHV` bridge rendered
locally from LuneVolume's public `azim_dihv_same` / `azim_dihv_compl` —
on `azim ≤ π` the azimuth equals the geometric dihedral. -/
private theorem p38_azim_eq_dihV {v w v1 v2 : V3} (h1 : ¬ Collinear3 v w v1)
    (h2 : ¬ Collinear3 v w v2) (hp : azim v w v1 v2 ≤ Real.pi) :
    azim v w v1 v2 = dihV v w v1 v2 := by
  rcases lt_or_eq_of_le hp with hlt | heq
  · exact azim_dihv_same h1 h2 hlt
  · have hle : Real.pi ≤ azim v w v1 v2 := by rw [heq]
    have hc := azim_dihv_compl h1 h2 hle
    rw [heq]
    linarith

/-- Helper (proved here 2026-09-28): quad non-collinearity from the k = 4
separation kit — the annulus box plus `NONPARALLEL_BALL_ANNULUS40_ALT`. -/
private theorem p38_quad_ncoll {vv : ℕ → V3} (hsub : Set.range vv ⊆ ballAnnulus)
    (hsep : ∀ i j : ℕ, ¬(vv i = vv j) → 2 ≤ dist (vv i) (vv j))
    (hinj : ∀ i j : ℕ, i < 4 ∧ j < 4 ∧ vv i = vv j → i = j)
    {m n : ℕ} (hm : m < 4) (hn : n < 4) (hne : ¬(m = n))
    (hlt : dist (vv m) (vv n) < 4) : ¬ Collinear3 0 (vv m) (vv n) := by
  refine NONPARALLEL_BALL_ANNULUS40_ALT (vv m) (vv n) ?_ hlt
    (hsub (Set.mem_range_self m)) (hsub (Set.mem_range_self n))
  exact hsep m n (fun he => hne (hinj m n ⟨hm, hn, he⟩))

set_option maxHeartbeats 10000000 in
/-- HOL `vv_quad_split012` (terminal.hl:1996). DISCHARGED 2026-09-28: corners
0 and 2 split along the short diagonal by `vv_split_azim`, corners 1 and 3
convert wholesale via `p38_azim_eq_dihV`; after `rhoFun = rho` the four
`dihV`-corner terms rearrange into `tau3 (vv 0) (vv 1) (vv 2)` +
`tau3 (vv 2) (vv 3) (vv 0)` by `ring`. -/
theorem vv_quad_split012 (vv : ℕ → V3)
    (hper : Periodic vv 4) (hsub : Set.range vv ⊆ ballAnnulus)
    (hd1 : dist (vv 0) (vv 1) < 4) (hd2 : dist (vv 0) (vv 2) < 4)
    (hd3 : dist (vv 0) (vv 3) < 4) (hd4 : dist (vv 1) (vv 2) < 4)
    (hd5 : dist (vv 2) (vv 3) < 4)
    (hsep : ∀ i j : ℕ, ¬(vv i = vv j) → 2 ≤ dist (vv i) (vv j))
    (hcf : ConvexLocalFan (Set.range vv)
      (Set.range fun i => {vv i, vv (i + 1)}) (Set.range fun i => (vv i, vv (i + 1))))
    (hinj : ∀ i j : ℕ, i < 4 ∧ j < 4 ∧ vv i = vv j → i = j) :
    (rhoFun ‖vv 0‖ * azim 0 (vv 0) (vv 1) (vv 3) +
        rhoFun ‖vv 1‖ * azim 0 (vv 1) (vv 2) (vv 0) +
        rhoFun ‖vv 2‖ * azim 0 (vv 2) (vv 3) (vv 1) +
        rhoFun ‖vv 3‖ * azim 0 (vv 3) (vv 0) (vv 2)) -
      (Real.pi + sol0) * 2 =
      tau3 (vv 0) (vv 1) (vv 2) + tau3 (vv 2) (vv 3) (vv 0) := by
  have h40 : vv 4 = vv 0 := by rw [show (4 : ℕ) = 0 + 4 by norm_num]; exact hper 0
  have h50 : vv 5 = vv 1 := by rw [show (5 : ℕ) = 1 + 4 by norm_num]; exact hper 1
  have h62 : vv 6 = vv 2 := by rw [show (6 : ℕ) = 2 + 4 by norm_num]; exact hper 2
  have hS0 : azim 0 (vv 0) (vv 1) (vv 3)
      = azim 0 (vv 0) (vv 1) (vv 2) + azim 0 (vv 0) (vv 2) (vv 3) :=
    vv_split_azim vv 4 0 2 hper (by norm_num) hsub hd1 hd3 hd2 (by norm_num) hsep
      hcf hinj
  have hd52 : dist (vv 2) (vv (2 + (4 - 1))) < 4 := by
    rw [show (2 + (4 - 1) : ℕ) = 5 by norm_num, h50, dist_comm]
    exact hd4
  have hd20 : dist (vv 2) (vv 0) < 4 := by
    rw [dist_comm]
    exact hd2
  have hS2 : azim 0 (vv 2) (vv 3) (vv 1)
      = azim 0 (vv 2) (vv 3) (vv 0) + azim 0 (vv 2) (vv 0) (vv 1) := by
    have hs := vv_split_azim vv 4 2 0 hper (by norm_num) hsub hd5 hd52 hd20
      (by norm_num) hsep hcf hinj
    rwa [show (2 + 4 - 1 : ℕ) = 5 by norm_num, h50] at hs
  have hpi0 : azim 0 (vv 0) (vv 1) (vv 3) ≤ Real.pi :=
    convex_local_fan_azim_le_pi vv 4 0 hper (by norm_num) hinj hcf hsub
  have hpi1 : azim 0 (vv 1) (vv 2) (vv 0) ≤ Real.pi := by
    have h := convex_local_fan_azim_le_pi vv 4 1 hper (by norm_num) hinj hcf hsub
    rwa [show (1 + 4 - 1 : ℕ) = 4 by norm_num, h40] at h
  have hpi2 : azim 0 (vv 2) (vv 3) (vv 1) ≤ Real.pi := by
    have h := convex_local_fan_azim_le_pi vv 4 2 hper (by norm_num) hinj hcf hsub
    rwa [show (2 + 4 - 1 : ℕ) = 5 by norm_num, h50] at h
  have hpi3 : azim 0 (vv 3) (vv 0) (vv 2) ≤ Real.pi := by
    have h := convex_local_fan_azim_le_pi vv 4 3 hper (by norm_num) hinj hcf hsub
    rwa [show (3 + 4 - 1 : ℕ) = 6 by norm_num, h62, h40] at h
  have hnc01 := p38_quad_ncoll (m := 0) (n := 1) hsub hsep hinj (by norm_num) (by norm_num)
    (by norm_num) hd1
  have hnc02 := p38_quad_ncoll (m := 0) (n := 2) hsub hsep hinj (by norm_num) (by norm_num)
    (by norm_num) hd2
  have hnc03 := p38_quad_ncoll (m := 0) (n := 3) hsub hsep hinj (by norm_num) (by norm_num)
    (by norm_num) hd3
  have hnc12 := p38_quad_ncoll (m := 1) (n := 2) hsub hsep hinj (by norm_num) (by norm_num)
    (by norm_num) hd4
  have hnc23 := p38_quad_ncoll (m := 2) (n := 3) hsub hsep hinj (by norm_num) (by norm_num)
    (by norm_num) hd5
  have hnc10 := p38_quad_ncoll (m := 1) (n := 0) hsub hsep hinj (by norm_num) (by norm_num)
    (by norm_num) (by rw [dist_comm]; exact hd1)
  have hnc20 := p38_quad_ncoll (m := 2) (n := 0) hsub hsep hinj (by norm_num) (by norm_num)
    (by norm_num) (by rw [dist_comm]; exact hd2)
  have hnc21 := p38_quad_ncoll (m := 2) (n := 1) hsub hsep hinj (by norm_num) (by norm_num)
    (by norm_num) (by rw [dist_comm]; exact hd4)
  have hnc30 := p38_quad_ncoll (m := 3) (n := 0) hsub hsep hinj (by norm_num) (by norm_num)
    (by norm_num) (by rw [dist_comm]; exact hd3)
  have hnc32 := p38_quad_ncoll (m := 3) (n := 2) hsub hsep hinj (by norm_num) (by norm_num)
    (by norm_num) (by rw [dist_comm]; exact hd5)
  have ha012 : 0 ≤ azim 0 (vv 0) (vv 1) (vv 2) := azim_nonneg _ _ _ _
  have ha023 : 0 ≤ azim 0 (vv 0) (vv 2) (vv 3) := azim_nonneg _ _ _ _
  have hp012 : azim 0 (vv 0) (vv 1) (vv 2) ≤ Real.pi := by linarith
  have hp023 : azim 0 (vv 0) (vv 2) (vv 3) ≤ Real.pi := by linarith
  have ha230 : 0 ≤ azim 0 (vv 2) (vv 3) (vv 0) := azim_nonneg _ _ _ _
  have ha201 : 0 ≤ azim 0 (vv 2) (vv 0) (vv 1) := azim_nonneg _ _ _ _
  have hp230 : azim 0 (vv 2) (vv 3) (vv 0) ≤ Real.pi := by linarith
  have hp201 : azim 0 (vv 2) (vv 0) (vv 1) ≤ Real.pi := by linarith
  rw [rho_rho_fun, rho_rho_fun, rho_rho_fun, rho_rho_fun]
  simp only [tau3]
  rw [hS0, hS2, p38_azim_eq_dihV hnc01 hnc02 hp012,
    p38_azim_eq_dihV hnc02 hnc03 hp023, p38_azim_eq_dihV hnc12 hnc10 hpi1,
    p38_azim_eq_dihV hnc23 hnc20 hp230, p38_azim_eq_dihV hnc20 hnc21 hp201,
    p38_azim_eq_dihV hnc30 hnc32 hpi3]
  ring

set_option maxHeartbeats 10000000 in
/-- HOL `vv_quad_split123` (terminal.hl:2049). DISCHARGED 2026-09-28: mirror
of `vv_quad_split012` — corners 1 and 3 split, corners 0 and 2 convert
wholesale; the four `dihV` terms rearrange into `tau3 (vv 1) (vv 2) (vv 3)` +
`tau3 (vv 3) (vv 0) (vv 1)`. -/
theorem vv_quad_split123 (vv : ℕ → V3)
    (hper : Periodic vv 4) (hsub : Set.range vv ⊆ ballAnnulus)
    (hd1 : dist (vv 0) (vv 1) < 4) (hd2 : dist (vv 0) (vv 3) < 4)
    (hd3 : dist (vv 1) (vv 2) < 4) (hd4 : dist (vv 1) (vv 3) < 4)
    (hd5 : dist (vv 2) (vv 3) < 4)
    (hsep : ∀ i j : ℕ, ¬(vv i = vv j) → 2 ≤ dist (vv i) (vv j))
    (hcf : ConvexLocalFan (Set.range vv)
      (Set.range fun i => {vv i, vv (i + 1)}) (Set.range fun i => (vv i, vv (i + 1))))
    (hinj : ∀ i j : ℕ, i < 4 ∧ j < 4 ∧ vv i = vv j → i = j) :
    (rhoFun ‖vv 0‖ * azim 0 (vv 0) (vv 1) (vv 3) +
        rhoFun ‖vv 1‖ * azim 0 (vv 1) (vv 2) (vv 0) +
        rhoFun ‖vv 2‖ * azim 0 (vv 2) (vv 3) (vv 1) +
        rhoFun ‖vv 3‖ * azim 0 (vv 3) (vv 0) (vv 2)) -
      (Real.pi + sol0) * 2 =
      tau3 (vv 1) (vv 2) (vv 3) + tau3 (vv 3) (vv 0) (vv 1) := by
  have h40 : vv 4 = vv 0 := by rw [show (4 : ℕ) = 0 + 4 by norm_num]; exact hper 0
  have h50 : vv 5 = vv 1 := by rw [show (5 : ℕ) = 1 + 4 by norm_num]; exact hper 1
  have h62 : vv 6 = vv 2 := by rw [show (6 : ℕ) = 2 + 4 by norm_num]; exact hper 2
  have hd14 : dist (vv 1) (vv (1 + (4 - 1))) < 4 := by
    rw [show (1 + (4 - 1) : ℕ) = 4 by norm_num, h40, dist_comm]
    exact hd1
  have hd31 : dist (vv 3) (vv 1) < 4 := by
    rw [dist_comm]
    exact hd4
  have hS1 : azim 0 (vv 1) (vv 2) (vv 0)
      = azim 0 (vv 1) (vv 2) (vv 3) + azim 0 (vv 1) (vv 3) (vv 0) := by
    have hs := vv_split_azim vv 4 1 3 hper (by norm_num) hsub hd3 hd14 hd4
      (by norm_num) hsep hcf hinj
    rwa [show (1 + 4 - 1 : ℕ) = 4 by norm_num, h40] at hs
  have hd34 : dist (vv 3) (vv (3 + (4 - 1))) < 4 := by
    rw [show (3 + (4 - 1) : ℕ) = 6 by norm_num, h62, dist_comm]
    exact hd5
  have hd30 : dist (vv 3) (vv 0) < 4 := by
    rw [dist_comm]
    exact hd2
  have hS3 : azim 0 (vv 3) (vv 0) (vv 2)
      = azim 0 (vv 3) (vv 0) (vv 1) + azim 0 (vv 3) (vv 1) (vv 2) := by
    have hs := vv_split_azim vv 4 3 1 hper (by norm_num) hsub
      (by rw [show (3 + 1 : ℕ) = 4 by norm_num, h40]; exact hd30) hd34 hd31
      (by norm_num) hsep hcf hinj
    rwa [show (3 + 4 - 1 : ℕ) = 6 by norm_num, h62, h40] at hs
  have hpi0 : azim 0 (vv 0) (vv 1) (vv 3) ≤ Real.pi :=
    convex_local_fan_azim_le_pi vv 4 0 hper (by norm_num) hinj hcf hsub
  have hpi1 : azim 0 (vv 1) (vv 2) (vv 0) ≤ Real.pi := by
    have h := convex_local_fan_azim_le_pi vv 4 1 hper (by norm_num) hinj hcf hsub
    rwa [show (1 + 4 - 1 : ℕ) = 4 by norm_num, h40] at h
  have hpi2 : azim 0 (vv 2) (vv 3) (vv 1) ≤ Real.pi := by
    have h := convex_local_fan_azim_le_pi vv 4 2 hper (by norm_num) hinj hcf hsub
    rwa [show (2 + 4 - 1 : ℕ) = 5 by norm_num, h50] at h
  have hpi3 : azim 0 (vv 3) (vv 0) (vv 2) ≤ Real.pi := by
    have h := convex_local_fan_azim_le_pi vv 4 3 hper (by norm_num) hinj hcf hsub
    rwa [show (3 + 4 - 1 : ℕ) = 6 by norm_num, h62, h40] at h
  have hnc01 := p38_quad_ncoll (m := 0) (n := 1) hsub hsep hinj (by norm_num) (by norm_num)
    (by norm_num) hd1
  have hnc03 := p38_quad_ncoll (m := 0) (n := 3) hsub hsep hinj (by norm_num) (by norm_num)
    (by norm_num) hd2
  have hnc12 := p38_quad_ncoll (m := 1) (n := 2) hsub hsep hinj (by norm_num) (by norm_num)
    (by norm_num) hd3
  have hnc13 := p38_quad_ncoll (m := 1) (n := 3) hsub hsep hinj (by norm_num) (by norm_num)
    (by norm_num) hd4
  have hnc23 := p38_quad_ncoll (m := 2) (n := 3) hsub hsep hinj (by norm_num) (by norm_num)
    (by norm_num) hd5
  have hnc10 := p38_quad_ncoll (m := 1) (n := 0) hsub hsep hinj (by norm_num) (by norm_num)
    (by norm_num) (by rw [dist_comm]; exact hd1)
  have hnc21 := p38_quad_ncoll (m := 2) (n := 1) hsub hsep hinj (by norm_num) (by norm_num)
    (by norm_num) (by rw [dist_comm]; exact hd3)
  have hnc30 := p38_quad_ncoll (m := 3) (n := 0) hsub hsep hinj (by norm_num) (by norm_num)
    (by norm_num) (by rw [dist_comm]; exact hd2)
  have hnc31 := p38_quad_ncoll (m := 3) (n := 1) hsub hsep hinj (by norm_num) (by norm_num)
    (by norm_num) (by rw [dist_comm]; exact hd4)
  have hnc32 := p38_quad_ncoll (m := 3) (n := 2) hsub hsep hinj (by norm_num) (by norm_num)
    (by norm_num) (by rw [dist_comm]; exact hd5)
  have ha123 : 0 ≤ azim 0 (vv 1) (vv 2) (vv 3) := azim_nonneg _ _ _ _
  have ha130 : 0 ≤ azim 0 (vv 1) (vv 3) (vv 0) := azim_nonneg _ _ _ _
  have hp123 : azim 0 (vv 1) (vv 2) (vv 3) ≤ Real.pi := by linarith
  have hp130 : azim 0 (vv 1) (vv 3) (vv 0) ≤ Real.pi := by linarith
  have ha301 : 0 ≤ azim 0 (vv 3) (vv 0) (vv 1) := azim_nonneg _ _ _ _
  have ha312 : 0 ≤ azim 0 (vv 3) (vv 1) (vv 2) := azim_nonneg _ _ _ _
  have hp301 : azim 0 (vv 3) (vv 0) (vv 1) ≤ Real.pi := by linarith
  have hp312 : azim 0 (vv 3) (vv 1) (vv 2) ≤ Real.pi := by linarith
  rw [rho_rho_fun, rho_rho_fun, rho_rho_fun, rho_rho_fun]
  simp only [tau3]
  rw [hS1, hS3, p38_azim_eq_dihV hnc01 hnc03 hpi0,
    p38_azim_eq_dihV hnc12 hnc13 hp123, p38_azim_eq_dihV hnc13 hnc10 hp130,
    p38_azim_eq_dihV hnc23 hnc21 hpi2, p38_azim_eq_dihV hnc30 hnc31 hp301,
    p38_azim_eq_dihV hnc31 hnc32 hp312]
  ring

set_option maxHeartbeats 10000000 in
/-- HOL `vv_quad_split_short` (terminal.hl:2103). DISCHARGED 2026-09-28:
compare the two diagonals and invoke `vv_quad_split012` (resp.
`vv_quad_split123`) at `i = 0` (resp. `i = 1`); the `i + 2` / `i + 3`
index arithmetic is discharged by periodicity at `k = 4`. -/
theorem vv_quad_split_short (vv : ℕ → V3)
    (hper : Periodic vv 4) (hsub : Set.range vv ⊆ ballAnnulus)
    (hd1 : dist (vv 0) (vv 1) < 4) (hd2 : dist (vv 0) (vv 3) < 4)
    (hd3 : dist (vv 0) (vv 2) < 4) (hd4 : dist (vv 1) (vv 2) < 4)
    (hd5 : dist (vv 1) (vv 3) < 4) (hd6 : dist (vv 2) (vv 3) < 4)
    (hsep : ∀ i j : ℕ, ¬(vv i = vv j) → 2 ≤ dist (vv i) (vv j))
    (hcf : ConvexLocalFan (Set.range vv)
      (Set.range fun i => {vv i, vv (i + 1)}) (Set.range fun i => (vv i, vv (i + 1))))
    (hinj : ∀ i j : ℕ, i < 4 ∧ j < 4 ∧ vv i = vv j → i = j) :
    ∃ i, i < 2 ∧ dist (vv i) (vv (i + 2)) ≤ dist (vv (i + 1)) (vv (i + 3)) ∧
      (rhoFun ‖vv 0‖ * azim 0 (vv 0) (vv 1) (vv 3) +
          rhoFun ‖vv 1‖ * azim 0 (vv 1) (vv 2) (vv 0) +
          rhoFun ‖vv 2‖ * azim 0 (vv 2) (vv 3) (vv 1) +
          rhoFun ‖vv 3‖ * azim 0 (vv 3) (vv 0) (vv 2)) -
        (Real.pi + sol0) * 2 =
        tau3 (vv i) (vv (i + 1)) (vv (i + 2)) +
          tau3 (vv (i + 2)) (vv (i + 3)) (vv i) := by
  rcases le_or_gt (dist (vv 0) (vv 2)) (dist (vv 1) (vv 3)) with hdiag | hdiag
  · refine ⟨0, by norm_num, hdiag, ?_⟩
    exact vv_quad_split012 vv hper hsub hd1 hd3 hd2 hd4 hd6 hsep hcf hinj
  · refine ⟨1, by norm_num, ?_, ?_⟩
    · rw [show (1 + 2 : ℕ) = 3 by norm_num]
      have h24 : dist (vv 2) (vv (1 + 3)) = dist (vv 0) (vv 2) := by
        rw [show (1 + 3 : ℕ) = 0 + 4 by norm_num, hper 0, dist_comm]
      rw [h24]
      linarith
    · rw [show (1 + 3 : ℕ) = 0 + 4 by norm_num, hper 0]
      exact vv_quad_split123 vv hper hsub hd1 hd2 hd4 hd5 hd6 hsep hcf hinj

/-! ## Section F: terminal inequalities, k ≤ 3 bank (terminal.hl:2145-3100) -/

/-- HOL `SUC_EXPLICIT` (terminal.hl:2145). -/
theorem SUC_EXPLICIT :
    Nat.succ 0 = 1 ∧ Nat.succ 1 = 2 ∧ Nat.succ 2 = 3 ∧ Nat.succ 3 = 4 ∧
    Nat.succ 4 = 5 ∧ Nat.succ 5 = 6 ∧ Nat.succ 6 = 7 ∧ Nat.succ 7 = 8 ∧
    Nat.succ 8 = 9 := by
  norm_num

/-- HOL `cs_adj4_EXPLICIT` (terminal.hl:2153). -/
theorem cs_adj4_EXPLICIT (a b : ℝ) :
    csAdj 4 a b 0 0 = 0 ∧ csAdj 4 a b 0 1 = a ∧ csAdj 4 a b 0 2 = b ∧
    csAdj 4 a b 0 3 = a ∧ csAdj 4 a b 1 0 = a ∧ csAdj 4 a b 1 1 = 0 ∧
    csAdj 4 a b 1 2 = a ∧ csAdj 4 a b 1 3 = b ∧ csAdj 4 a b 2 0 = b ∧
    csAdj 4 a b 2 1 = a ∧ csAdj 4 a b 2 2 = 0 ∧ csAdj 4 a b 2 3 = a ∧
    csAdj 4 a b 3 0 = a ∧ csAdj 4 a b 3 1 = b ∧ csAdj 4 a b 3 2 = a ∧
    csAdj 4 a b 3 3 = 0 := by
  norm_num [csAdj]

/-- HOL `delta_4680581274` (terminal.hl:2179). DISCHARGED 2026-09-28 (the
HOL proof's arithmetic, no LP needed): with `y = y1^2`, `z = y4^2`,
`c = cstab^2`, the delta value is `(-64 + 32c - 4c^2) - y*z*(y + z - 12 - c)`;
the first summand is negative (as `c = 9.0601`), and the second is positive
since `y ≥ c > 0`, `z ≥ 16` and `y + z > 12 + c`. -/
theorem delta_4680581274 (y1 y4 : ℝ) (hy1 : cstab ≤ y1) (hy4 : 4 ≤ y4) :
    deltaY y1 2 2 y4 2 cstab < 0 := by
  have hy1p : 0 < y1 := lt_of_lt_of_le (by norm_num [cstab] : (0:ℝ) < cstab) hy1
  have hy4p : 0 < y4 := lt_of_lt_of_le (by norm_num : (0:ℝ) < 4) hy4
  have hcpos : (0 : ℝ) < cstab := by norm_num [cstab]
  have hy1c : 0 ≤ y1 - cstab := sub_nonneg.mpr hy1
  have hy4c : 0 ≤ y4 - 4 := sub_nonneg.mpr hy4
  have hyy : cstab * cstab ≤ y1 * y1 := by
    nlinarith [hy1c, hcpos]
  have hzz : 16 ≤ y4 * y4 := by
    nlinarith [hy4c, hy4p]
  have hsum : 12 + cstab * cstab < y1 * y1 + y4 * y4 := by linarith
  have key : deltaY y1 2 2 y4 2 cstab =
      (-64 : ℝ) + 32 * (cstab * cstab) - 4 * (cstab * cstab) ^ 2 -
        y1 * y1 * (y4 * y4) * (y1 * y1 + y4 * y4 - (12 + cstab * cstab)) := by
    show deltaX (y1 * y1) ((2 : ℝ) * 2) ((2 : ℝ) * 2) (y4 * y4) ((2 : ℝ) * 2)
      (cstab * cstab) = _
    simp only [deltaX]
    ring
  have hterm1 : (-64 : ℝ) + 32 * (cstab * cstab) - 4 * (cstab * cstab) ^ 2 < 0 := by
    norm_num [cstab]
  have hterm2 : 0 < y1 * y1 * (y4 * y4) * (y1 * y1 + y4 * y4 - (12 + cstab * cstab)) :=
    mul_pos (mul_pos (mul_pos hy1p hy1p) (mul_pos hy4p hy4p))
      (by nlinarith [hsum])
  rw [key]
  linarith

/-- HOL `tau3_sym` (terminal.hl:2218). DISCHARGED 2026-09-20: both
symmetries follow from `dihV_swap23_p38` — each `dihV` term rewrites to the
corresponding term of the permuted sum. -/
theorem tau3_sym (v0 v1 v2 : V3) :
    tau3 v0 v1 v2 = tau3 v0 v2 v1 ∧ tau3 v0 v1 v2 = tau3 v1 v0 v2 := by
  have h0 : ∀ a b c : V3, tau3 a b c = rho (norm a) * dihV 0 a b c +
      rho (norm b) * dihV 0 b c a + rho (norm c) * dihV 0 c a b -
      (Real.pi + sol0) := fun a b c => rfl
  constructor
  · rw [h0, h0, dihV_swap23_p38 0 v0 v1 v2, dihV_swap23_p38 0 v1 v2 v0,
      dihV_swap23_p38 0 v2 v0 v1]
    ring
  · rw [h0, h0, dihV_swap23_p38 0 v0 v1 v2, dihV_swap23_p38 0 v1 v2 v0,
      dihV_swap23_p38 0 v2 v0 v1]
    ring

/-- HOL `INSERT_SUBSET` (terminal.hl:2229). -/
theorem INSERT_SUBSET {α : Type*} (a : α) (A S : Set α) :
    insert a A ⊆ S ↔ a ∈ S ∧ A ⊆ S :=
  insert_subset_iff

/-- HOL `OWZLKVY0` (terminal.hl:2239). -/
theorem OWZLKVY0 (h : main_nonlinear_terminal_v11) :
    ∀ y1 y2 y3 y4 y5 y6 : ℝ,
      2 ≤ y1 ∧ y1 ≤ 2 * h0 ∧ 2 ≤ y1 ∧ y2 ≤ 2 * h0 ∧ 2 ≤ y2 ∧ y2 ≤ 2 * h0 ∧
      2 ≤ y3 ∧ y3 ≤ 2 * h0 ∧ cstab ≤ y4 ∧ y4 ≤ 3.915 ∧ y5 = 2 ∧ y6 = 2 ∧
      200 ≤ deltaY y1 y2 y3 y4 y5 y6 →
      0 ≤ taum y1 y2 y3 y4 y5 y6 := by
  sorry -- DISCHARGES: main_nonlinear_terminal_v11 (external anchor) + LP

/-- HOL `EAR_DELTA_X4` (terminal.hl:2264). -/
theorem EAR_DELTA_X4 (h : main_nonlinear_terminal_v11) :
    ∀ y1 y2 y3 y4 y5 y6 : ℝ,
      2 ≤ y1 ∧ y1 ≤ 2 * h0 ∧ 2 ≤ y2 ∧ y2 ≤ 2 * h0 ∧ 2 ≤ y3 ∧ y3 ≤ 2 * h0 ∧
      cstab ≤ y4 ∧ y4 ≤ 3.915 ∧ y5 = 2 ∧ y6 = 2 ∧
      deltaY y1 y2 y3 y4 y5 y6 ≤ 200 →
      deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) < 0 ∧
      0 < deltaX4 (y2 * y2) (y3 * y3) (y1 * y1) (y5 * y5) (y6 * y6) (y4 * y4) ∧
      0 < deltaX4 (y3 * y3) (y1 * y1) (y2 * y2) (y6 * y6) (y4 * y4) (y5 * y5) := by
  sorry -- DISCHARGES: main_nonlinear_terminal_v11 + LP

/-- HOL `EAR_DIH1_DELTA_0` (terminal.hl:2306). -/
theorem EAR_DIH1_DELTA_0 (h : main_nonlinear_terminal_v11) :
    ∀ y1 y2 y3 y4 y5 y6 : ℝ,
      2 ≤ y1 ∧ y1 ≤ 2 * h0 ∧ 2 ≤ y2 ∧ y2 ≤ 2 * h0 ∧ 2 ≤ y3 ∧ y3 ≤ 2 * h0 ∧
      cstab ≤ y4 ∧ y4 ≤ 3.915 ∧ y5 = 2 ∧ y6 = 2 ∧
      deltaY y1 y2 y3 y4 y5 y6 = 0 →
      dihY y1 y2 y3 y4 y5 y6 = Real.pi := by
  sorry -- DISCHARGES: main_nonlinear_terminal_v11 + LP

/-- HOL `OWZLKVY3` (terminal.hl:2333). -/
theorem OWZLKVY3 (h : main_nonlinear_terminal_v11) :
    ∀ y1 y2 y3 y4 y5 y6 : ℝ,
      2 ≤ y1 ∧ y1 ≤ 2 * h0 ∧ 2 ≤ y2 ∧ y2 ≤ 2 * h0 ∧ 2 ≤ y3 ∧ y3 ≤ 2 * h0 ∧
      cstab ≤ y4 ∧ y4 ≤ 3.915 ∧ y5 = 2 ∧ y6 = 2 ∧
      0 ≤ deltaY y1 y2 y3 y4 y5 y6 ∧
      dihY y1 y2 y3 y4 y5 y6 = Real.pi →
      sol0 * (y1 - 2 * h0) / (2 * h0 - 2) ≤ taum y1 y2 y3 y4 y5 y6 := by
  sorry -- DISCHARGES: main_nonlinear_terminal_v11 + LP

/-- HOL `OWZLKVY1` (terminal.hl:2420). -/
theorem OWZLKVY1 (h : main_nonlinear_terminal_v11) :
    ∀ y1 y2 y3 y4 y5 y6 : ℝ,
      2 ≤ y1 ∧ y1 ≤ 2 * h0 ∧ 2 ≤ y2 ∧ y2 ≤ 2 * h0 ∧ 2 ≤ y3 ∧ y3 ≤ 2 * h0 ∧
      cstab ≤ y4 ∧ y4 ≤ 3.915 ∧ y5 = 2 ∧ y6 = 2 ∧
      0 ≤ deltaY y1 y2 y3 y4 y5 y6 →
      -sol0 ≤ taum y1 y2 y3 y4 y5 y6 := by
  sorry -- DISCHARGES: main_nonlinear_terminal_v11 + LP

/-- HOL `OWZLKVY2` (terminal.hl:2496). -/
theorem OWZLKVY2 (h : main_nonlinear_terminal_v11) :
    ∀ y1 y2 y3 y4 y5 y6 : ℝ,
      y1 = 2 * h0 ∧ 2 ≤ y2 ∧ y2 ≤ 2 * h0 ∧ 2 ≤ y3 ∧ y3 ≤ 2 * h0 ∧
      cstab ≤ y4 ∧ y4 ≤ 3.915 ∧ y5 = 2 ∧ y6 = 2 ∧
      0 ≤ deltaY y1 y2 y3 y4 y5 y6 →
      0 ≤ taum y1 y2 y3 y4 y5 y6 := by
  sorry -- DISCHARGES: main_nonlinear_terminal_v11 + LP

/-- HOL `sqrt8_bounds` (terminal.hl:2549). -/
theorem sqrt8_bounds :
    Real.sqrt 8 ≤ 3.01 ∧ 2 ≤ Real.sqrt 8 ∧ Real.sqrt 8 ≤ 3.62 := by
  have hs1 : 8 ≤ (3.01 : ℝ) ^ 2 := by norm_num
  have hs2 : (2 : ℝ) ^ 2 ≤ 8 := by norm_num
  have hs3 : 8 ≤ (3.62 : ℝ) ^ 2 := by norm_num
  exact ⟨(Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 3.01)).mpr hs1,
    (Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 8)).mpr hs2,
    (Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 3.62)).mpr hs3⟩

/-- HOL `empty_3T2` (terminal.hl:2558). DISCHARGED 2026-11-12 (lane
`emptykit-3`): `taustar_taum` (proved in this file) with `a = b = funlist [] 2 3`,
fed by registry item `OMKYNLT 3336871894`; no registry permutation needed. -/
theorem empty_3T2 (h : main_nonlinear_terminal_v11) :
    ∀ vv : ℕ → V3, BBsV39 scs3T2 vv → 0 ≤ taustarV39 scs3T2 vv := by
  intro vv hB
  have homk : mainEstimate_OMKYNLT_3336871894 :=
    h "OMKYNLT 3336871894" (by simp [mainNonlinearTerminalV11Ids_t11])
  unfold mainEstimate_OMKYNLT_3336871894 at homk
  refine taustar_taum 0 (funlistV39 [] 2 3) (funlistV39 [] 2 3)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ vv ?_
  · norm_num [funlistV39, psort, assocdV39]
  · norm_num [funlistV39, psort, assocdV39]
  · norm_num [funlistV39, psort, assocdV39]
  · norm_num [funlistV39, psort, assocdV39]
  · norm_num [funlistV39, psort, assocdV39]
  · norm_num [funlistV39, psort, assocdV39]
  · intro y1 y2 y3 y4 y5 y6 hy1l hy1u hy2l hy2u hy3l hy3u hy6l hy6u hy4l hy4u
      hy5l hy5u _
    norm_num [funlistV39, psort, assocdV39, h0] at hy1l hy1u hy2l hy2u hy3l hy3u hy6l hy6u hy4l hy4u hy5l hy5u
    have h00 : (0.0:ℝ) = 0 := by norm_num
    rw [← h00]
    refine homk y1 y2 y3 y4 y5 y6 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals linarith
  · exact hB

/-- Helper: the quadrilateral-side rotation (y2 y3 y5 y6 cycling, diagonal
swap y1↔y4) leaves `delta_y` unchanged — a Cayley–Menger polynomial identity
(`ring` after unfolding; numerically re-verified 2026-11-13). -/
private theorem deltaY_quadRot_p38 (a b c d e f : ℝ) :
    deltaY a b c d e f = deltaY d f b a c e := by
  simp only [deltaY, deltaX]; ring

/-- Helper: the squared quadrilateral rotation (r²). -/
private theorem deltaY_quadRotSq_p38 (a b c d e f : ℝ) :
    deltaY a b c d e f = deltaY a e f d b c := by
  simp only [deltaY, deltaX]; ring

/-- Helper: the cubed quadrilateral rotation (r³). -/
private theorem deltaY_quadRotCu_p38 (a b c d e f : ℝ) :
    deltaY a b c d e f = deltaY d c e a f b := by
  simp only [deltaY, deltaX]; ring

/-- Helper: the diagonal swap y1↔y4 together with the side swap y3↔y6. -/
private theorem deltaY_diagSwap_p38 (a b c d e f : ℝ) :
    deltaY a b c d e f = deltaY d b f a e c := by
  simp only [deltaY, deltaX]; ring

/-- Helper: the (2 3)(5 6) side-swap (already the `deltaX_swap23_p38` shape,
lifted to `delta_y`). -/
private theorem deltaY_sideSwap23_p38 (a b c d e f : ℝ) :
    deltaY a b c d e f = deltaY a c b d f e := by
  simp only [deltaY, deltaX]; ring

/-- Helper: rotation r² followed by the diagonal/side swap. -/
private theorem deltaY_rotSqSwap_p38 (a b c d e f : ℝ) :
    deltaY a b c d e f = deltaY d e c a b f := by
  simp only [deltaY, deltaX]; ring

/-- Helper: rotation r followed by the diagonal/side swap. -/
private theorem deltaY_rotSwap_p38 (a b c d e f : ℝ) :
    deltaY a b c d e f = deltaY a f e d c b := by
  simp only [deltaY, deltaX]; ring

/-- HOL `ineq_5691615370_asym` (terminal.hl:2797). DISCHARGED 2026-11-13:
the violation disjunction is a tautology on the box.  The twelve slot
disjuncts are discharged by a `rcases` cascade; in the all-bounds-hold case
the quadrilateral symmetry of `delta_y` (the seven private identities above,
pure Cayley–Menger `ring` facts) reduces to the WLOG ordering
`y2 ≥ y3 ∧ y2 ≥ y5 ∧ y2 ≥ y6 ∧ y3 ≥ y6`, under which the registry
inequality `5691615370` (`mainEstimate_5691615370`, consumed from the
`main_nonlinear_terminal_v11` hypothesis) has its four extra strict-ordering
disjuncts killed and yields `delta_y < 0 ∨ y2+y3+y5+y6 > 8.472`.  This is
the HOL route (WLOG + registry); the direct "crux" box-inequality is thereby
avoided (it is the tight `4+2√5 > 8.472` quad-perimeter fact). -/
theorem ineq_5691615370_asym (h : main_nonlinear_terminal_v11) :
    ∀ y1 y2 y3 y4 y5 y6 : ℝ,
      ineqP38 [(3.0, y1, 3.0), (2, y2, 2.52), (2, y3, 2.52), (3.0, y4, 3.0),
        (2, y5, 2.52), (2, y6, 2.52)]
        (deltaY y1 y2 y3 y4 y5 y6 < 0 ∨
          y2 + y3 + y5 + y6 > 8.472) := by
  intro y1 y2 y3 y4 y5 y6
  have h569 : mainEstimate_5691615370 :=
    h "5691615370" (by simp [mainNonlinearTerminalV11Ids_t11])
  unfold mainEstimate_5691615370 at h569
  simp only [ineqP38]
  rcases lt_or_ge y1 3.0 with h1l | h1l
  · exact Or.inl h1l
  rcases lt_or_ge 3.0 y1 with h1u | h1u
  · exact Or.inr (Or.inl h1u)
  rcases lt_or_ge y2 2 with h2l | h2l
  · exact Or.inr (Or.inr (Or.inl h2l))
  rcases lt_or_ge 2.52 y2 with h2u | h2u
  · exact Or.inr (Or.inr (Or.inr (Or.inl h2u)))
  rcases lt_or_ge y3 2 with h3l | h3l
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3l))))
  rcases lt_or_ge 2.52 y3 with h3u | h3u
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3u)))))
  rcases lt_or_ge y4 3.0 with h4l | h4l
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4l))))))
  rcases lt_or_ge 3.0 y4 with h4u | h4u
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4u)))))))
  rcases lt_or_ge y5 2 with h5l | h5l
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5l))))))))
  rcases lt_or_ge 2.52 y5 with h5u | h5u
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5u)))))))))
  rcases lt_or_ge y6 2 with h6l | h6l
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6l))))))))))
  rcases lt_or_ge 2.52 y6 with h6u | h6u
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6u)))))))))))
  have b1l : (3.0:ℝ) ≤ y1 := h1l
  have b1u : y1 ≤ (3.0:ℝ) := h1u
  have b2l : (2:ℝ) ≤ y2 := h2l
  have b2u : y2 ≤ (2.52:ℝ) := h2u
  have b3l : (2:ℝ) ≤ y3 := h3l
  have b3u : y3 ≤ (2.52:ℝ) := h3u
  have b4l : (3.0:ℝ) ≤ y4 := h4l
  have b4u : y4 ≤ (3.0:ℝ) := h4u
  have b5l : (2:ℝ) ≤ y5 := h5l
  have b5u : y5 ≤ (2.52:ℝ) := h5u
  have b6l : (2:ℝ) ≤ y6 := h6l
  have b6u : y6 ≤ (2.52:ℝ) := h6u
  -- registry 5691615370 under the WLOG ordering (its four extra strict
  -- ordering disjuncts `b < c`, `b < e`, `b < f`, `c < f` are ruled out).
  have hreg : ∀ a b c d e f : ℝ,
      (3.0:ℝ) ≤ a → a ≤ (3.0:ℝ) → (2:ℝ) ≤ b → b ≤ (2.52:ℝ) →
      (2:ℝ) ≤ c → c ≤ (2.52:ℝ) → (3.0:ℝ) ≤ d → d ≤ (3.0:ℝ) →
      (2:ℝ) ≤ e → e ≤ (2.52:ℝ) → (2:ℝ) ≤ f → f ≤ (2.52:ℝ) →
      c ≤ b → e ≤ b → f ≤ b → f ≤ c →
      deltaY a b c d e f < 0 ∨ b + c + e + f > (8.472:ℝ) := by
    intro a b c d e f ha1 ha2 hb1 hb2 hc1 hc2 hd1 hd2 he1 he2 hf1 hf2 hcb heb hfb hfc
    rcases h569 a b c d e f ha1 ha2 hb1 hb2 hc1 hc2 hd1 hd2 he1 he2 hf1 hf2 with
      hδ | hσ | h23 | h25 | h26 | h36
    · exact Or.inl hδ
    · exact Or.inr hσ
    · exfalso; linarith
    · exfalso; linarith
    · exfalso; linarith
    · exfalso; linarith
  -- lift the short conclusion into the full twelve-slot disjunction
  have ineq_expand : ∀ a b c d e f : ℝ,
      (deltaY a b c d e f < 0 ∨ b + c + e + f > (8.472:ℝ)) →
      (a < 3.0 ∨ 3.0 < a ∨ b < 2 ∨ 2.52 < b ∨ c < 2 ∨ 2.52 < c ∨
        d < 3.0 ∨ 3.0 < d ∨ e < 2 ∨ 2.52 < e ∨ f < 2 ∨ 2.52 < f ∨
        deltaY a b c d e f < 0 ∨ b + c + e + f > (8.472:ℝ)) := by
    intro a b c d e f h
    grind
  by_cases h32 : y3 ≤ y2
  · by_cases h52 : y5 ≤ y2
    · by_cases h62 : y6 ≤ y2
      · rcases le_total y6 y3 with h63 | h36
        · exact ineq_expand _ _ _ _ _ _ (hreg y1 y2 y3 y4 y5 y6 b1l b1u b2l b2u b3l b3u b4l b4u b5l b5u b6l b6u h32 h52 h62 h63)
        · have h := hreg y4 y2 y6 y1 y5 y3 b4l b4u b2l b2u b6l b6u b1l b1u b5l b5u b3l b3u h62 h52 h32 h36
          rw [← deltaY_diagSwap_p38, show y2 + y6 + y5 + y3 = y2 + y3 + y5 + y6 from by ring] at h
          exact ineq_expand _ _ _ _ _ _ h
      · have hy26 : y2 < y6 := not_le.mp h62
        have hy36 : y3 ≤ y6 := by linarith
        have hy56 : y5 ≤ y6 := by linarith
        have h := hreg y4 y6 y2 y1 y3 y5 b4l b4u b6l b6u b2l b2u b1l b1u b3l b3u b5l b5u hy26.le hy36 hy56 h52
        rw [← deltaY_quadRot_p38, show y6 + y2 + y3 + y5 = y2 + y3 + y5 + y6 from by ring] at h
        exact ineq_expand _ _ _ _ _ _ h
    · by_cases h62 : y6 ≤ y2
      · have hy25 : y2 < y5 := not_le.mp h52
        rcases le_total y6 y3 with h63 | h36
        · have hy35 : y3 ≤ y5 := by linarith
          have hy65 : y6 ≤ y5 := by linarith
          have h := hreg y4 y5 y3 y1 y2 y6 b4l b4u b5l b5u b3l b3u b1l b1u b2l b2u b6l b6u hy35 hy25.le hy65 h63
          rw [← deltaY_rotSqSwap_p38, show y5 + y3 + y2 + y6 = y2 + y3 + y5 + y6 from by ring] at h
          exact ineq_expand _ _ _ _ _ _ h
        · have hy65 : y6 ≤ y5 := by linarith
          have hy35 : y3 ≤ y5 := by linarith
          have h := hreg y1 y5 y6 y4 y2 y3 b1l b1u b5l b5u b6l b6u b4l b4u b2l b2u b3l b3u hy65 hy25.le hy35 h36
          rw [← deltaY_quadRotSq_p38, show y5 + y6 + y2 + y3 = y2 + y3 + y5 + y6 from by ring] at h
          exact ineq_expand _ _ _ _ _ _ h
      · have hy25 : y2 < y5 := not_le.mp h52
        have hy26 : y2 < y6 := not_le.mp h62
        by_cases h65 : y6 ≤ y5
        · rcases le_total y6 y3 with h63 | h36
          · have hy35 : y3 ≤ y5 := by linarith
            have h := hreg y4 y5 y3 y1 y2 y6 b4l b4u b5l b5u b3l b3u b1l b1u b2l b2u b6l b6u hy35 hy25.le h65 h63
            rw [← deltaY_rotSqSwap_p38, show y5 + y3 + y2 + y6 = y2 + y3 + y5 + y6 from by ring] at h
            exact ineq_expand _ _ _ _ _ _ h
          · have hy35 : y3 ≤ y5 := by linarith
            have h := hreg y1 y5 y6 y4 y2 y3 b1l b1u b5l b5u b6l b6u b4l b4u b2l b2u b3l b3u h65 hy25.le hy35 h36
            rw [← deltaY_quadRotSq_p38, show y5 + y6 + y2 + y3 = y2 + y3 + y5 + y6 from by ring] at h
            exact ineq_expand _ _ _ _ _ _ h
        · have hy56 : y5 < y6 := not_le.mp h65
          have hy36 : y3 ≤ y6 := by linarith
          have h := hreg y1 y6 y5 y4 y3 y2 b1l b1u b6l b6u b5l b5u b4l b4u b3l b3u b2l b2u hy56.le hy36 hy26.le hy25.le
          rw [← deltaY_rotSwap_p38, show y6 + y5 + y3 + y2 = y2 + y3 + y5 + y6 from by ring] at h
          exact ineq_expand _ _ _ _ _ _ h
  · by_cases h52 : y5 ≤ y2
    · by_cases h62 : y6 ≤ y2
      · have hy23 : y2 < y3 := not_le.mp h32
        have hy63 : y6 ≤ y3 := by linarith
        have hy53 : y5 ≤ y3 := by linarith
        have h := hreg y1 y3 y2 y4 y6 y5 b1l b1u b3l b3u b2l b2u b4l b4u b6l b6u b5l b5u hy23.le hy63 hy53 h52
        rw [← deltaY_sideSwap23_p38, show y3 + y2 + y6 + y5 = y2 + y3 + y5 + y6 from by ring] at h
        exact ineq_expand _ _ _ _ _ _ h
      · have hy23 : y2 < y3 := not_le.mp h32
        have hy26 : y2 < y6 := not_le.mp h62
        by_cases h36 : y3 ≤ y6
        · have hy56 : y5 ≤ y6 := by linarith
          have h := hreg y4 y6 y2 y1 y3 y5 b4l b4u b6l b6u b2l b2u b1l b1u b3l b3u b5l b5u hy26.le h36 hy56 h52
          rw [← deltaY_quadRot_p38, show y6 + y2 + y3 + y5 = y2 + y3 + y5 + y6 from by ring] at h
          exact ineq_expand _ _ _ _ _ _ h
        · have hy63 : y6 ≤ y3 := (not_le.mp h36).le
          have hy53 : y5 ≤ y3 := by linarith
          have h := hreg y1 y3 y2 y4 y6 y5 b1l b1u b3l b3u b2l b2u b4l b4u b6l b6u b5l b5u hy23.le hy63 hy53 h52
          rw [← deltaY_sideSwap23_p38, show y3 + y2 + y6 + y5 = y2 + y3 + y5 + y6 from by ring] at h
          exact ineq_expand _ _ _ _ _ _ h
    · by_cases h62 : y6 ≤ y2
      · have hy23 : y2 < y3 := not_le.mp h32
        have hy25 : y2 < y5 := not_le.mp h52
        by_cases h35 : y3 ≤ y5
        · have hy65 : y6 ≤ y5 := by linarith
          have hy63 : y6 ≤ y3 := by linarith
          have h := hreg y4 y5 y3 y1 y2 y6 b4l b4u b5l b5u b3l b3u b1l b1u b2l b2u b6l b6u h35 hy25.le hy65 hy63
          rw [← deltaY_rotSqSwap_p38, show y5 + y3 + y2 + y6 = y2 + y3 + y5 + y6 from by ring] at h
          exact ineq_expand _ _ _ _ _ _ h
        · have hy53 : y5 ≤ y3 := (not_le.mp h35).le
          have hy63 : y6 ≤ y3 := by linarith
          have h := hreg y4 y3 y5 y1 y6 y2 b4l b4u b3l b3u b5l b5u b1l b1u b6l b6u b2l b2u hy53 hy63 hy23.le hy25.le
          rw [← deltaY_quadRotCu_p38, show y3 + y5 + y6 + y2 = y2 + y3 + y5 + y6 from by ring] at h
          exact ineq_expand _ _ _ _ _ _ h
      · have hy23 : y2 < y3 := not_le.mp h32
        have hy25 : y2 < y5 := not_le.mp h52
        have hy26 : y2 < y6 := not_le.mp h62
        by_cases h53 : y5 ≤ y3
        · by_cases h63 : y6 ≤ y3
          · have h := hreg y4 y3 y5 y1 y6 y2 b4l b4u b3l b3u b5l b5u b1l b1u b6l b6u b2l b2u h53 h63 hy23.le hy25.le
            rw [← deltaY_quadRotCu_p38, show y3 + y5 + y6 + y2 = y2 + y3 + y5 + y6 from by ring] at h
            exact ineq_expand _ _ _ _ _ _ h
          · have hy36 : y3 < y6 := not_le.mp h63
            have hy56 : y5 ≤ y6 := by linarith
            have h := hreg y1 y6 y5 y4 y3 y2 b1l b1u b6l b6u b5l b5u b4l b4u b3l b3u b2l b2u hy56 hy36.le hy26.le hy25.le
            rw [← deltaY_rotSwap_p38, show y6 + y5 + y3 + y2 = y2 + y3 + y5 + y6 from by ring] at h
            exact ineq_expand _ _ _ _ _ _ h
        · have hy35 : y3 < y5 := not_le.mp h53
          by_cases h65 : y6 ≤ y5
          · rcases le_total y6 y3 with h63 | h36
            · have h := hreg y4 y5 y3 y1 y2 y6 b4l b4u b5l b5u b3l b3u b1l b1u b2l b2u b6l b6u hy35.le hy25.le h65 h63
              rw [← deltaY_rotSqSwap_p38, show y5 + y3 + y2 + y6 = y2 + y3 + y5 + y6 from by ring] at h
              exact ineq_expand _ _ _ _ _ _ h
            · have h := hreg y1 y5 y6 y4 y2 y3 b1l b1u b5l b5u b6l b6u b4l b4u b2l b2u b3l b3u h65 hy25.le hy35.le h36
              rw [← deltaY_quadRotSq_p38, show y5 + y6 + y2 + y3 = y2 + y3 + y5 + y6 from by ring] at h
              exact ineq_expand _ _ _ _ _ _ h
          · have hy56 : y5 < y6 := not_le.mp h65
            have hy36 : y3 ≤ y6 := by linarith
            have h := hreg y1 y6 y5 y4 y3 y2 b1l b1u b6l b6u b5l b5u b4l b4u b3l b3u b2l b2u hy56.le hy36 hy26.le hy25.le
            rw [← deltaY_rotSwap_p38, show y6 + y5 + y3 + y2 = y2 + y3 + y5 + y6 from by ring] at h
            exact ineq_expand _ _ _ _ _ _ h

/-- Helper (proved here 2026-09-28): the 4-element index set sum expanded
over `{0, 1, 2, 3}` (generic form of `setSum4_p38`). -/
private theorem setSum_lt4_p38 (f : ℕ → ℝ) :
    setSum {i | i < 4} f = f 0 + f 1 + f 2 + f 3 + 0 := by
  have hsub : {i | i < 4} ⊆ {0, 1, 2, 3} := by
    intro x hx
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    rcases x with _ | _ | _ | _ | x <;> simp_all <;> omega
  have hfin : ({i | i < 4} : Set ℕ).Finite :=
    Set.Finite.subset (Set.toFinite ({0, 1, 2, 3} : Set ℕ)) hsub
  rw [setSumDifpos_p38 f hfin]
  have hfinsub : hfin.toFinset ⊆ ({0, 1, 2, 3} : Finset ℕ) := by
    intro x hx
    rw [Set.Finite.mem_toFinset] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases x with _ | _ | _ | _ | x <;> simp_all <;> omega
  have h0 : ∀ x ∈ ({0, 1, 2, 3} : Finset ℕ), x ∉ hfin.toFinset →
      (if x ∈ ({i | i < 4} : Set ℕ) then f x else 0) = 0 := by
    intro x _ hx
    exact if_neg (fun hm => hx ((Set.Finite.mem_toFinset hfin).mpr hm))
  have key : ∑ w ∈ hfin.toFinset, f w =
      ∑ w ∈ hfin.toFinset, (if w ∈ ({i | i < 4} : Set ℕ) then f w else 0) := by
    apply Finset.sum_congr rfl
    intro w hw
    rw [Set.Finite.mem_toFinset] at hw
    exact (if_pos hw).symm
  rw [key, Finset.sum_subset hfinsub h0]
  simp [Set.mem_setOf_eq]
  ring

/-- HOL `terminal_quad_lemma` (terminal.hl:2834). DISCHARGED 2026-09-28: the
`k = 4` BB transfer expands `taustar_v39` (`dsv_J_empty` gives `dsv = d`),
reindexes `tau_fun` over one period via `tau_fun_azim` + `setSum_lt4_p38`,
and reads off `h2` (the `a`-positivity gives the cycle injectivity). -/
theorem terminal_quad_lemma (d : ℝ) (a b : ℕ → ℕ → ℝ)
    (h : ∀ i j : ℕ, i < 4 ∧ j < 4 ∧ i ≠ j → 0 < a i j)
    (h2 : ∀ vv : ℕ → V3, Set.range vv ⊆ ballAnnulus → Periodic vv 4 →
      (∀ i j : ℕ, a i j ≤ dist (vv i) (vv j) ∧ dist (vv i) (vv j) ≤ b i j) →
      ConvexLocalFan (Set.range vv)
        (Set.range fun i => {vv i, vv (i + 1)})
        (Set.range fun i => (vv i, vv (i + 1))) →
        d ≤ (rhoFun ‖vv 0‖ * azim 0 (vv 0) (vv 1) (vv 3) +
          rhoFun ‖vv 1‖ * azim 0 (vv 1) (vv 2) (vv 4) +
          rhoFun ‖vv 2‖ * azim 0 (vv 2) (vv 3) (vv 5) +
          rhoFun ‖vv 3‖ * azim 0 (vv 3) (vv 4) (vv 6) + 0) -
          (Real.pi + sol0) * (4 - 2))
    (vv : ℕ → V3) (hbb : BBsV39 (mkUnadornedV39 4 d a b) vv) :
    0 ≤ taustarV39 (mkUnadornedV39 4 d a b) vv := by
  obtain ⟨hrange, hper, hdij, hfan⟩ := hbb
  simp only [mkUnadornedV39] at hper hdij hfan
  have hfan' : ConvexLocalFan (Set.range vv)
      (Set.range fun i => {vv i, vv (i + 1)})
      (Set.range fun i => (vv i, vv (i + 1))) := by
    rcases hfan with hle | h
    · exact absurd hle (by norm_num)
    · exact h
  have hinj' : ∀ i j : ℕ, i < 4 ∧ j < 4 ∧ vv i = vv j → i = j := by
    intro i j hijk
    by_contra hne
    have hd0 : a i j ≤ dist (vv i) (vv j) := (hdij i j).1
    rw [hijk.2.2, dist_self] at hd0
    linarith [h i j ⟨hijk.1, hijk.2.1, hne⟩]
  show 0 ≤ tauFun (Set.range vv) (Set.range fun i => {vv i, vv (i + 1)})
      (Set.range fun i => (vv i, vv (i + 1))) - dsvV39 (mkUnadornedV39 4 d a b) vv
  rw [dsv_J_empty _ vv rfl]
  simp only [mkUnadornedV39]
  rw [tau_fun_azim vv 4 hper (by norm_num) hinj', setSum_lt4_p38]
  norm_num
  linarith [h2 vv hrange hper hdij hfan']

/-! ## Section G: the x-space residual kit and the 4680581274 bank
(terminal.hl:3069-3950) -/

/-- HOL `sol0_const1` (nonlinear_lemma.hl:232): `π * const1 = sol0` —
via the in-file regular-tetrahedron identity `p38_const1_eq`. -/
private theorem taugen_pi_mul_const1 : Real.pi * const1 = sol0 := by
  have hc : const1 = sol0 / Real.pi := p38_const1_eq
  rw [hc, mul_comm, div_mul_cancel₀ _ Real.pi_ne_zero]

/-- HOL `dih_x_dih_x_div_sqrtdelta_{pos,neg}branch` (merge_ineq.hl:920/963)
merged over the sign of `delta_x4`, extended to the `delta_x = 0` corner
(the `atn2_0` branch of pent_hex.hl:136). -/
private theorem taugen_dih_bridge (x1 x2 x3 x4 x5 x6 : ℝ)
    (h1 : 0 < x1) (hd : 0 ≤ deltaX x1 x2 x3 x4 x5 x6)
    (hd4 : deltaX4 x1 x2 x3 x4 x5 x6 ≠ 0) :
    dihXf x1 x2 x3 x4 x5 x6
      = (if deltaX4 x1 x2 x3 x4 x5 x6 < 0 then Real.pi else 0)
        + Real.sqrt (deltaX x1 x2 x3 x4 x5 x6) * dihXDivSqrtdeltaPosbranch_t11 x1 x2 x3 x4 x5 x6 := by
  rcases eq_or_lt_of_le hd with hdz | hdp
  · rw [← hdz, Real.sqrt_zero, zero_mul, add_zero]
    unfold dihXf
    rw [← hdz, show (4 * x1 * (0:ℝ)) = 0 by ring, Real.sqrt_zero]
    unfold atn2
    by_cases hm : deltaX4 x1 x2 x3 x4 x5 x6 < 0
    · rw [if_neg (not_lt_of_ge (abs_nonneg _)), if_pos (by linarith),
        zero_div, Real.arctan_zero, if_pos hm]
      ring
    · rw [if_neg (not_lt_of_ge (abs_nonneg _)), if_neg (by linarith),
        if_pos (by
          have hm2 : 0 < deltaX4 x1 x2 x3 x4 x5 x6 :=
            lt_of_le_of_ne (le_of_not_gt hm) (Ne.symm hd4)
          linarith),
        zero_div, Real.arctan_zero, if_neg hm]
      ring
  · have harg : 0 < 4 * x1 * deltaX x1 x2 x3 x4 x5 x6 / deltaX4 x1 x2 x3 x4 x5 x6 ^ 2 :=
      div_pos (by positivity) (sq_pos_of_ne_zero hd4)
    have hP : 0 < Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) :=
      Real.sqrt_pos.mpr (by positivity)
    have hPne : Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) ≠ 0 := ne_of_gt hP
    have hPmul : Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)
        = Real.sqrt (4 * x1) * Real.sqrt (deltaX x1 x2 x3 x4 x5 x6) :=
      Real.sqrt_mul (by positivity : (0:ℝ) ≤ 4 * x1) _
    have hmtn : matan_t11 (4 * x1 * deltaX x1 x2 x3 x4 x5 x6 / deltaX4 x1 x2 x3 x4 x5 x6 ^ 2)
        = Real.arctan (Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) / |deltaX4 x1 x2 x3 x4 x5 x6|)
          / (Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) / |deltaX4 x1 x2 x3 x4 x5 x6|) := by
      have e : Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6 / deltaX4 x1 x2 x3 x4 x5 x6 ^ 2)
          = Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) / |deltaX4 x1 x2 x3 x4 x5 x6| := by
        rw [Real.sqrt_div (by positivity : (0:ℝ) ≤ 4 * x1 * deltaX x1 x2 x3 x4 x5 x6) _,
          show deltaX4 x1 x2 x3 x4 x5 x6 ^ 2 = |deltaX4 x1 x2 x3 x4 x5 x6| ^ 2 by rw [sq_abs],
          Real.sqrt_sq (abs_nonneg _)]
      unfold matan_t11
      rw [if_neg (ne_of_gt harg), if_pos harg, e]
    have hA : Real.sqrt (4 * x1) * Real.sqrt (deltaX x1 x2 x3 x4 x5 x6) ≠ 0 :=
      mul_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))
        (ne_of_gt (Real.sqrt_pos.mpr hdp))
    have hmabs : |deltaX4 x1 x2 x3 x4 x5 x6| ≠ 0 := abs_ne_zero.mpr hd4
    have hR : Real.sqrt (deltaX x1 x2 x3 x4 x5 x6) * dihXDivSqrtdeltaPosbranch_t11 x1 x2 x3 x4 x5 x6
        = Real.arctan (Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) / deltaX4 x1 x2 x3 x4 x5 x6) := by
      unfold dihXDivSqrtdeltaPosbranch_t11
      dsimp only
      rw [hmtn, hPmul]
      by_cases hm2 : deltaX4 x1 x2 x3 x4 x5 x6 < 0
      · rw [abs_of_neg hm2, div_neg, Real.arctan_neg]
        field_simp
      · rw [abs_of_nonneg (le_of_not_gt hm2)]
        field_simp
    by_cases hm : deltaX4 x1 x2 x3 x4 x5 x6 < 0
    · rw [if_pos hm, hR]
      have hL : dihXf x1 x2 x3 x4 x5 x6
          = Real.pi + Real.arctan (Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)
            / deltaX4 x1 x2 x3 x4 x5 x6) := by
        unfold dihXf
        unfold atn2
        by_cases hb : |(-deltaX4 x1 x2 x3 x4 x5 x6 : ℝ)|
            < Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)
        · rw [if_pos hb]
          have hupos : 0 < (-deltaX4 x1 x2 x3 x4 x5 x6)
              / Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) :=
            div_pos (by linarith) hP
          have hkey := Real.arctan_inv_of_pos hupos
          have hinv : ((-deltaX4 x1 x2 x3 x4 x5 x6)
              / Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6))⁻¹
              = -(Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)
                / deltaX4 x1 x2 x3 x4 x5 x6) := by
            rw [inv_div, div_neg]
          rw [hinv] at hkey
          have hneg := Real.arctan_neg (Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)
            / deltaX4 x1 x2 x3 x4 x5 x6)
          linarith
        · rw [if_neg hb, if_pos (by linarith)]
          rw [div_neg, Real.arctan_neg]
          ring
      rw [hL]
    · rw [if_neg hm, zero_add, hR]
      have hmp : 0 < deltaX4 x1 x2 x3 x4 x5 x6 := lt_of_le_of_ne (le_of_not_gt hm) (Ne.symm hd4)
      have hL : dihXf x1 x2 x3 x4 x5 x6
          = Real.arctan (Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)
            / deltaX4 x1 x2 x3 x4 x5 x6) := by
        unfold dihXf
        unfold atn2
        by_cases hb : |(-deltaX4 x1 x2 x3 x4 x5 x6 : ℝ)|
            < Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)
        · rw [if_pos hb]
          have hmpos : 0 < deltaX4 x1 x2 x3 x4 x5 x6
              / Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) :=
            div_pos hmp hP
          have hkey := Real.arctan_inv_of_pos hmpos
          have hinv : (deltaX4 x1 x2 x3 x4 x5 x6
              / Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6))⁻¹
              = Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)
                / deltaX4 x1 x2 x3 x4 x5 x6 := by
            rw [inv_div]
          rw [hinv] at hkey
          have e1 : Real.arctan (-deltaX4 x1 x2 x3 x4 x5 x6
              / Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6))
              = -Real.arctan (deltaX4 x1 x2 x3 x4 x5 x6
                / Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)) := by
            rw [← Real.arctan_neg]; congr 1; ring
          rw [e1]
          linarith
        · rw [if_neg hb, if_neg (by linarith), if_pos (by linarith)]
          rw [div_neg, Real.arctan_neg]
          ring
      rw [hL]

/-- HOL `tau_x_tau_residual_x_general` (terminal.hl:3069). DISCHARGED
2026-11-14 (lane taugen-w1): the pos/negbranch bridges of merge_ineq.hl:920/963
merged as `taugen_dih_bridge` (sign of `delta_x4` + the `delta_x = 0` corner)
over the realified `taumXP38`/`tauResidualXP38` aliases; endgame
`π * const1 = sol0` (nonlinear_lemma.hl:232, via `p38_const1_eq`). -/
theorem tau_x_tau_residual_x_general (x1 x2 x3 x4 x5 x6 : ℝ)
    (h1 : 4 ≤ x1) (h2 : Real.sqrt x1 ≤ 2 * h0) (h3 : 0 < x1) (h4 : 0 < x2)
    (h5 : 0 < x3) (h6 : 0 < x4) (h7 : 0 < x5) (h8 : 0 < x6)
    (h9 : deltaX4 x1 x2 x3 x4 x5 x6 < 0)
    (h10 : 0 < deltaX4 x2 x3 x1 x5 x6 x4)
    (h11 : 0 < deltaX4 x3 x1 x2 x6 x4 x5)
    (h12 : 0 ≤ deltaX x1 x2 x3 x4 x5 x6) :
    taumXP38 x1 x2 x3 x4 x5 x6 =
      Real.sqrt (deltaX x1 x2 x3 x4 x5 x6) * tauResidualXP38 x1 x2 x3 x4 x5 x6 +
        flatTermXP38 x1 := by
  have hs1 : Real.sqrt x1 * Real.sqrt x1 = x1 := Real.mul_self_sqrt (le_of_lt h3)
  have hs2 : Real.sqrt x2 * Real.sqrt x2 = x2 := Real.mul_self_sqrt (le_of_lt h4)
  have hs3 : Real.sqrt x3 * Real.sqrt x3 = x3 := Real.mul_self_sqrt (le_of_lt h5)
  have hs4 : Real.sqrt x4 * Real.sqrt x4 = x4 := Real.mul_self_sqrt (le_of_lt h6)
  have hs5 : Real.sqrt x5 * Real.sqrt x5 = x5 := Real.mul_self_sqrt (le_of_lt h7)
  have hs6 : Real.sqrt x6 * Real.sqrt x6 = x6 := Real.mul_self_sqrt (le_of_lt h8)
  have hcy2 : deltaX x2 x3 x1 x5 x6 x4 = deltaX x1 x2 x3 x4 x5 x6 := by
    simp only [deltaX]; ring
  have hcy3 : deltaX x3 x1 x2 x6 x4 x5 = deltaX x1 x2 x3 x4 x5 x6 := by
    simp only [deltaX]; ring
  have hb1 := taugen_dih_bridge x1 x2 x3 x4 x5 x6 h3 h12 (ne_of_lt h9)
  have hb2 := taugen_dih_bridge x2 x3 x1 x5 x6 x4 h4 (by rw [hcy2]; exact h12)
    (Ne.symm (ne_of_lt h10))
  have hb3 := taugen_dih_bridge x3 x1 x2 x6 x4 x5 h5 (by rw [hcy3]; exact h12)
    (Ne.symm (ne_of_lt h11))
  have hd1 : dihY (Real.sqrt x1) (Real.sqrt x2) (Real.sqrt x3) (Real.sqrt x4)
        (Real.sqrt x5) (Real.sqrt x6)
      = (if deltaX4 x1 x2 x3 x4 x5 x6 < 0 then Real.pi else 0)
        + Real.sqrt (deltaX x1 x2 x3 x4 x5 x6)
          * dihXDivSqrtdeltaPosbranch_t11 x1 x2 x3 x4 x5 x6 := by
    unfold dihY; rw [hs1, hs2, hs3, hs4, hs5, hs6]; exact hb1
  have hd2 : dihY (Real.sqrt x2) (Real.sqrt x3) (Real.sqrt x1) (Real.sqrt x5)
        (Real.sqrt x6) (Real.sqrt x4)
      = (if deltaX4 x2 x3 x1 x5 x6 x4 < 0 then Real.pi else 0)
        + Real.sqrt (deltaX x2 x3 x1 x5 x6 x4)
          * dihXDivSqrtdeltaPosbranch_t11 x2 x3 x1 x5 x6 x4 := by
    unfold dihY; rw [hs2, hs3, hs1, hs5, hs6, hs4]; exact hb2
  have hd3 : dihY (Real.sqrt x3) (Real.sqrt x1) (Real.sqrt x2) (Real.sqrt x6)
        (Real.sqrt x4) (Real.sqrt x5)
      = (if deltaX4 x3 x1 x2 x6 x4 x5 < 0 then Real.pi else 0)
        + Real.sqrt (deltaX x3 x1 x2 x6 x4 x5)
          * dihXDivSqrtdeltaPosbranch_t11 x3 x1 x2 x6 x4 x5 := by
    unfold dihY; rw [hs3, hs1, hs2, hs6, hs4, hs5]; exact hb3
  have hend : Real.pi * rhoICD_t11 (Real.sqrt x1) - (1 + const1) * Real.pi
      = flatTermXP38 x1 := by
    have hr1 : rhoICD_t11 (Real.sqrt x1)
        = 1 + const1 * (Real.sqrt x1 - 2) / (2 * h0 - 2) := by
      unfold rhoICD_t11 ly
      rw [show (2.52 - 2 : ℝ) = 2 * h0 - 2 by norm_num [h0]]
      ring
    have hc : Real.pi * const1 = sol0 := taugen_pi_mul_const1
    have h252 : (2 * h0 : ℝ) = 2.52 := by norm_num [h0]
    have h052 : (2 * h0 - 2 : ℝ) = 0.52 := by norm_num [h0]
    rw [hr1]
    unfold flatTermXP38 flatTermX_t11 flatTerm_t11
    rw [h052, h252, eq_div_iff (by norm_num : (0.52:ℝ) ≠ 0)]
    have e : Real.pi * (1 + const1 * (Real.sqrt x1 - 2) / 0.52)
        - (1 + const1) * Real.pi
        = Real.pi * const1 * ((Real.sqrt x1 - 2.52) / 0.52) := by
      field_simp; ring
    rw [e, hc, mul_assoc, div_mul_cancel₀ _ (by norm_num : (0.52:ℝ) ≠ 0)]
  have ht : taumXP38 x1 x2 x3 x4 x5 x6
      = Real.sqrt (deltaX x1 x2 x3 x4 x5 x6) * tauResidualXP38 x1 x2 x3 x4 x5 x6
        + (Real.pi * rhoICD_t11 (Real.sqrt x1) - (1 + const1) * Real.pi) := by
    unfold taumXP38 taumX_t11 tauResidualXP38 tauResidualX_t11 rhazim_t11
      rhazim2_t11 rhazimXDivSqrtdeltaPosbranch_t11
    simp only [node2Y_t11, rotate2_t11, rotate3_t11]
    unfold rhazim_t11
    rw [hd1, hd2, hd3, if_pos h9,
      if_neg (show ¬deltaX4 x2 x3 x1 x5 x6 x4 < 0 by linarith),
      if_neg (show ¬deltaX4 x3 x1 x2 x6 x4 x5 < 0 by linarith), hcy2, hcy3]
    ring
  rw [ht, hend]


/-- HOL `OWZLKVY4` (terminal.hl:3149). -/
theorem OWZLKVY4 (h : main_nonlinear_terminal_v11) :
    ∀ y1 y2 y3 y4 y5 y6 : ℝ,
      2 ≤ y1 ∧ y1 ≤ 2 * h0 ∧ 2 ≤ y2 ∧ y2 ≤ 2 * h0 ∧ 2 ≤ y3 ∧ y3 ≤ 2 * h0 ∧
      cstab ≤ y4 ∧ y4 ≤ 3.915 ∧ y5 = 2 ∧ y6 = 2 ∧
      0 ≤ deltaY y1 y2 y3 y4 y5 y6 →
      taudP38 y1 y2 y3 y4 y5 y6 ≤ taum y1 y2 y3 y4 y5 y6 := by
  sorry -- DISCHARGES: main_nonlinear_terminal_v11 + LP

/-- HOL `muR_alt` (terminal.hl:3436): `rfl` by the `muRP38` definition. -/
theorem muR_alt (y1 y2 y3 y4 y5 y6 y7 y8 y9 : ℝ) :
    muRP38 y1 y2 y3 y4 y5 y6 y7 y8 y9 =
      cayleyRP38 (y6 * y6) (y5 * y5) (y1 * y1) (y7 * y7) (y4 * y4) (y2 * y2)
        (y8 * y8) (y3 * y3) (y9 * y9) :=
  rfl

/-- HOL `quad_cross_diag2_x_cayleyR` (terminal.hl:3450): `rfl` by the
`quadCrossDiag2XP38` definition (the `0 ≤ x` hypotheses are unused). -/
theorem quad_cross_diag2_x_cayleyR (x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ)
    (_ : 0 ≤ x1) (_ : 0 ≤ x2) (_ : 0 ≤ x3) (_ : 0 ≤ x4) (_ : 0 ≤ x5) (_ : 0 ≤ x6)
    (_ : 0 ≤ x7) (_ : 0 ≤ x8) (_ : 0 ≤ x9) :
    quadCrossDiag2XP38 x1 x2 x3 x4 x5 x6 x7 x8 x9 =
      Real.sqrt (quadraticRootPlus
        (abcOfQuadraticP38 (cayleyRP38 x3 x2 x1 x7 x4 x5 x8 x6 x9)).1
        (abcOfQuadraticP38 (cayleyRP38 x3 x2 x1 x7 x4 x5 x8 x6 x9)).2.1
        (abcOfQuadraticP38 (cayleyRP38 x3 x2 x1 x7 x4 x5 x8 x6 x9)).2.2) :=
  rfl

/-- HOL `quadratic_root_upper_bound` (terminal.hl:3471). -/
theorem quadratic_root_upper_bound (a b c e x : ℝ) (ha : 0 < a)
    (hb : 0 < 2 * a * e + b) (hc : 0 < a * e ^ 2 + b * e + c)
    (h : a * x ^ 2 + b * x + c = 0) : x < e := by
  by_contra hge
  push_neg at hge
  have hsub : (x - e) * (a * (x + e) + b) = -(a * e ^ 2 + b * e + c) := by
    linear_combination h
  have hpos2 : 0 ≤ a * (x - e) := mul_nonneg ha.le (sub_nonneg.mpr hge)
  have hfact : 0 < a * (x + e) + b := by
    have hkey : a * (x + e) + b = (2 * a * e + b) + a * (x - e) := by ring
    rw [hkey]
    linarith
  have hnonneg : 0 ≤ (x - e) * (a * (x + e) + b) :=
    mul_nonneg (sub_nonneg.mpr hge) hfact.le
  linarith

/-- HOL `quadratic_square_root_upper_bound` (terminal.hl:3496). -/
theorem quadratic_square_root_upper_bound (a b c e : ℝ) (ha : 0 < a)
    (hb : 0 < 2 * a * e + b) (hc : 0 < a * e ^ 2 + b * e + c)
    (hd : 0 ≤ b ^ 2 - 4 * a * c) (hbn : b ≤ 0) (he : 0 ≤ e) :
    Real.sqrt (quadraticRootPlus a b c) < Real.sqrt e := by
  have hexp : (b + 2 * a * e) ^ 2 - (b ^ 2 - 4 * a * c) =
      4 * a * (a * e ^ 2 + b * e + c) := by ring
  have hm : (0 : ℝ) < a * (a * e ^ 2 + b * e + c) := by nlinarith [ha, hc]
  have hsq2 : b ^ 2 - 4 * a * c < (b + 2 * a * e) ^ 2 := by linarith [hexp, hm]
  have hsq3 : Real.sqrt ((b + 2 * a * e) ^ 2) = b + 2 * a * e :=
    Real.sqrt_sq (show (0 : ℝ) ≤ b + 2 * a * e by linarith)
  have hs : Real.sqrt (b ^ 2 - 4 * a * c) < b + 2 * a * e := by
    have h2 : Real.sqrt (b ^ 2 - 4 * a * c) < Real.sqrt ((b + 2 * a * e) ^ 2) :=
      Real.sqrt_lt_sqrt hd hsq2
    rwa [hsq3] at h2
  have hqrp : 0 ≤ quadraticRootPlus a b c := by
    rw [quadraticRootPlus]
    have hsq0 : 0 ≤ Real.sqrt (b ^ 2 - 4 * a * c) := Real.sqrt_nonneg _
    have h2a : (0 : ℝ) ≤ 2 * a := by linarith
    exact div_nonneg (by linarith [hbn, hsq0]) h2a
  have hlt2 : quadraticRootPlus a b c < e := by
    rw [quadraticRootPlus]
    have h2a : (0 : ℝ) < 2 * a := by linarith
    have h3 : -b + Real.sqrt (b ^ 2 - 4 * a * c) < e * (2 * a) := by linarith
    exact (div_lt_iff₀ h2a).mpr h3
  exact Real.sqrt_lt_sqrt hqrp hlt2

/-- HOL `abc_of_quadratic_cayleyR` (terminal.hl:3518). -/
theorem abc_of_quadratic_cayleyR (x12 x13 x14 x15 x23 x24 x25 x34 x35 : ℝ) :
    abcOfQuadraticP38 (cayleyRP38 x12 x13 x14 x15 x23 x24 x25 x34 x35) =
      (upsX x12 x13 x23,
        cayleytrP38 x12 x13 x14 x15 x23 x24 x25 x34 x35 0,
        cayleyRP38 x12 x13 x14 x15 x23 x24 x25 x34 x35 0) := by
  sorry -- DISCHARGES: cayleyR coefficients (the a-conic = ups_x identity)

/-- HOL `cayleyR_disc` (terminal.hl:3535). -/
theorem cayleyR_disc (x12 x13 x14 x15 x23 x24 x25 x34 x35 : ℝ) :
    (abcOfQuadraticP38 (cayleyRP38 x12 x13 x14 x15 x23 x24 x25 x34 x35)).2.1 ^ 2 -
      4 * (abcOfQuadraticP38 (cayleyRP38 x12 x13 x14 x15 x23 x24 x25 x34 x35)).1 *
        (abcOfQuadraticP38 (cayleyRP38 x12 x13 x14 x15 x23 x24 x25 x34 x35)).2.2 =
      16 * deltaP x12 x13 x14 x23 x24 x34 * deltaP x12 x13 x15 x23 x25 x35 := by
  sorry -- DISCHARGES: the cayleyR discriminant identity

set_option linter.constructorNameAsVariable false in
/-- HOL `quad_cross_diag2_x_bound` (terminal.hl:3551). -/
theorem quad_cross_diag2_x_bound (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : ℝ)
    (_ : 0 ≤ x1) (_ : 0 ≤ x2) (_ : 0 ≤ x3) (_ : 0 ≤ x4) (_ : 0 ≤ x5) (_ : 0 ≤ x6)
    (_ : 0 ≤ x7) (_ : 0 ≤ x8) (_ : 0 ≤ x9) (_ : 0 ≤ x10)
    (hups : 0 < upsX x2 x3 x4)
    (hd1 : 0 ≤ deltaX x1 x2 x3 x4 x5 x6)
    (hd2 : 0 ≤ deltaX x7 x2 x3 x4 x8 x9)
    (hlin : 0 < 2 * upsX x2 x3 x4 * x10 +
      cayleytrP38 x3 x2 x1 x7 x4 x5 x8 x6 x9 0)
    (hcay : 0 < cayleyRP38 x3 x2 x1 x7 x4 x5 x8 x6 x9 x10)
    (htr : cayleytrP38 x3 x2 x1 x7 x4 x5 x8 x6 x9 0 ≤ 0) :
    quadCrossDiag2XP38 x1 x2 x3 x4 x5 x6 x7 x8 x9 < Real.sqrt x10 := by
  sorry -- DISCHARGES: quadratic_root_upper_bound over the cross Cayley

/-- HOL `sq_imp_nn` (terminal.hl:3592). -/
theorem sq_imp_nn (c x : ℝ) (h : c ^ 2 ≤ x) : 0 ≤ x :=
  le_trans (sq_nonneg c) h

/-- HOL `LEMMA_4680581274_delta_issue_ups` (terminal.hl:3604). DISCHARGED
2026-09-28: the first disjunct alone settles it — on the box
`x2, x3 ∈ [4, 6.3504]`, `x4 ∈ [9.0601, 10.023556]` one has
`upsX x2 x3 x4 = 4·x2·x3 − (x4 − x2 − x3)² ≥ 64 − 3.7² > 0`; every
out-of-box alternative closes its own `ineqP38` disjunct. -/
theorem LEMMA_4680581274_delta_issue_ups (x1 x2 x3 x4 x5 x6 : ℝ) :
    ineqP38 [(4.0, x1, 2.0 * 1.26 * 2.0 * 1.26), (4.0, x2, 2.0 * 1.26 * 2.0 * 1.26),
      (4.0, x3, 2.0 * 1.26 * 2.0 * 1.26), (3.01 * 3.01, x4, 3.166 * 3.166),
      (4.0, x5, 4.0), (4.0, x6, 4.0)]
      (0 < upsX x2 x3 x4 ∨
        10 + deltaX x1 x2 x3 x4 x5 x6 * -1 < 0 ∨
        deltaX4 x1 x2 x3 x4 x5 x6 * -1 < 0) := by
  have hnum1 : (2.0 * 1.26 * 2.0 * 1.26 : ℝ) = 6.3504 := by norm_num
  have hnum2 : (3.01 * 3.01 : ℝ) = 9.0601 := by norm_num
  have hnum3 : (3.166 * 3.166 : ℝ) = 10.023556 := by norm_num
  rw [hnum1, hnum2, hnum3]
  rcases lt_or_ge x1 4.0 with c | c
  · exact Or.inl c
  rcases lt_or_ge 6.3504 x1 with c | c
  · exact Or.inr (Or.inl c)
  rcases lt_or_ge x2 4.0 with h2lo | h2lo
  · exact Or.inr (Or.inr (Or.inl h2lo))
  rcases lt_or_ge 6.3504 x2 with h2hi | h2hi
  · exact Or.inr (Or.inr (Or.inr (Or.inl h2hi)))
  rcases lt_or_ge x3 4.0 with h3lo | h3lo
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3lo))))
  rcases lt_or_ge 6.3504 x3 with h3hi | h3hi
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3hi)))))
  rcases lt_or_ge x4 9.0601 with c | c
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl c))))))
  rcases lt_or_ge 10.023556 x4 with h4hi | h4hi
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4hi)))))))
  rcases lt_or_ge x5 4.0 with c | c
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl c))))))))
  rcases lt_or_ge 4.0 x5 with c | c
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl c)))))))))
  rcases lt_or_ge x6 4.0 with c | c
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl c))))))))))
  rcases lt_or_ge 4.0 x6 with c | c
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inl c)))))))))))
  -- all six coordinates lie in their boxes
  have hge : (4 : ℝ) * x2 * x3 ≥ 64 := by nlinarith
  have htsq : (x4 - x2 - x3) ^ 2 ≤ 3.7 ^ 2 := by
    have hp : (0 : ℝ) ≤ 3.7 + (x4 - x2 - x3) := by linarith
    have hq : (0 : ℝ) ≤ 3.7 - (x4 - x2 - x3) := by linarith
    have hprod : (3.7 + (x4 - x2 - x3)) * (3.7 - (x4 - x2 - x3)) ≥ 0 :=
      mul_nonneg hp hq
    have hexp : 3.7 ^ 2 - (x4 - x2 - x3) ^ 2 =
        (3.7 + (x4 - x2 - x3)) * (3.7 - (x4 - x2 - x3)) := by ring
    linarith
  have hups : 0 < upsX x2 x3 x4 := by
    have hring : upsX x2 x3 x4 = 4 * x2 * x3 - (x4 - x2 - x3) ^ 2 := by
      simp only [upsX]
      ring
    rw [hring]
    linarith
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inl hups))))))))))))

/-- HOL `quad_4680581274_delta_issue` (terminal.hl:3639; the leading
`// quad_nonlinear_v4 /` source-comment artifact is dropped, anchor kept). -/
theorem quad_4680581274_delta_issue (h : main_nonlinear_terminal_v11) :
    ∀ x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ,
      0 ≤ deltaX x1 x2 x3 x4 x5 x6 →
      0 ≤ deltaX x7 x2 x3 x4 x8 x9 →
      ineqP38 [(4.0, x1, 2.0 * 1.26 * 2.0 * 1.26),
        (4.0, x2, 2.0 * 1.26 * 2.0 * 1.26), (4.0, x3, 2.0 * 1.26 * 2.0 * 1.26),
        (3.01 * 3.01, x4, 3.166 * 3.166), (4.0, x5, 4.0), (4.0, x6, 4.0),
        (4.0, x7, 2.0 * 1.26 * 2.0 * 1.26), (4.0, x8, 4.0),
        (3.01 * 3.01, x9, 3.01 * 3.01)]
        (unit6P38 x1 x2 x3 x4 x5 x6 * 10 + deltaX x1 x2 x3 x4 x5 x6 * -1 < 0 ∨
          deltaX4 x1 x2 x3 x4 x5 x6 * -1 < 0 ∨
          quadCrossDiag2XP38 x1 x2 x3 x4 x5 x6 x7 x8 x9 +
            unit6P38 x1 x2 x3 x4 x5 x6 * -3.01 < 0) := by
  sorry -- DISCHARGES: main_nonlinear_terminal_v11 + LP

/-- HOL `quad_4680581274_a` (terminal.hl:3791; leading `//` artifact
dropped as above). -/
theorem quad_4680581274_a (h : main_nonlinear_terminal_v11) :
    ∀ x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ,
      ineqP38 [(4.0, x1, 2.0 * 1.26 * 2.0 * 1.26),
        (4.0, x2, 2.0 * 1.26 * 2.0 * 1.26), (4.0, x3, 2.0 * 1.26 * 2.0 * 1.26),
        (3.01 * 3.01, x4, 3.166 * 3.166), (4.0, x5, 4.0), (4.0, x6, 4.0),
        (4.0, x7, 2.0 * 1.26 * 2.0 * 1.26), (4.0, x8, 4.0),
        (3.01 * 3.01, x9, 3.01 * 3.01)]
        (unit6P38 x1 x2 x3 x4 x5 x6 * 0.513 +
            taumXP38 x1 x2 x3 x4 x5 x6 * -1 +
            taumXP38 x7 x2 x3 x4 x8 x9 * -1 < 0 ∨
          deltaX x1 x2 x3 x4 x5 x6 + unit6P38 x1 x2 x3 x4 x5 x6 * -10 < 0 ∨
          deltaX4 x1 x2 x3 x4 x5 x6 * -1 < 0 ∨
          quadCrossDiag2XP38 x1 x2 x3 x4 x5 x6 x7 x8 x9 +
            unit6P38 x1 x2 x3 x4 x5 x6 * -3.01 < 0) := by
  sorry -- DISCHARGES: main_nonlinear_terminal_v11 + LP

/-- HOL `quad_4680581274_y` (terminal.hl:3854; leading `//` artifact
dropped as above). -/
theorem quad_4680581274_y (h : main_nonlinear_terminal_v11) :
    ∀ y1 y2 y3 y4 y5 y6 y7 y8 y9 : ℝ,
      ineqP38 [(2.0, y1, 2 * h0), (2.0, y2, 2 * h0), (2.0, y3, 2 * h0),
        (3.01, y4, 3.166), (2.0, y5, 2), (2.0, y6, 2), (2.0, y7, 2 * h0),
        (2.0, y8, 2), (3.01, y9, 3.01)]
        (tauqP38 y1 y2 y3 y4 y5 y6 y7 y8 y9 > 0.513 ∨
          deltaY y1 y2 y3 y4 y5 y6 < 10 ∨
          delta4Y y1 y2 y3 y4 y5 y6 > 0 ∨
          enclosedP38 y1 y5 y6 y4 y2 y3 y7 y8 y9 < 3.01) := by
  sorry -- DISCHARGES: main_nonlinear_terminal_v11 + LP

/-- HOL `taum_x_sym` (terminal.hl:3752): the x1/x2/x3-slot symmetry of
`taum_x` (route = `dih_y_sym`, via the in-file helper `dihY_swap23_p38`;
the DEF-FIX alias `taumXP38` unfolds to the `_t11` kit). -/
theorem taum_x_sym (x1 x2 x3 x4 x5 x6 : ℝ) :
    taumXP38 x1 x3 x2 x4 x6 x5 = taumXP38 x1 x2 x3 x4 x5 x6 := by
  unfold taumXP38 taumX_t11 rhazim2_t11 rotate3_t11 node2Y_t11 rhazim_t11
  have hs1 : dihY (Real.sqrt x1) (Real.sqrt x3) (Real.sqrt x2)
      (Real.sqrt x4) (Real.sqrt x6) (Real.sqrt x5) =
    dihY (Real.sqrt x1) (Real.sqrt x2) (Real.sqrt x3) (Real.sqrt x4)
      (Real.sqrt x5) (Real.sqrt x6) :=
    (dihY_swap23_p38 (Real.sqrt x1) (Real.sqrt x2) (Real.sqrt x3)
      (Real.sqrt x4) (Real.sqrt x5) (Real.sqrt x6)).symm
  have hs2 : dihY (Real.sqrt x3) (Real.sqrt x2) (Real.sqrt x1)
      (Real.sqrt x6) (Real.sqrt x5) (Real.sqrt x4) =
    dihY (Real.sqrt x3) (Real.sqrt x1) (Real.sqrt x2) (Real.sqrt x6)
      (Real.sqrt x4) (Real.sqrt x5) :=
    (dihY_swap23_p38 (Real.sqrt x3) (Real.sqrt x1) (Real.sqrt x2)
      (Real.sqrt x6) (Real.sqrt x4) (Real.sqrt x5)).symm
  have hs3 : dihY (Real.sqrt x2) (Real.sqrt x1) (Real.sqrt x3)
      (Real.sqrt x5) (Real.sqrt x4) (Real.sqrt x6) =
    dihY (Real.sqrt x2) (Real.sqrt x3) (Real.sqrt x1) (Real.sqrt x5)
      (Real.sqrt x6) (Real.sqrt x4) :=
    (dihY_swap23_p38 (Real.sqrt x2) (Real.sqrt x3) (Real.sqrt x1)
      (Real.sqrt x5) (Real.sqrt x6) (Real.sqrt x4)).symm
  rw [hs1, hs2, hs3]
  ring

/-- HOL `taud_x_taum_x` (terminal.hl:3764). -/
theorem taud_x_taum_x (h : main_nonlinear_terminal_v11) :
    ∀ x1 x2 x3 x4 x5 x6 : ℝ,
      4 ≤ x1 → x1 ≤ (2 * h0) ^ 2 → 4 ≤ x2 → x2 ≤ (2 * h0) ^ 2 →
      4 ≤ x3 → x3 ≤ (2 * h0) ^ 2 → cstab ^ 2 ≤ x4 → x4 ≤ 3.915 ^ 2 →
      x5 = 4 → x6 = 4 → 0 ≤ deltaX x1 x2 x3 x4 x5 x6 →
      taudXP38 x1 x2 x3 x4 x5 x6 ≤ taumXP38 x1 x2 x3 x4 x5 x6 := by
  sorry -- DISCHARGES: main_nonlinear_terminal_v11 + LP

/-- HOL `quad_4680581274_derived` (terminal.hl:3886): conclusion after the
inline `// added Jun 28, 2014` / `// #0.616 - #0.11` source comments. -/
theorem quad_4680581274_derived (h : main_nonlinear_terminal_v11) :
    ∀ y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 : ℝ,
      ineqP38 [(3.01, y0, 4), (2.0, y1, 2 * h0), (2.0, y2, 2 * h0),
        (2.0, y3, 2 * h0), (3.01, y4, 4), (2.0, y5, 2), (2.0, y6, 2),
        (2.0, y7, 2 * h0), (2.0, y8, 2), (3.01, y9, 3.01)]
        (enclosedP38 y1 y5 y6 y4 y2 y3 y7 y8 y9 = y0 ∧
          y4 ≤ y0 ∧
          0 ≤ deltaY y0 y9 y8 y4 y5 y6 ∧
          0 ≤ deltaY y1 y2 y3 y4 y5 y6 ∧
          0 ≤ deltaY y7 y2 y3 y4 y8 y9 →
          0.513 < tauqP38 y1 y2 y3 y4 y5 y6 y7 y8 y9) := by
  sorry -- DISCHARGES: main_nonlinear_terminal_v11 + LP

/-! ## Section D cont.: the remaining funlist / periodicity kit
(terminal.hl:868-1000) -/

/-- HOL `funlist_kik` (terminal.hl:868). -/
theorem funlist_kik (b : List ((ℕ × ℕ) × ℝ)) (b0 : ℝ) (k i : ℕ) :
    funlistV39 b b0 k i k = funlistV39 b b0 k 0 i := by
  by_cases hik : i % k = 0
  · simp [funlistV39, psort, hik, Nat.mod_self]
  · simp [funlistV39, psort, hik, Nat.mod_self]
    omega

/-- HOL `periodic_mod_reduce` (terminal.hl:884). -/
theorem periodic_mod_reduce (P : ℕ → Prop) (k : ℕ) (hk : ¬(k = 0))
    (hper : Periodic P k) (hb : ∀ i, i < k → P i) (i : ℕ) : P i := by
  have hdown : ∀ a : ℕ, P a = P (a % k) := by
    intro a
    induction a using Nat.strong_induction_on with
    | _ a ih =>
      rcases Nat.lt_or_ge a k with hak | hak
      · rw [Nat.mod_eq_of_lt hak]
      · rw [show a = (a - k) + k by omega, hper (a - k), ih (a - k) (by omega),
          Nat.add_mod_right]
  rw [hdown i]
  exact hb _ (Nat.mod_lt i (Nat.pos_of_ne_zero hk))

/-- HOL `periodic2_mod_reduce` (terminal.hl:897). -/
theorem periodic2_mod_reduce (P : ℕ → ℕ → Prop) (k : ℕ) (hk : ¬(k = 0))
    (hper : Periodic2 P k) (hb : ∀ i j : ℕ, i < k ∧ j < k → P i j) (i j : ℕ) :
    P i j := by
  have hred : ∀ a b : ℕ, P a b = P (a % k) (b % k) := by
    intro a
    induction a using Nat.strong_induction_on with
    | _ a iha =>
      intro b
      induction b using Nat.strong_induction_on with
      | _ b ihb =>
        rcases Nat.lt_or_ge a k with hak | hak
        · rcases Nat.lt_or_ge b k with hbk | hbk
          · rw [Nat.mod_eq_of_lt hak, Nat.mod_eq_of_lt hbk]
          · rw [show b = (b - k) + k by omega, (hper a (b - k)).2,
              ihb (b - k) (by omega), Nat.mod_eq_of_lt hak, Nat.add_mod_right]
        · rw [show a = (a - k) + k by omega, (hper (a - k) b).1,
            iha (a - k) (by omega) b, Nat.add_mod_right]
  rw [hred i j]
  exact hb _ _ ⟨Nat.mod_lt i (Nat.pos_of_ne_zero hk),
    Nat.mod_lt j (Nat.pos_of_ne_zero hk)⟩

/-- HOL `periodic2_mod_sym_reduce` (terminal.hl:923). -/
theorem periodic2_mod_sym_reduce (P : ℕ → ℕ → Prop) (k : ℕ)
    (hk : ¬(k = 0)) (hper : Periodic2 P k) (hdiag : ∀ i, P i i)
    (hsym : ∀ i j, P i j = P j i)
    (htri : ∀ i j, i < j ∧ j < k → P i j) (i j : ℕ) : P i j := by
  have hmod := periodic2_mod_reduce P k hk hper (by
    intro a b hab
    rcases Nat.lt_trichotomy a b with hlt | heq | hgt
    · exact htri a b ⟨hlt, hab.2⟩
    · rw [heq]
      exact hdiag b
    · rw [← hsym b a]
      exact htri b a ⟨hgt, hab.1⟩)
  exact hmod i j

/-- HOL `periodic2_SUC_periodic` (terminal.hl:944). -/
theorem periodic2_SUC_periodic (f : ℕ → ℕ → Prop) (k : ℕ)
    (h : Periodic2 f k) : Periodic (fun i => f i (i + 1)) k := by
  intro i
  have h1 := (h i ((i + k) + 1)).1
  have h2 := (h i (i + 1)).2
  show f (i + k) ((i + k) + 1) = f i (i + 1)
  rw [h1, show (i + k) + 1 = (i + 1) + k by omega, h2]

/-- HOL `periodic_vv_inj` (terminal.hl:957). -/
theorem periodic_vv_inj {A : Sort u} (vv : ℕ → A) (k : ℕ) (hper : Periodic vv k)
    (hk : ¬(k = 0))
    (hinj : ∀ i j : ℕ, i < k ∧ j < k ∧ vv i = vv j → i = j)
    (i j : ℕ) : vv i = vv j ↔ i % k = j % k := by
  have hdown : ∀ a : ℕ, vv a = vv (a % k) := by
    intro a
    induction a using Nat.strong_induction_on with
    | _ a ih =>
      rcases Nat.lt_or_ge a k with hak | hak
      · rw [Nat.mod_eq_of_lt hak]
      · rw [show a = (a - k) + k by omega, hper (a - k), ih (a - k) (by omega),
          Nat.add_mod_right]
  constructor
  · intro h
    refine hinj (i % k) (j % k) ⟨Nat.mod_lt i (Nat.pos_of_ne_zero hk),
      Nat.mod_lt j (Nat.pos_of_ne_zero hk), ?_⟩
    rw [← hdown i, ← hdown j, h]
  · intro h
    rw [hdown i, hdown j, h]

/-- HOL `I_LT_J_LT_3_EXPLICIT` (terminal.hl:975). -/
theorem I_LT_J_LT_3_EXPLICIT (i j : ℕ) :
    (i < j ∧ j < 3) ↔ (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) :=
  by omega

/-- HOL `I_LT_J_LT_4_EXPLICIT` (terminal.hl:983). -/
theorem I_LT_J_LT_4_EXPLICIT (i j : ℕ) :
    (i < j ∧ j < 4) ↔ (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨
      (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) :=
  by omega
