/-
  Kepler.Text.LP.M25.FamSupply — hLP M2.5 wave-1 static supply blueprint for the
  three root load-bearing families `ineq104` / `ineq118` / `tau5h`
  (lane `hlp-m25-faceonly-w1`, 2026-12-10).

  ## What this module establishes (all standard three, no new trust)

  The three families' NUMERIC CORES are already hypotheses of `hLP`
  (`Kepler.Assembly.lpArchiveCertificatesDebt`); no new geometry is needed:

  * `ineq104` (`Ineq.dart4_diag3`, HOL `lp_body_ineqs.hl:29` special_list,
    body.mod `ineq104 'ID[9995621667]'`): the core is
    `Kepler.Assembly.lpIneqStatement_077` (`LpIneqProps.lean:919`), one of the
    127 `LpIneqs` registry entries (id `"9995621667"`).
  * `ineq118` (`ineq_tau4_diag3`, `lp_main_estimate-compiled.hl:1282`):
    the core is the `JEJTVGB_quad_diag_concl` conjunct of `lp_main_estimate`
    (`LocalAuto1.lean:678`), i.e. `hmain.2.2.2.2.2`.
  * `tau5h` (body.mod `tau5h`; HOL `ineq_tau5_diags`,
    `lp_main_estimate-compiled.hl:1389`): the core is the
    `JEJTVGB_pent_diag_concl` conjunct, i.e. `hmain.2.2.1`.

  ## The two scope blockers found by this probe (UNRESOLVED, documented)

  1. **Guard expressibility**: the true guards need fan-level `y4'` bounds
     (`3 ≤ y4pFan` for ineq104/ineq118; `sqrt8 ≤ y4pFan` on five diagonals
     for tau5h), but `LpPointX` (`LpVarX`) has no `y4p` constructor — the
     R2 `famGuard2` interface (`LpModelSatR2.lean:114`) can only talk about
     `LpPointX`.  The supply therefore needs a fan-level guard predicate (or
     a `y4p` constructor) before it can be an arm of `famGuard2`.
  2. **Monotonicity/deltaY obligations** (ineq104): lifting the registry
     statement from `y4 = 3` to `y4' ≥ 3` needs `dihY` monotonicity
     (`dih_y_mono_p22`, `LocalAuto22.lean:5136`) with
     `0 < deltaY y1 y2 y3 3 y5 y6` and `0 ≤ deltaY ... y4' ...`, whose
     `[2,2.52]^5 × {3}` positivity lemma is not in the tree yet
     (`deltaY_pos_of_Icc_252` covers `y4 = 2.52` only,
     `LpGeoIneq106.lean:35`).

  Hence wave-1 delivers the *usage certificates* (pins) and this blueprint;
  the three guard/row supply proofs stay open with the exact ingredients
  listed above (no fabrication).
-/
import Kepler.Text.LP.GeoCore.LpGeoStdNonlin
import Kepler.Text.LP.GeoCore.LpGeoIneq106
import Kepler.Assembly

namespace Kepler.Text.LP.M25

open Kepler.Assembly

/-- `ineq104` numeric core: `LpIneqs` registry id `"9995621667"` (HOL
`lp_ineqs` #77).  Box `y4 = 3` + `dihY`-form conclusion. -/
example : "9995621667" ∈ lpIneqsIds := by decide

-- The four ingredients of the `ineq104` row supply:
#check @Kepler.Assembly.lpIneqStatement_077
#check @Kepler.Text.LP.GeoCore.Ineq106.y4pFan_ge_252_of_card_gt_3
#check @Kepler.Text.dih_y_mono_p22


/-- `ineq118` numeric core = 6th conjunct of `lp_main_estimate`
(`JEJTVGB_quad_diag_concl`). -/
theorem ineq118Core (hmain : lp_main_estimate) : JEJTVGB_quad_diag_concl :=
  hmain.2.2.2.2.2

/-- `tau5h` numeric core = 3rd conjunct of `lp_main_estimate`
(`JEJTVGB_pent_diag_concl`). -/
theorem tau5hCore (hmain : lp_main_estimate) : JEJTVGB_pent_diag_concl :=
  hmain.2.2.1

-- The tau-family evaluation pattern already used for `tau4/5/6`:
#check @Kepler.Text.LP.GeoCore.StdNonlin.mSatRX_stdNonlin14

#print axioms ineq118Core
#print axioms tau5hCore

end Kepler.Text.LP.M25
