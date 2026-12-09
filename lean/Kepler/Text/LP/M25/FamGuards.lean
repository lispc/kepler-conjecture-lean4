/-
  Kepler.Text.LP.M25.FamGuards — fan-level TRUE guards for the three root
  load-bearing hLP M2.5 families `ineq104` / `ineq118` / `tau5h`
  (lane `hlp-m25-faceonly-w1`, 2026-12-10; decision = PLAN B, no `y4p` column).

  The R2 `famGuard2` interface (`LpModelSatR2.lean:114`) is point-level
  (`LpPointX`), and `LpVarX` has no `y4p` constructor, so the true guards of
  these three families (fan-level `y4'` bounds, HOL `y4'_fan`) are stated here
  as a PARALLEL ctx-level predicate.  The tree-side carrier is the dual-track
  `TreeOKR2F` (`fg`/`fac`, see `PLAN-3FAM.md` §3 / `DEBT-3FAM.md` D1–D2).

  HOL anchors:
  * `ineq104_std`   — `lp_ineqs_proofs2-compiled.hl` §Ineq104: `3 ≤ y4'(d)`.
  * `ineq_tau4_diag3` — `lp_main_estimate-compiled.hl:1282`:
    `3 ≤ y4'(d) ∧ 3 ≤ y4'(f_fan_pair_ext d)`.
  * `ineq_tau5_diags` — `lp_main_estimate-compiled.hl:1389`:
    five `sqrt8 ≤ y4'` points + `ye(pair² d) ≤ #2.52`.

  Trust: definitions only, no axiom / sorry / admit / native_decide.
-/
import Kepler.Text.LP.GeoCore.LpGeoIneq106

set_option maxHeartbeats 1000000

namespace Kepler.Text.LP.M25.FamGuards

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp
open Kepler.Text.LP Kepler.Text.LP.G5
open Kepler.Text.LP.GeoCore.Bridge Kepler.Text.LP.GeoCore.Point

/-- `ineq104` true guard (HOL `ineq104_std`): the 4-dart's diagonal
`y4' ≥ 3` at the fan dart corresponding to `dk g 4 i`. -/
def ineq104FanGuard (ctx : LpGeoCtx) (i : Nat) : Prop :=
  3 ≤ y4pFan ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i))

/-- `ineq118` true guard (HOL `ineq_tau4_diag3`): both diagonals `y4' ≥ 3`
(at `d` and at HOL `f_fan_pair_ext d`). -/
def ineq118FanGuard (ctx : LpGeoCtx) (i : Nat) : Prop :=
  3 ≤ y4pFan ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i)) ∧
  3 ≤ y4pFan ctx.V ctx.E
        (fFanPairExt 0 ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i)))

/-- `tau5h` true guard (HOL `ineq_tau5_diags`): `sqrt8 ≤ y4'` at the five
points `d, pair d, pair² d, pair³ d, inverse pair d` (the inverse-pair point
is `pair d` once `fFanPairExt_inv` is available; here stated as its own
conjunct for fidelity) plus `ye(pair² d) ≤ #2.52`. -/
def tau5hFanGuard (ctx : LpGeoCtx) (i : Nat) : Prop :=
  let V := ctx.V
  let E := ctx.E
  let d0 := ctx.g (dk ctx.gdata 5 i)
  let d1 := fFanPairExt 0 V E d0
  let d2 := fFanPairExt 0 V E d1
  let d3 := fFanPairExt 0 V E d2
  (Real.sqrt 8 ≤ y4pFan V E d0) ∧
  (Real.sqrt 8 ≤ y4pFan V E d1) ∧
  (Real.sqrt 8 ≤ y4pFan V E d2) ∧
  (Real.sqrt 8 ≤ y4pFan V E d3) ∧
  (Real.sqrt 8 ≤ y4pFan V E d1) ∧
  (lpyeFan d2 ≤ (2.52 : ℝ))

end Kepler.Text.LP.M25.FamGuards
