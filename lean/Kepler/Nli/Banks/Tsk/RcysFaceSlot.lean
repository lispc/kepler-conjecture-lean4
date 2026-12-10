/-
  Kepler.Text.RcysFaceSlot — the 2D face value slot for the
  `TSKAJXY-RIBCYXU sym` reduction (HOL ineq.hl:183).

  Lane `rcyd-close-w1` (2026-12-01).  This is the recon's sanctioned
  certtm emission piece: `0 < γ4·lmfun` on the whole face
  `{(y1, 2, 2, y4, 2, 2)}` (numerically min `+8.2338e-5` at the
  `(2.001, 2)` corner; face branch-1 pure; all six axes subcritical so
  `lmfun` is on its affine branch).

  Chain: `rcysFace_pos` (kernel-verified 186-leaf cover of `rcysFaceBox`,
  expression = the landed `TskXLLIPLSAtan1Expr`) + `tsk_atan1_eval`
  (`rfl` bridge) + `tsk_eval` (the base expression denotes
  `gamma4fgcy · lmfun`).  No new axiom/sorry/native_decide.
-/
import Kepler.Nli.Banks.Tsk.PackIneqTskXLLIPLSAtan1Eval
import Kepler.Interval.Cases.RcysFaceTree
import Kepler.Nli.Banks.Rest.NliBanks17

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace Kepler.Text

open Kepler.Interval
open Kepler.NliBanks17

/-- The face box's upper corners dominate `2·hminus` (`2708668885259/2^40`
is the dyadic ceiling of `2.46352`). -/
theorem rcys_hi_246352 :
    (2.46352 : ℝ) ≤ (2708668885259 : ℝ) / 1099511627776 := by
  norm_num

/-- The face box's `y1` lower corner is the dyadic floor of `2.001`. -/
theorem rcs_lo_2001 :
    ((2200122767179 : ℝ) / 1099511627776) ≤ 2.001 := by
  norm_num

/-- The face-slice point lies in the certificate box. -/
theorem rcysFace_mem (y1 y4 : ℝ) (h1l : 2.001 ≤ y1) (h1h : y1 ≤ 2 * hminus)
    (h4l : 2 ≤ y4) (h4h : y4 ≤ 2 * hminus) :
    boxMem Kepler.Interval.Cases.rcysFaceBox ![y1, 2, 2, y4, 2, 2] := by
  have hhi := (nb17_two_hminus_bounds).2
  intro i
  fin_cases i <;>
    simp only [Kepler.Interval.Cases.rcysFaceBox,
      Kepler.Interval.DInterval.mem, Kepler.Interval.Dyadic.toReal_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_succ, Matrix.cons_val_fin_one, Fin.isValue,
      Int.cast_ofNat, Nat.cast_ofNat, zpow_zero, pow_two] <;>
    constructor <;> norm_num <;>
    linarith [hhi, rcys_hi_246352, rcs_lo_2001, h1l, h1h, h4l, h4h]

/-- **The 2D face value slot** (`hface` of the `rcyd` press route):
`gamma4fgcy · lmfun` is strictly positive on the whole face
`{(y1, 2, 2, y4, 2, 2)}` over the bank range
`[2.001, 2*hminus] × [2, 2*hminus]`. -/
theorem rcysFace_hface (y1 y4 : ℝ) (h1l : 2.001 ≤ y1) (h1h : y1 ≤ 2 * hminus)
    (h4l : 2 ≤ y4) (h4h : y4 ≤ 2 * hminus) :
    0 < gamma4fgcy y1 2 2 y4 2 2 lmfun := by
  have hmem := rcysFace_mem y1 y4 h1l h1h h4l h4h
  have hp := Kepler.Interval.Cases.rcysFace_pos ![y1, 2, 2, y4, 2, 2] hmem
  rw [tsk_atan1_eval, tsk_eval] at hp
  simpa using hp

#print axioms rcysFace_hface

end Kepler.Text
