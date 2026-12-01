import Kepler.Interval.Cases.TaumD1Tree

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

/-! `TaumD1Slot` — the irreducible slot `0 < ∂taum/∂y1` on the bank box,
pulled back from the TM-hull certificate (`taumD1_box_pos`) through
`TaumD1Expr_eval`, plus the unconditional `mainEstimate_OMKYNLT_3336871894`.

Lane `sharp-exact-pilot-w1`.  No new `axiom` / `sorry` / `admit` / `native_decide`.
-/

namespace Kepler.Text

open Kepler.Interval Kepler.Interval.Cases

/-- `y = (y1,y2,y3)` in the bank box is in the certificate box (outer dyadic
corners `[2, 5411658793·2⁻³¹]³`). -/
theorem taumD1_mem {y1 y2 y3 : ℝ}
    (h1 : (2 : ℝ) ≤ y1) (h1' : y1 ≤ (63 : ℝ) / 25)
    (h2 : (2 : ℝ) ≤ y2) (h2' : y2 ≤ (63 : ℝ) / 25)
    (h3 : (2 : ℝ) ≤ y3) (h3' : y3 ≤ (63 : ℝ) / 25) :
    boxMem taumD1Box ![y1, y2, y3] := by
  intro i
  fin_cases i <;>
    simp only [taumD1Box, DInterval.mem, Dyadic.toReal_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ,
      Matrix.cons_val_fin_one, Fin.isValue, Fin.zero_eta, Fin.mk_zero, Fin.mk_one,
      pow_zero, mul_one, Int.cast_ofNat, zpow_zero, zpow_one] <;>
    constructor <;> norm_num <;>
    first
      | exact le_rfl
      | linarith [h1, h1', h2, h2', h3, h3']

/-- **The derivative-sign slot**: `0 < ∂taum/∂y1` on `[2, 63/25]³` (slice
`y4 = y5 = y6 = 2`). -/
theorem taumDerivY1_pos :
    ∀ y1 y2 y3 : ℝ, (2 : ℝ) ≤ y1 → y1 ≤ (63 : ℝ) / 25 →
      (2 : ℝ) ≤ y2 → y2 ≤ (63 : ℝ) / 25 →
      (2 : ℝ) ≤ y3 → y3 ≤ (63 : ℝ) / 25 → 0 < taumDerivY1 y1 y2 y3 := by
  intro y1 y2 y3 h1 h1' h2 h2' h3 h3'
  have hmem := taumD1_mem h1 h1' h2 h2' h3 h3'
  have hp := taumD1_box_pos ![y1, y2, y3] hmem
  rw [Kepler.Interval.Cases.TaumD1Expr_eval ![y1, y2, y3] h1 h1' h2 h2' h3 h3'] at hp
  simpa [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_succ, Matrix.cons_val_fin_one, Fin.isValue] using hp

/-- **The T11 sharp obligation, unconditionally**: `mainEstimate_OMKYNLT_3336871894`. -/
theorem mainEstimate_OMKYNLT_3336871894_proof : mainEstimate_OMKYNLT_3336871894 :=
  mainEstimate_OMKYNLT_3336871894_of_mono
    (fun y1 y2 y3 h1 h1' h2 h2' h3 h3' => taumDerivY1_pos y1 y2 y3 h1 h1' h2 h2' h3 h3')

#print axioms taumDerivY1_pos
#print axioms mainEstimate_OMKYNLT_3336871894_proof

end Kepler.Text
