/-
Kepler.Text.TaylorSecond.Hess829.GAxis — lane `829-hessian-lean-w1` (2026-12-03).

The Euler axis gradient (L-M4.5 first-order part): with the non-axis
collapsed forms in hand,

  ∂dih_i/∂x_{y1} = −(Σ_{j≠y1} x_j G_j) / x_{y1}

from the polynomial Euler identity `Σ_j x_j E_ij = 0` (L-M4.5) divided by the
common denominator `√P_i · A_i`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option`.
-/
import Kepler.Text.TaylorSecond.Hess829.GForms

namespace Kepler.Text.TaylorSecond
namespace Hess829

open Kepler.Text
open Filter
open scoped Topology ContDiff

set_option autoImplicit false

section Axis

variable (x : Fin 6 → ℝ)

private theorem axis_aux (i : Fin 3) (h : GoodUps i x) (j : Fin 6) (hj : j ≠ ax i) :
    (gExprNA i j).denote x = Ef i j x / (Real.sqrt (Pf i x) * Af i x) := by
  rw [← partial1_gExprNA i x h j hj, partial1_dihF i x h.1 j]

private theorem gExprAxis_denote0 :
    (gExprAxis 0).denote x
      = -(x 1 * (gExprNA 0 1).denote x + x 2 * (gExprNA 0 2).denote x
          + x 3 * (gExprNA 0 3).denote x + x 4 * (gExprNA 0 4).denote x
          + x 5 * (gExprNA 0 5).denote x) * (x 0)⁻¹ := by
  simp [gExprAxis, gExprAxisSum, ax, HExpr.denote]
  first
    | (left; ring)
    | ring
    | trivial

private theorem gExprAxis_denote1 :
    (gExprAxis 1).denote x
      = -(x 0 * (gExprNA 1 0).denote x + x 2 * (gExprNA 1 2).denote x
          + x 3 * (gExprNA 1 3).denote x + x 4 * (gExprNA 1 4).denote x
          + x 5 * (gExprNA 1 5).denote x) * (x 1)⁻¹ := by
  simp [gExprAxis, gExprAxisSum, ax, HExpr.denote]
  first
    | (left; ring)
    | ring
    | trivial

private theorem gExprAxis_denote2 :
    (gExprAxis 2).denote x
      = -(x 0 * (gExprNA 2 0).denote x + x 1 * (gExprNA 2 1).denote x
          + x 3 * (gExprNA 2 3).denote x + x 4 * (gExprNA 2 4).denote x
          + x 5 * (gExprNA 2 5).denote x) * (x 2)⁻¹ := by
  simp [gExprAxis, gExprAxisSum, ax, HExpr.denote]
  first
    | (left; ring)
    | ring
    | trivial

/-- **Euler axis gradient**, rotation 0. -/
theorem partial1_axis0 (h : GoodUps 0 x) :
    partial1 (ax 0) (dihF 0) x = (gExprAxis 0).denote x := by
  rw [gExprAxis_denote0, partial1_dihF 0 x h.1]
  simp only [ax]
  rw [axis_aux x 0 h 1 (by decide), axis_aux x 0 h 2 (by decide),
    axis_aux x 0 h 3 (by decide), axis_aux x 0 h 4 (by decide),
    axis_aux x 0 h 5 (by decide)]
  have hx0 : (0:ℝ) < x 0 := h.ax_pos
  have hE00 : Ef 0 0 x = -(x 1 * Ef 0 1 x + x 2 * Ef 0 2 x + x 3 * Ef 0 3 x
      + x 4 * Ef 0 4 x + x 5 * Ef 0 5 x) / x 0 := by
    rw [eq_div_iff (ne_of_gt hx0)]
    linarith [ident_Euler0 x]
  rw [hE00]
  have hsP : Real.sqrt (Pf 0 x) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (Pf_pos 0 x h.1))
  have hA : Af 0 x ≠ 0 := ne_of_gt (Af_pos 0 x h.1)
  field_simp <;> ring

/-- **Euler axis gradient**, rotation 1. -/
theorem partial1_axis1 (h : GoodUps 1 x) :
    partial1 (ax 1) (dihF 1) x = (gExprAxis 1).denote x := by
  rw [gExprAxis_denote1, partial1_dihF 1 x h.1]
  simp only [ax]
  rw [axis_aux x 1 h 0 (by decide), axis_aux x 1 h 2 (by decide),
    axis_aux x 1 h 3 (by decide), axis_aux x 1 h 4 (by decide),
    axis_aux x 1 h 5 (by decide)]
  have hx0 : (0:ℝ) < x 1 := h.ax_pos
  have hE11 : Ef 1 1 x = -(x 0 * Ef 1 0 x + x 2 * Ef 1 2 x + x 3 * Ef 1 3 x
      + x 4 * Ef 1 4 x + x 5 * Ef 1 5 x) / x 1 := by
    rw [eq_div_iff (ne_of_gt hx0)]
    linarith [ident_Euler1 x]
  rw [hE11]
  have hsP : Real.sqrt (Pf 1 x) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (Pf_pos 1 x h.1))
  have hA : Af 1 x ≠ 0 := ne_of_gt (Af_pos 1 x h.1)
  field_simp <;> ring

/-- **Euler axis gradient**, rotation 2. -/
theorem partial1_axis2 (h : GoodUps 2 x) :
    partial1 (ax 2) (dihF 2) x = (gExprAxis 2).denote x := by
  rw [gExprAxis_denote2, partial1_dihF 2 x h.1]
  simp only [ax]
  rw [axis_aux x 2 h 0 (by decide), axis_aux x 2 h 1 (by decide),
    axis_aux x 2 h 3 (by decide), axis_aux x 2 h 4 (by decide),
    axis_aux x 2 h 5 (by decide)]
  have hx0 : (0:ℝ) < x 2 := h.ax_pos
  have hE22 : Ef 2 2 x = -(x 0 * Ef 2 0 x + x 1 * Ef 2 1 x + x 3 * Ef 2 3 x
      + x 4 * Ef 2 4 x + x 5 * Ef 2 5 x) / x 2 := by
    rw [eq_div_iff (ne_of_gt hx0)]
    linarith [ident_Euler2 x]
  rw [hE22]
  have hsP : Real.sqrt (Pf 2 x) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (Pf_pos 2 x h.1))
  have hA : Af 2 x ≠ 0 := ne_of_gt (Af_pos 2 x h.1)
  field_simp <;> ring

/-- **Full gradient correctness**: every coordinate, every rotation. -/
theorem partial1_gExpr (i : Fin 3) (h : GoodUps i x) (a : Fin 6) :
    partial1 a (dihF i) x = (gExpr i a).denote x := by
  by_cases ha : a = ax i
  · subst ha
    rw [show gExpr i (ax i) = gExprAxis i by simp [gExpr]]
    fin_cases i
    · exact partial1_axis0 x h
    · exact partial1_axis1 x h
    · exact partial1_axis2 x h
  · rw [show gExpr i a = gExprNA i a by simp [gExpr, ha]]
    exact partial1_gExprNA i x h a ha

end Axis

#print axioms partial1_axis0
#print axioms partial1_axis1
#print axioms partial1_axis2
#print axioms partial1_gExpr

end Hess829
end Kepler.Text.TaylorSecond
