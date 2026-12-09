/-
Kepler.Text.TaylorSecond.NLI6.Taum260.Kit — lane `taum-kit-b-goref-w1`.

Body-form half-angle identity for the emitted DAGs (uses the landed
`AtanHalf.arctan_halfatn`, lane iyouobf-hl23-tightatan-w1).
Trust: standard three only; zero new axioms.
-/
import Kepler.Text.TaylorSecond.NLI6.AtanHalf

namespace Kepler.Text.TaylorSecond.NLI6.Taum260

open Kepler.Text.TaylorSecond.NLI6
set_option autoImplicit false

/-- `atan x = 2 * atan (x * (sqrt(1 + x*x) + 1)^{-1})` (DAG body form). -/
theorem arctan_halfatn_body (x : ℝ) :
    Real.arctan x = 2 * Real.arctan (x * (Real.sqrt (1 + x * x) + 1)⁻¹) := by
  have h : x * (Real.sqrt (1 + x * x) + 1)⁻¹ = halfatn x := by
    unfold halfatn
    rw [pow_two]
  rw [h]
  exact arctan_halfatn x

#print axioms arctan_halfatn_body

end Kepler.Text.TaylorSecond.NLI6.Taum260
