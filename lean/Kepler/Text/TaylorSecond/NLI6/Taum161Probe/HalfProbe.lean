/-
Probe for taum-kit-b-goref-w1: halfatn body form + ring behaviour.
Expected: rc=0, no errors, #print axioms standard three.
-/
import Kepler.Text.TaylorSecond.NLI6.AtanHalf

namespace Kepler.Text.TaylorSecond.NLI6

set_option autoImplicit false

/-- The exact body form used by the emitted DAGs (`x * x` instead of `x ^ 2`). -/
theorem arctan_halfatn_body (x : ℝ) :
    Real.arctan x = 2 * Real.arctan (x * (Real.sqrt (1 + x * x) + 1)⁻¹) := by
  have h : x * (Real.sqrt (1 + x * x) + 1)⁻¹ = halfatn x := by
    unfold halfatn
    rw [pow_two]
  rw [h]
  exact arctan_halfatn x

/-- ring must reconcile the inverse-argument association of the emitted DAG with
the `taumComboTarget` literal (542-style). -/
example (a s d : ℝ) : a * ((s * (2 * d))⁻¹) = a * ((s * 2 * d)⁻¹) := by ring

/-- the node-level rewrite the bridge will use (exact DAG body shape). -/
example (f g : ℝ → ℝ) (x : ℝ) (h : f x = g x) :
    2 * Real.arctan (g x * (Real.sqrt (1 + g x * g x) + 1)⁻¹) = Real.arctan (f x) := by
  rw [← arctan_halfatn_body (f x)]
  rw [h]

/-- the 542-style cast normalisation of emitted rat nodes. -/
example : ((((2 : ℚ) / 1 : ℚ)) : ℝ) = 2 := by norm_num

#print axioms arctan_halfatn_body

end Kepler.Text.TaylorSecond.NLI6
