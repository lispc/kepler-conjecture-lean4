/-
RT755Cell19 — lane `t11-222-land-w1` (2026-12-06).

**Cell 19 end-to-end**: the 31 leaf theorems dispatched through the cover tree
(`CT755Cell19.coverTree_covers`) give the cell-19 statement.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.L755Cell19

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot755

open Kepler.Text
open Kepler.Text.TaylorSecond.NLI6.T11Pilot (nodeShape preC)

set_option autoImplicit false
set_option maxHeartbeats 0

noncomputable section

/-- The 31 leaves as one dispatch. -/
theorem all_leaves (j : Fin 31) : ∀ x : Fin 6 → ℝ,
    (CT755Cell19.leafB j).mem x → SB755.bankP x := by
  intro x hx
  fin_cases j <;> first | exact Leaf0.target_pos x hx | exact Leaf1.target_pos x hx | exact Leaf2.target_pos x hx | exact Leaf3.target_pos x hx | exact Leaf4.target_pos x hx | exact Leaf5.target_pos x hx | exact Leaf6.target_pos x hx | exact Leaf7.target_pos x hx | exact Leaf8.target_pos x hx | exact Leaf9.target_pos x hx | exact Leaf10.target_pos x hx | exact Leaf11.target_pos x hx | exact Leaf12.target_pos x hx | exact Leaf13.target_pos x hx | exact Leaf14.target_pos x hx | exact Leaf15.target_pos x hx | exact Leaf16.target_pos x hx | exact Leaf17.target_pos x hx | exact Leaf18.target_pos x hx | exact Leaf19.target_pos x hx | exact Leaf20.target_pos x hx | exact Leaf21.target_pos x hx | exact Leaf22.target_pos x hx | exact Leaf23.target_pos x hx | exact Leaf24.target_pos x hx | exact Leaf25.target_pos x hx | exact Leaf26.target_pos x hx | exact Leaf27.target_pos x hx | exact Leaf28.target_pos x hx | exact Leaf29.target_pos x hx | exact Leaf30.target_pos x hx

/-- **Cell 19 closes**: the cell's whole box satisfies the cover predicate. -/
theorem cell19_cover (x : Fin 6 → ℝ) (hx : (SB755.cell19Box).mem x) : SB755.bankP x :=
  CT755Cell19.coverTree_covers (fun j => all_leaves j) x hx

end

#print axioms all_leaves
#print axioms cell19_cover

end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
