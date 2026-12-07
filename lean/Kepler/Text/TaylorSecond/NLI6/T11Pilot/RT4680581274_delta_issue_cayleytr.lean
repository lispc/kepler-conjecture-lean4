/-
Kepler.Text.TaylorSecond.NLI6.T11Pilot.RT4680581274_delta_issue_cayleytr — lane `t11-cayley-geom-land-w1` (2026-12-01).

End-to-end assembly for T11 `4680581274_delta_issue_cayleytr`: `mainEstimate_4680581274_delta_issue_cayleytr_proved` (10-var bridge).
Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option` beyond `autoImplicit false`.
-/

import Kepler.Text.TaylorSecond.NLI6.T11Pilot.CT4680581274_delta_issue_cayleytr
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.L4680581274_delta_issue_cayleytr.Leaf0
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.L4680581274_delta_issue_cayleytr.Leaf1
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.L4680581274_delta_issue_cayleytr.Leaf2
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.L4680581274_delta_issue_cayleytr.Leaf3

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot
namespace RT4680581274_delta_issue_cayleytr

open Kepler.Text

set_option autoImplicit false

private theorem chunkPos0 (j : Fin 4) (hlo : 0 ≤ j.val) (hhi : j.val < 4) (x : Fin 6 → ℝ) (hx : (CT4680581274_delta_issue_cayleytr.leafB j).mem x) : SB4680581274_delta_issue_cayleytr.bankP0 x := by
  if h0 : j.val = 0 then
    have hj : j = ⟨0, by decide⟩ := Fin.ext h0
    subst hj; exact L4680581274_delta_issue_cayleytr.Leaf0.target_pos x hx
  else
  if h1 : j.val = 1 then
    have hj : j = ⟨1, by decide⟩ := Fin.ext h1
    subst hj; exact L4680581274_delta_issue_cayleytr.Leaf1.target_pos x hx
  else
  if h2 : j.val = 2 then
    have hj : j = ⟨2, by decide⟩ := Fin.ext h2
    subst hj; exact L4680581274_delta_issue_cayleytr.Leaf2.target_pos x hx
  else
  if h3 : j.val = 3 then
    have hj : j = ⟨3, by decide⟩ := Fin.ext h3
    subst hj; exact L4680581274_delta_issue_cayleytr.Leaf3.target_pos x hx
  else
    omega

theorem all_leaves (j : Fin 4) (x : Fin 6 → ℝ) (hx : (CT4680581274_delta_issue_cayleytr.leafB j).mem x) : SB4680581274_delta_issue_cayleytr.bankP0 x := by
  exact chunkPos0 j (by omega) j.isLt x hx

/-- **End-to-end kernel proof of the 10-var `mainEstimate_4680581274_delta_issue_cayleytr`**. -/
theorem mainEstimate_4680581274_delta_issue_cayleytr_proved : mainEstimate_4680581274_delta_issue_cayleytr :=
  SB4680581274_delta_issue_cayleytr.bank_bridge_4680581274_delta_issue_cayleytr (fun x hx => CT4680581274_delta_issue_cayleytr.coverTree_covers all_leaves x hx)

#print axioms mainEstimate_4680581274_delta_issue_cayleytr_proved

end RT4680581274_delta_issue_cayleytr
end T11Pilot
end NLI6
end Kepler.Text.TaylorSecond
