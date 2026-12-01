/-
Kepler.Text.TaylorSecond.NLI6.T11Pilot.RT4821120729 — lane `t11-fastwin-fleet-w1` (2026-12-01).

End-to-end assembly for T11 B-farm `4821120729`: `mainEstimate_4821120729_proved`.
Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option` beyond `autoImplicit false`.
-/

import Kepler.Text.TaylorSecond.NLI6.T11Pilot.CT4821120729
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.L4821120729.Leaf0

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot
namespace RT4821120729

open Kepler.Text

set_option autoImplicit false

private theorem chunkPos0 (j : Fin 1) (hlo : 0 ≤ j.val) (hhi : j.val < 1) (x : Fin 6 → ℝ) (hx : (CT4821120729.leafB j).mem x) : SB4821120729.bankP x := by
  if h0 : j.val = 0 then
    have hj : j = ⟨0, by decide⟩ := Fin.ext h0
    subst hj; exact L4821120729.Leaf0.target_pos x hx
  else
    omega

theorem all_leaves (j : Fin 1) (x : Fin 6 → ℝ) (hx : (CT4821120729.leafB j).mem x) : SB4821120729.bankP x := by
  exact chunkPos0 j (by omega) j.isLt x hx

/-- **End-to-end kernel proof of `LocalAuto22.mainEstimate_4821120729`**. -/
theorem mainEstimate_4821120729_proved : mainEstimate_4821120729 :=
  SB4821120729.bank_bridge_4821120729 (fun x hx => CT4821120729.coverTree_covers all_leaves x hx)

#print axioms mainEstimate_4821120729_proved

end RT4821120729
end T11Pilot
end NLI6
end Kepler.Text.TaylorSecond
