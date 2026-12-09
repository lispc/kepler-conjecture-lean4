/-
Kepler.Text.TaylorSecond.NLI6.T11Pilot.RT1008824382 — lane `t11-boxb-batchA-fleet-w1` (2026-12-08).

End-to-end kernel assembly for T11 B-farm `1008824382` (149 leaves, 3 packed K2T batches): `mainEstimate_1008824382_proved`.
Trust: pure proof terms; no trust-bypassing declarations.
-/

import Kepler.Text.TaylorSecond.NLI6.T11Pilot.CT1008824382
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB1008824382B0
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB1008824382B1
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB1008824382B2

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot
namespace RT1008824382

open Kepler.Text

set_option autoImplicit false
set_option maxRecDepth 8000

theorem all_leaves (j : Fin 149) (x : Fin 6 → ℝ) (hx : (CT1008824382.leafB j).mem x) : SB1008824382.bankP x := by
  if h0 : j.val < 50 then exact L1008824382.batch_ok_0 j (by omega) h0 x hx else
  if h1 : j.val < 100 then exact L1008824382.batch_ok_1 j (by omega) h1 x hx else
  exact L1008824382.batch_ok_2 j (by omega) j.isLt x hx

/-- **End-to-end kernel proof of `LocalAuto1.mainEstimate_1008824382`**. -/
theorem mainEstimate_1008824382_proved : mainEstimate_1008824382 :=
  SB1008824382.bank_bridge_1008824382 (fun x hx => CT1008824382.coverTree_covers all_leaves x hx)

#print axioms mainEstimate_1008824382_proved

end RT1008824382
end T11Pilot
end NLI6
end Kepler.Text.TaylorSecond
