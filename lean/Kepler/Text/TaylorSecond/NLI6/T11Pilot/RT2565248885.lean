/-
Kepler.Text.TaylorSecond.NLI6.T11Pilot.RT2565248885 — lane `t11-boxb-batchA-fleet-w1` (2026-12-08).

End-to-end kernel assembly for T11 B-farm `2565248885` (423 leaves, 9 packed K2T batches): `mainEstimate_2565248885_proved`.
Trust: pure proof terms; no trust-bypassing declarations.
-/

import Kepler.Text.TaylorSecond.NLI6.T11Pilot.CT2565248885
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB2565248885B0
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB2565248885B1
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB2565248885B2
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB2565248885B3
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB2565248885B4
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB2565248885B5
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB2565248885B6
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB2565248885B7
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB2565248885B8

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot
namespace RT2565248885

open Kepler.Text

set_option autoImplicit false
set_option maxRecDepth 8000

theorem all_leaves (j : Fin 423) (x : Fin 6 → ℝ) (hx : (CT2565248885.leafB j).mem x) : SB2565248885.bankP x := by
  if h0 : j.val < 50 then exact L2565248885.batch_ok_0 j (by omega) h0 x hx else
  if h1 : j.val < 100 then exact L2565248885.batch_ok_1 j (by omega) h1 x hx else
  if h2 : j.val < 150 then exact L2565248885.batch_ok_2 j (by omega) h2 x hx else
  if h3 : j.val < 200 then exact L2565248885.batch_ok_3 j (by omega) h3 x hx else
  if h4 : j.val < 250 then exact L2565248885.batch_ok_4 j (by omega) h4 x hx else
  if h5 : j.val < 300 then exact L2565248885.batch_ok_5 j (by omega) h5 x hx else
  if h6 : j.val < 350 then exact L2565248885.batch_ok_6 j (by omega) h6 x hx else
  if h7 : j.val < 400 then exact L2565248885.batch_ok_7 j (by omega) h7 x hx else
  exact L2565248885.batch_ok_8 j (by omega) j.isLt x hx

/-- **End-to-end kernel proof of `LocalAuto1.mainEstimate_2565248885`**. -/
theorem mainEstimate_2565248885_proved : mainEstimate_2565248885 :=
  SB2565248885.bank_bridge_2565248885 (fun x hx => CT2565248885.coverTree_covers all_leaves x hx)

#print axioms mainEstimate_2565248885_proved

end RT2565248885
end T11Pilot
end NLI6
end Kepler.Text.TaylorSecond
