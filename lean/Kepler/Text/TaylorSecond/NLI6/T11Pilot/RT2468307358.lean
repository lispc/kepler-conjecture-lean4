/-
Kepler.Text.TaylorSecond.NLI6.T11Pilot.RT2468307358 — lane `t11-boxb-batchA-fleet-w1` (2026-12-08).

End-to-end kernel assembly for T11 B-farm `2468307358` (884 leaves, 18 packed K2T batches): `mainEstimate_2468307358_proved`.
Trust: pure proof terms; no trust-bypassing declarations.
-/

import Kepler.Text.TaylorSecond.NLI6.T11Pilot.CT2468307358
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB2468307358B0
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB2468307358B1
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB2468307358B2
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB2468307358B3
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB2468307358B4
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB2468307358B5
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB2468307358B6
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB2468307358B7
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB2468307358B8
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB2468307358B9
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB2468307358B10
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB2468307358B11
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB2468307358B12
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB2468307358B13
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB2468307358B14
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB2468307358B15
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB2468307358B16
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB2468307358B17

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot
namespace RT2468307358

open Kepler.Text

set_option autoImplicit false
set_option maxRecDepth 8000

theorem all_leaves (j : Fin 884) (x : Fin 6 → ℝ) (hx : (CT2468307358.leafB j).mem x) : SB2468307358.bankP x := by
  if h0 : j.val < 50 then exact L2468307358.batch_ok_0 j (by omega) h0 x hx else
  if h1 : j.val < 100 then exact L2468307358.batch_ok_1 j (by omega) h1 x hx else
  if h2 : j.val < 150 then exact L2468307358.batch_ok_2 j (by omega) h2 x hx else
  if h3 : j.val < 200 then exact L2468307358.batch_ok_3 j (by omega) h3 x hx else
  if h4 : j.val < 250 then exact L2468307358.batch_ok_4 j (by omega) h4 x hx else
  if h5 : j.val < 300 then exact L2468307358.batch_ok_5 j (by omega) h5 x hx else
  if h6 : j.val < 350 then exact L2468307358.batch_ok_6 j (by omega) h6 x hx else
  if h7 : j.val < 400 then exact L2468307358.batch_ok_7 j (by omega) h7 x hx else
  if h8 : j.val < 450 then exact L2468307358.batch_ok_8 j (by omega) h8 x hx else
  if h9 : j.val < 500 then exact L2468307358.batch_ok_9 j (by omega) h9 x hx else
  if h10 : j.val < 550 then exact L2468307358.batch_ok_10 j (by omega) h10 x hx else
  if h11 : j.val < 600 then exact L2468307358.batch_ok_11 j (by omega) h11 x hx else
  if h12 : j.val < 650 then exact L2468307358.batch_ok_12 j (by omega) h12 x hx else
  if h13 : j.val < 700 then exact L2468307358.batch_ok_13 j (by omega) h13 x hx else
  if h14 : j.val < 750 then exact L2468307358.batch_ok_14 j (by omega) h14 x hx else
  if h15 : j.val < 800 then exact L2468307358.batch_ok_15 j (by omega) h15 x hx else
  if h16 : j.val < 850 then exact L2468307358.batch_ok_16 j (by omega) h16 x hx else
  exact L2468307358.batch_ok_17 j (by omega) j.isLt x hx

/-- **End-to-end kernel proof of `LocalAuto1.mainEstimate_2468307358`**. -/
theorem mainEstimate_2468307358_proved : mainEstimate_2468307358 :=
  SB2468307358.bank_bridge_2468307358 (fun x hx => CT2468307358.coverTree_covers all_leaves x hx)

#print axioms mainEstimate_2468307358_proved

end RT2468307358
end T11Pilot
end NLI6
end Kepler.Text.TaylorSecond
