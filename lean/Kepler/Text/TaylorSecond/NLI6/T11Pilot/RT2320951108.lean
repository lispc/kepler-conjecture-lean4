/-
Kepler.Text.TaylorSecond.NLI6.T11Pilot.RT2320951108 — lane `t11-boxb-batchA-fleet-w1` (2026-12-08).

End-to-end kernel assembly for T11 B-farm `2320951108` (1058 leaves, 22 packed K2T batches): `mainEstimate_2320951108_proved`.
Trust: pure proof terms; no trust-bypassing declarations.
-/

import Kepler.Text.TaylorSecond.NLI6.T11Pilot.CT2320951108
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB2320951108B0
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB2320951108B1
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB2320951108B2
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB2320951108B3
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB2320951108B4
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB2320951108B5
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB2320951108B6
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB2320951108B7
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB2320951108B8
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB2320951108B9
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB2320951108B10
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB2320951108B11
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB2320951108B12
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB2320951108B13
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB2320951108B14
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB2320951108B15
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB2320951108B16
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB2320951108B17
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB2320951108B18
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB2320951108B19
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB2320951108B20
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB2320951108B21

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot
namespace RT2320951108

open Kepler.Text

set_option autoImplicit false
set_option maxRecDepth 8000

theorem all_leaves (j : Fin 1058) (x : Fin 6 → ℝ) (hx : (CT2320951108.leafB j).mem x) : SB2320951108.bankP x := by
  if h0 : j.val < 50 then exact L2320951108.batch_ok_0 j (by omega) h0 x hx else
  if h1 : j.val < 100 then exact L2320951108.batch_ok_1 j (by omega) h1 x hx else
  if h2 : j.val < 150 then exact L2320951108.batch_ok_2 j (by omega) h2 x hx else
  if h3 : j.val < 200 then exact L2320951108.batch_ok_3 j (by omega) h3 x hx else
  if h4 : j.val < 250 then exact L2320951108.batch_ok_4 j (by omega) h4 x hx else
  if h5 : j.val < 300 then exact L2320951108.batch_ok_5 j (by omega) h5 x hx else
  if h6 : j.val < 350 then exact L2320951108.batch_ok_6 j (by omega) h6 x hx else
  if h7 : j.val < 400 then exact L2320951108.batch_ok_7 j (by omega) h7 x hx else
  if h8 : j.val < 450 then exact L2320951108.batch_ok_8 j (by omega) h8 x hx else
  if h9 : j.val < 500 then exact L2320951108.batch_ok_9 j (by omega) h9 x hx else
  if h10 : j.val < 550 then exact L2320951108.batch_ok_10 j (by omega) h10 x hx else
  if h11 : j.val < 600 then exact L2320951108.batch_ok_11 j (by omega) h11 x hx else
  if h12 : j.val < 650 then exact L2320951108.batch_ok_12 j (by omega) h12 x hx else
  if h13 : j.val < 700 then exact L2320951108.batch_ok_13 j (by omega) h13 x hx else
  if h14 : j.val < 750 then exact L2320951108.batch_ok_14 j (by omega) h14 x hx else
  if h15 : j.val < 800 then exact L2320951108.batch_ok_15 j (by omega) h15 x hx else
  if h16 : j.val < 850 then exact L2320951108.batch_ok_16 j (by omega) h16 x hx else
  if h17 : j.val < 900 then exact L2320951108.batch_ok_17 j (by omega) h17 x hx else
  if h18 : j.val < 950 then exact L2320951108.batch_ok_18 j (by omega) h18 x hx else
  if h19 : j.val < 1000 then exact L2320951108.batch_ok_19 j (by omega) h19 x hx else
  if h20 : j.val < 1050 then exact L2320951108.batch_ok_20 j (by omega) h20 x hx else
  exact L2320951108.batch_ok_21 j (by omega) j.isLt x hx

/-- **End-to-end kernel proof of `LocalAuto1.mainEstimate_2320951108`**. -/
theorem mainEstimate_2320951108_proved : mainEstimate_2320951108 :=
  SB2320951108.bank_bridge_2320951108 (fun x hx => CT2320951108.coverTree_covers all_leaves x hx)

#print axioms mainEstimate_2320951108_proved

end RT2320951108
end T11Pilot
end NLI6
end Kepler.Text.TaylorSecond
