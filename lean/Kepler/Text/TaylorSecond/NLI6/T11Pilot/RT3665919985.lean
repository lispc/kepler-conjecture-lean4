/-
Kepler.Text.TaylorSecond.NLI6.T11Pilot.RT3665919985 — lane `t11-boxb-batchA-fleet-w1` (2026-12-08).

End-to-end kernel assembly for T11 B-farm `3665919985` (2329 leaves, 47 packed K2T batches): `mainEstimate_3665919985_proved`.
Trust: pure proof terms; no trust-bypassing declarations.
-/

import Kepler.Text.TaylorSecond.NLI6.T11Pilot.CT3665919985
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB3665919985B0
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB3665919985B1
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB3665919985B2
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB3665919985B3
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB3665919985B4
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB3665919985B5
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB3665919985B6
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB3665919985B7
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB3665919985B8
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB3665919985B9
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB3665919985B10
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB3665919985B11
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB3665919985B12
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB3665919985B13
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB3665919985B14
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB3665919985B15
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB3665919985B16
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB3665919985B17
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB3665919985B18
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB3665919985B19
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB3665919985B20
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB3665919985B21
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB3665919985B22
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB3665919985B23
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB3665919985B24
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB3665919985B25
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB3665919985B26
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB3665919985B27
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB3665919985B28
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB3665919985B29
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB3665919985B30
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB3665919985B31
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB3665919985B32
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB3665919985B33
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB3665919985B34
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB3665919985B35
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB3665919985B36
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB3665919985B37
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB3665919985B38
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB3665919985B39
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB3665919985B40
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB3665919985B41
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB3665919985B42
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB3665919985B43
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB3665919985B44
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB3665919985B45
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB3665919985B46

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot
namespace RT3665919985

open Kepler.Text

set_option autoImplicit false
set_option maxRecDepth 8000

theorem all_leaves (j : Fin 2329) (x : Fin 6 → ℝ) (hx : (CT3665919985.leafB j).mem x) : SB3665919985.bankP x := by
  if h0 : j.val < 50 then exact L3665919985.batch_ok_0 j (by omega) h0 x hx else
  if h1 : j.val < 100 then exact L3665919985.batch_ok_1 j (by omega) h1 x hx else
  if h2 : j.val < 150 then exact L3665919985.batch_ok_2 j (by omega) h2 x hx else
  if h3 : j.val < 200 then exact L3665919985.batch_ok_3 j (by omega) h3 x hx else
  if h4 : j.val < 250 then exact L3665919985.batch_ok_4 j (by omega) h4 x hx else
  if h5 : j.val < 300 then exact L3665919985.batch_ok_5 j (by omega) h5 x hx else
  if h6 : j.val < 350 then exact L3665919985.batch_ok_6 j (by omega) h6 x hx else
  if h7 : j.val < 400 then exact L3665919985.batch_ok_7 j (by omega) h7 x hx else
  if h8 : j.val < 450 then exact L3665919985.batch_ok_8 j (by omega) h8 x hx else
  if h9 : j.val < 500 then exact L3665919985.batch_ok_9 j (by omega) h9 x hx else
  if h10 : j.val < 550 then exact L3665919985.batch_ok_10 j (by omega) h10 x hx else
  if h11 : j.val < 600 then exact L3665919985.batch_ok_11 j (by omega) h11 x hx else
  if h12 : j.val < 650 then exact L3665919985.batch_ok_12 j (by omega) h12 x hx else
  if h13 : j.val < 700 then exact L3665919985.batch_ok_13 j (by omega) h13 x hx else
  if h14 : j.val < 750 then exact L3665919985.batch_ok_14 j (by omega) h14 x hx else
  if h15 : j.val < 800 then exact L3665919985.batch_ok_15 j (by omega) h15 x hx else
  if h16 : j.val < 850 then exact L3665919985.batch_ok_16 j (by omega) h16 x hx else
  if h17 : j.val < 900 then exact L3665919985.batch_ok_17 j (by omega) h17 x hx else
  if h18 : j.val < 950 then exact L3665919985.batch_ok_18 j (by omega) h18 x hx else
  if h19 : j.val < 1000 then exact L3665919985.batch_ok_19 j (by omega) h19 x hx else
  if h20 : j.val < 1050 then exact L3665919985.batch_ok_20 j (by omega) h20 x hx else
  if h21 : j.val < 1100 then exact L3665919985.batch_ok_21 j (by omega) h21 x hx else
  if h22 : j.val < 1150 then exact L3665919985.batch_ok_22 j (by omega) h22 x hx else
  if h23 : j.val < 1200 then exact L3665919985.batch_ok_23 j (by omega) h23 x hx else
  if h24 : j.val < 1250 then exact L3665919985.batch_ok_24 j (by omega) h24 x hx else
  if h25 : j.val < 1300 then exact L3665919985.batch_ok_25 j (by omega) h25 x hx else
  if h26 : j.val < 1350 then exact L3665919985.batch_ok_26 j (by omega) h26 x hx else
  if h27 : j.val < 1400 then exact L3665919985.batch_ok_27 j (by omega) h27 x hx else
  if h28 : j.val < 1450 then exact L3665919985.batch_ok_28 j (by omega) h28 x hx else
  if h29 : j.val < 1500 then exact L3665919985.batch_ok_29 j (by omega) h29 x hx else
  if h30 : j.val < 1550 then exact L3665919985.batch_ok_30 j (by omega) h30 x hx else
  if h31 : j.val < 1600 then exact L3665919985.batch_ok_31 j (by omega) h31 x hx else
  if h32 : j.val < 1650 then exact L3665919985.batch_ok_32 j (by omega) h32 x hx else
  if h33 : j.val < 1700 then exact L3665919985.batch_ok_33 j (by omega) h33 x hx else
  if h34 : j.val < 1750 then exact L3665919985.batch_ok_34 j (by omega) h34 x hx else
  if h35 : j.val < 1800 then exact L3665919985.batch_ok_35 j (by omega) h35 x hx else
  if h36 : j.val < 1850 then exact L3665919985.batch_ok_36 j (by omega) h36 x hx else
  if h37 : j.val < 1900 then exact L3665919985.batch_ok_37 j (by omega) h37 x hx else
  if h38 : j.val < 1950 then exact L3665919985.batch_ok_38 j (by omega) h38 x hx else
  if h39 : j.val < 2000 then exact L3665919985.batch_ok_39 j (by omega) h39 x hx else
  if h40 : j.val < 2050 then exact L3665919985.batch_ok_40 j (by omega) h40 x hx else
  if h41 : j.val < 2100 then exact L3665919985.batch_ok_41 j (by omega) h41 x hx else
  if h42 : j.val < 2150 then exact L3665919985.batch_ok_42 j (by omega) h42 x hx else
  if h43 : j.val < 2200 then exact L3665919985.batch_ok_43 j (by omega) h43 x hx else
  if h44 : j.val < 2250 then exact L3665919985.batch_ok_44 j (by omega) h44 x hx else
  if h45 : j.val < 2300 then exact L3665919985.batch_ok_45 j (by omega) h45 x hx else
  exact L3665919985.batch_ok_46 j (by omega) j.isLt x hx

/-- **End-to-end kernel proof of `LocalAuto1.mainEstimate_3665919985`**. -/
theorem mainEstimate_3665919985_proved : mainEstimate_3665919985 :=
  SB3665919985.bank_bridge_3665919985 (fun x hx => CT3665919985.coverTree_covers all_leaves x hx)

#print axioms mainEstimate_3665919985_proved

end RT3665919985
end T11Pilot
end NLI6
end Kepler.Text.TaylorSecond
