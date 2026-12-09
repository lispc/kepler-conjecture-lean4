/-
Kepler.Text.TaylorSecond.NLI6.T11Pilot.RT7903347843 — lane `t11-boxb-batchA-fleet-w1` (2026-12-08).

End-to-end kernel assembly for T11 B-farm `7903347843` (687 leaves, 14 packed K2T batches): `mainEstimate_7903347843_proved`.
Trust: pure proof terms; no trust-bypassing declarations.
-/

import Kepler.Text.TaylorSecond.NLI6.T11Pilot.CT7903347843
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB7903347843B0
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB7903347843B1
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB7903347843B2
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB7903347843B3
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB7903347843B4
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB7903347843B5
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB7903347843B6
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB7903347843B7
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB7903347843B8
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB7903347843B9
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB7903347843B10
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB7903347843B11
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB7903347843B12
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.LB7903347843B13

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot
namespace RT7903347843

open Kepler.Text

set_option autoImplicit false
set_option maxRecDepth 8000

theorem all_leaves (j : Fin 687) (x : Fin 6 → ℝ) (hx : (CT7903347843.leafB j).mem x) : SB7903347843.bankP x := by
  if h0 : j.val < 50 then exact L7903347843.batch_ok_0 j (by omega) h0 x hx else
  if h1 : j.val < 100 then exact L7903347843.batch_ok_1 j (by omega) h1 x hx else
  if h2 : j.val < 150 then exact L7903347843.batch_ok_2 j (by omega) h2 x hx else
  if h3 : j.val < 200 then exact L7903347843.batch_ok_3 j (by omega) h3 x hx else
  if h4 : j.val < 250 then exact L7903347843.batch_ok_4 j (by omega) h4 x hx else
  if h5 : j.val < 300 then exact L7903347843.batch_ok_5 j (by omega) h5 x hx else
  if h6 : j.val < 350 then exact L7903347843.batch_ok_6 j (by omega) h6 x hx else
  if h7 : j.val < 400 then exact L7903347843.batch_ok_7 j (by omega) h7 x hx else
  if h8 : j.val < 450 then exact L7903347843.batch_ok_8 j (by omega) h8 x hx else
  if h9 : j.val < 500 then exact L7903347843.batch_ok_9 j (by omega) h9 x hx else
  if h10 : j.val < 550 then exact L7903347843.batch_ok_10 j (by omega) h10 x hx else
  if h11 : j.val < 600 then exact L7903347843.batch_ok_11 j (by omega) h11 x hx else
  if h12 : j.val < 650 then exact L7903347843.batch_ok_12 j (by omega) h12 x hx else
  exact L7903347843.batch_ok_13 j (by omega) j.isLt x hx

/-- **End-to-end kernel proof of `LocalAuto1.mainEstimate_7903347843`**. -/
theorem mainEstimate_7903347843_proved : mainEstimate_7903347843 :=
  SB7903347843.bank_bridge_7903347843 (fun x hx => CT7903347843.coverTree_covers all_leaves x hx)

#print axioms mainEstimate_7903347843_proved

end RT7903347843
end T11Pilot
end NLI6
end Kepler.Text.TaylorSecond
