/-
Kepler.Nli.LpCompact.CloseW1Free — Six 0-Leaf Cross-Family & Pilot Closures for Wave W1:
  1. `lpW1_2390583444` (`lpIneqStatement_021`) ← `NegCtlFlat56.pilot_flat56_nliLp_2390583444`
  2. `lpW1_6988401556` (`lpIneqStatement_076`) ← `T11Direct.CloseAll.mainEstimate_5541487347_proved` (S3 cyclic perm)
  3. `lpW1_9563139965_f` (`lpIneqStatement_091`) ← `T11Direct.CloseAll.mainEstimate_9563139965_f_proved`
  4. `lpW1_9563139965_e` (`lpIneqStatement_092`) ← `T11Direct.CloseAll.mainEstimate_9563139965_e_proved`
  5. `lpW1_9563139965_d` (`lpIneqStatement_093`) ← `T11Direct.CloseAll.mainEstimate_9563139965_d_proved` (W3 2,746L bonus!)
  6. `lpW1_3862621143_back` (`lpIneqStatement_096`) ← `T11Direct.CloseAll.mainEstimate_3603097872_proved` + `deltaY > 0`

Trust: zero `sorry` / `admit` / `axiom` / `native_decide`.
-/
import Kepler.Assembly.LpIneqProps
import Kepler.Nli.Engines.LpCompact.NegCtlFlat56
import Kepler.Nli.T11Direct.CloseAll
import Kepler.Nli.LpCompact.CloseW1Helpers

namespace Kepler.Nli.LpCompact.CloseW1

open Kepler.Text
open Kepler.Assembly (lpIneqStatement_021 lpIneqStatement_076 lpIneqStatement_091
  lpIneqStatement_092 lpIneqStatement_093 lpIneqStatement_096)

set_option autoImplicit false
set_option maxHeartbeats 400000

/-- 1. `nliLp_2390583444` (`lpIneqStatement_021`): verbatim from landed `Flat56` pilot. -/
theorem lpW1_2390583444 : lpIneqStatement_021 :=
  Kepler.Nli.Engines.LpCompact.NegCtlFlat56.pilot_flat56_nliLp_2390583444

/-- 2. `nliLp_6988401556` (`lpIneqStatement_076`): S3 cyclic twin of closed `mainEstimate_5541487347`. -/
theorem lpW1_6988401556 : lpIneqStatement_076 := by
  intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
  have h20 : (2.0 : ℝ) = 2 := by norm_num
  rw [h20] at hy1 hy2 hy3 hy5 hy6
  rw [taum_cyc y1 y2 y3 y4 y5 y6]
  exact Kepler.Nli.T11Direct.CloseAll.mainEstimate_5541487347_proved
    y2 y3 y1 y5 y6 y4 hy2.1 hy2.2 hy3.1 hy3.2 hy1.1 hy1.2 hy5.1 hy5.2 hy6.1 hy6.2 hy4.1 hy4.2

/-- 3. `nliLp_9563139965_f` (`lpIneqStatement_091`): verbatim match to closed `mainEstimate_9563139965_f`. -/
theorem lpW1_9563139965_f : lpIneqStatement_091 := by
  intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
  exact Kepler.Nli.T11Direct.CloseAll.mainEstimate_9563139965_f_proved
    y1 y2 y3 y4 y5 y6 hy1.1 hy1.2 hy2.1 hy2.2 hy3.1 hy3.2 hy4.1 hy4.2 hy5.1 hy5.2 hy6.1 hy6.2

/-- 4. `nliLp_9563139965_e` (`lpIneqStatement_092`): verbatim match to closed `mainEstimate_9563139965_e`. -/
theorem lpW1_9563139965_e : lpIneqStatement_092 := by
  intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
  exact Kepler.Nli.T11Direct.CloseAll.mainEstimate_9563139965_e_proved
    y1 y2 y3 y4 y5 y6 hy1.1 hy1.2 hy2.1 hy2.2 hy3.1 hy3.2 hy4.1 hy4.2 hy5.1 hy5.2 hy6.1 hy6.2

/-- 5. `nliLp_9563139965_d` (`lpIneqStatement_093`): verbatim match to closed `mainEstimate_9563139965_d` (0-leaf W3 bonus!). -/
theorem lpW1_9563139965_d : lpIneqStatement_093 := by
  intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
  exact Kepler.Nli.T11Direct.CloseAll.mainEstimate_9563139965_d_proved
    y1 y2 y3 y4 y5 y6 hy1.1 hy1.2 hy2.1 hy2.2 hy3.1 hy3.2 hy4.1 hy4.2 hy5.1 hy5.2 hy6.1 hy6.2

/-- 6. `nliLp_3862621143_back` (`lpIneqStatement_096`): 0-leaf from closed `mainEstimate_3603097872` + `deltaY > 0`. -/
theorem lpW1_3862621143_back : lpIneqStatement_096 := by
  intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
  have hh0 : (2 : ℝ) * h0 = (2.52 : ℝ) := by unfold h0; norm_num
  have h252 : (2.52 : ℝ) = 63 / 25 := by norm_num
  have h301 : (3.01 : ℝ) = 301 / 100 := by norm_num
  have h20 : (2.0 : ℝ) = 2 := by norm_num
  rw [hh0] at hy1 hy2 hy3 hy5 hy6
  have hd : 0 < deltaY y1 y2 y3 y4 y5 y6 :=
    deltaY_pos_252_301_4
      ⟨hy1.1, by linarith [hy1.2, h252]⟩ ⟨hy2.1, by linarith [hy2.2, h252]⟩
      ⟨hy3.1, by linarith [hy3.2, h252]⟩ ⟨hy4.1, by linarith [hy4.2, h301]⟩
      ⟨hy5.1, by linarith [hy5.2, h252]⟩ ⟨hy6.1, by linarith [hy6.2, h252]⟩
  have h360 := Kepler.Nli.T11Direct.CloseAll.mainEstimate_3603097872_proved
    y1 y2 y3 y4 y5 y6 hy1.1 hy1.2 (by linarith [hy2.1, h20]) hy2.2 hy3.1 hy3.2 hy4.1 hy4.2 hy5.1 hy5.2 hy6.1 hy6.2
  rcases h360 with htaum | hneg
  · have htame : tameTableD 2 1 = 103 / 1000 := by unfold tameTableD; norm_num
    have hl1 : (0.1 : ℝ) = 1 / 10 := by norm_num
    have hl2 : (0.11 : ℝ) = 11 / 100 := by norm_num
    rw [htame]; rw [hl1, hl2, h301] at htaum
    linarith [hy4.2, h301]
  · linarith

end Kepler.Nli.LpCompact.CloseW1
