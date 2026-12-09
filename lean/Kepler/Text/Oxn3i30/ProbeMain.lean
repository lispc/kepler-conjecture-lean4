import Kepler.Text.Oxn3i30.Boxes
import Kepler.Text.Oxn3i30.LeafG00B0
import Kepler.Nli.Banks.Rest.NliBanks17

namespace Kepler.Text.Oxn3i30.ProbeMain

open Classical Metric Set
open Kepler.Geom Kepler.Text Kepler.Text.Fan
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.Wt0Jet (QR QR.toQ)

set_option autoImplicit false
set_option maxHeartbeats 0

example (hroot : ∀ x, bN000.mem x → 0 < oxGenF 1 0 (-0.17025) 0.009749 0.098535 (-0.568591) x) :
    (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (7 * h0 / 4 + 1 * hplus / 4) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4 + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.17025) * dihY y1 y2 y3 y4 y5 y6 + 0.009749 * y1 + 0.098535 * (y2 + y3 + y5 + y6) + (-0.568591) > 0) := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hmn := Kepler.NliBanks17.nb17_hminus_bounds
  have hm2 : ((2 : ℝ) * hminus) ≤ ((2.4636 : ℝ)) :=
    le_trans (mul_le_mul_of_nonneg_left hmn.2 (by norm_num : (0 : ℝ) ≤ (2 : ℝ))) (by norm_num)
  have hm4 : ((1 : ℝ) * hminus / 4 + 7 / 4) ≤ ((2.05794 : ℝ)) := by
    have h := le_trans (add_le_add_left (div_le_div_of_nonneg_right hmn.2 (by norm_num : (0 : ℝ) ≤ (4 : ℝ))) (7 / 4)) (by norm_num : ((1.23176 : ℝ) / 4 + 7 / 4) ≤ ((2.05794 : ℝ)))
    simpa using h
  have hc : h0 = ((1.26 : ℝ)) := rfl
  have hp : hplus = ((1.3254 : ℝ)) := rfl
  have e2 : ((2 : ℝ) * h0) = ((2.52 : ℝ)) := by rw [hc]; norm_num
  have e7 : ((7 : ℝ) * h0 / 4 + 1 * hplus / 4) = ((2.53635 : ℝ)) := by rw [hc, hp]; norm_num
  have b0l : ((2.52 : ℝ)) ≤ y1 := le_trans (le_of_eq e2.symm) h1l
  have b0h : y1 ≤ ((2.53635 : ℝ)) := le_trans h1h (le_of_eq e7)
  have b1h : y2 ≤ ((2.4636 : ℝ)) := le_trans h2h hm2
  have b2h : y3 ≤ ((2.4636 : ℝ)) := le_trans h3h hm2
  have b3h : y4 ≤ ((2.05794 : ℝ)) := le_trans h4h hm4
  have b4h : y5 ≤ ((2.4636 : ℝ)) := le_trans h5h hm2
  have b5h : y6 ≤ ((2.4636 : ℝ)) := le_trans h6h hm2
  have hpt : bN000.mem (fun i => ![y1, y2, y3, y4, y5, y6] i) := by
    intro i
    fin_cases i <;>
      simp [bN000, Kepler.Text.TaylorSecond.NLI6.Pilot.mkBox, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, QR.toQ] <;>
      norm_num <;> constructor <;> (norm_num at *; assumption)
  have h := hroot (fun i => ![y1, y2, y3, y4, y5, y6] i) hpt
  simpa [oxGenF] using h

end Kepler.Text.Oxn3i30.ProbeMain
