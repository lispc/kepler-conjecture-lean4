import Kepler.Text.Oxn3i30.Boxes
import Kepler.Text.Oxn3i30.LeafG00B0
import Kepler.Nli.Banks.Rest.NliBanks17

namespace Kepler.Text.Oxn3i30.ProbeBox

open Kepler.Text Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.Wt0Jet (QR QR.toQ)

set_option autoImplicit false

example (y1 y2 y3 y4 y5 y6 : ℝ)
    (b0l : ((2.52 : ℝ)) ≤ y1) (b0h : y1 ≤ ((2.53635 : ℝ)))
    (b1l : ((2 : ℝ)) ≤ y2) (b1h : y2 ≤ ((2.4636 : ℝ)))
    (b2l : ((2 : ℝ)) ≤ y3) (b2h : y3 ≤ ((2.4636 : ℝ)))
    (b3l : ((2 : ℝ)) ≤ y4) (b3h : y4 ≤ ((2.05794 : ℝ)))
    (b4l : ((2 : ℝ)) ≤ y5) (b4h : y5 ≤ ((2.4636 : ℝ)))
    (b5l : ((2 : ℝ)) ≤ y6) (b5h : y6 ≤ ((2.4636 : ℝ)))
    : bN000.mem (fun i => ![y1, y2, y3, y4, y5, y6] i) := by
  intro i
  fin_cases i <;>
    simp [bN000, Kepler.Text.TaylorSecond.NLI6.Pilot.mkBox, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, QR.toQ] <;>
    norm_num <;> constructor <;> (norm_num at *; assumption)

end Kepler.Text.Oxn3i30.ProbeBox
