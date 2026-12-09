import Kepler.Text.Oxn3i30.LeafG00B0
import Kepler.Nli.Banks.Rest.NliBanks17

namespace Kepler.Text.Oxn3i30.ProbeFin

open Kepler.Text Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.Oxn3i30.LeafG00B0
open Kepler.Text.TaylorSecond.Wt0Jet (QR QR.toQ)

set_option autoImplicit false

example (y1 y2 : ℝ) (hb1 : ((2.52 : ℝ)) ≤ y1) (hb2 : ((2 : ℝ)) ≤ y2) : b001.mem (fun i => ![y1, y2, y2, y2, y2, y2] i) := by
  intro i
  fin_cases i <;>
    simp [b001, L001_lo, L001_hi, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, QR.toQ] <;>
    norm_num <;> constructor <;> (norm_num at *; assumption)

example (a b : ℝ) (e : a = b) (h : b ≤ (3 : ℝ)) : a ≤ (3 : ℝ) := le_trans (le_of_eq e) h

end Kepler.Text.Oxn3i30.ProbeFin
