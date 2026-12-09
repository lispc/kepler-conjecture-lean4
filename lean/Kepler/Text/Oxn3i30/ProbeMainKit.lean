import Kepler.Text.Oxn3i30.LeafG00B0
import Kepler.Nli.Banks.Rest.NliBanks17

namespace Kepler.Text.Oxn3i30.ProbeMainKit

open Kepler.Text

set_option autoImplicit false

theorem p1 : ((2 : ℝ) * hminus) ≤ ((2.4636 : ℝ)) :=
  le_trans (mul_le_mul_of_nonneg_right Kepler.NliBanks17.nb17_hminus_bounds.2 (by norm_num)) (by norm_num)

theorem p2 : ((hminus / 4 + 7 / 4)) ≤ ((2.05794 : ℝ)) :=
  le_trans (add_le_add_right (div_le_div_of_nonneg_right Kepler.NliBanks17.nb17_hminus_bounds.2 (by norm_num)) (7 / 4)) (by norm_num)

example : ((2 : ℝ) * hminus) = (hminus + hminus) := by ring

end Kepler.Text.Oxn3i30.ProbeMainKit
