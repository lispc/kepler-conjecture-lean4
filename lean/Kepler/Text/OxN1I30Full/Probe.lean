/-
Kepler.Text.OxN1I30Full.Probe — lane `ox-n1_i30-full-w1` (2026-12-05).

**The final type-unification probe**: the proof term at the exact
`Nli.lean` statement surface (`Kepler.Assembly.nliOx3q1h_n1_i30`).
Compiled against the *existing* `Kepler.Nli.Assembly.Nli` olean
(the lane does not recompile `Nli.lean`).
-/
import Kepler.Nli.Assembly.Nli
import Kepler.Text.OxN1I30Full.Main

namespace Kepler.Text.OxN1I30Full

open Classical Metric Set
open Kepler.Geom Kepler.Text Kepler.Text.Fan

/-- The new proof has exactly the `Nli.lean` declaration type. -/
example : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (7 * h0 / 4 + 1 * hplus / 4) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (1 * h0 / 2 + 3 * hplus / 2) ≤ y4 → y4 ≤ (2 * hplus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + (-0.17025) * dihY y1 y2 y3 y4 y5 y6 + 0.094709 * y1 + 0.098535 * (y2 + y3 + y5 + y6) + (-0.692034) > 0) :=
  nliOx3q1h_n1_i30_proof

end Kepler.Text.OxN1I30Full
