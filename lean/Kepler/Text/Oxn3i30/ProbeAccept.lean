/-
Kepler.Text.Oxn3i30.ProbeAccept — lane `ox-v4-n3i30-close-w1` (2026-12-09).

**Acceptance probe**: the new proof has exactly the `Nli.lean` declaration
type, and the *island* symbol `Kepler.Assembly.nliOx3q1h_n3_i30` (compiled
from the wired `Nli.lean`) reports its axioms.
-/
import Kepler.Nli.Assembly.Nli
import Kepler.Text.Oxn3i30.Main

namespace Kepler.Text.Oxn3i30.ProbeAccept

open Classical Metric Set
open Kepler.Geom Kepler.Text Kepler.Text.Fan
open Kepler.Text.TaylorSecond.NLI6

/-- The new proof has exactly the `Nli.lean` declaration type. -/
example : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (7 * h0 / 4 + 1 * hplus / 4) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4 + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.17025) * dihY y1 y2 y3 y4 y5 y6 + 0.009749 * y1 + 0.098535 * (y2 + y3 + y5 + y6) + (-0.568591) > 0) :=
  Kepler.Text.Oxn3i30.Main.nliOx3q1h_n3_i30_proof

-- Acceptance: the wired island symbol depends only on the standard three.
#print axioms Kepler.Assembly.nliOx3q1h_n3_i30

end Kepler.Text.Oxn3i30.ProbeAccept
