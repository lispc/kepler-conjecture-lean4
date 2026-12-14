/-
Kepler.Text.PolyAuto1 — `cyclicSet` definition (slimmed from 370 L; unused HOL
translation/linear invariance boilerplate pruned).
-/
import Kepler.Text.Fan

namespace Kepler.Text

open Kepler.Geom

/-- HOL `cyclic_set W v w` (polyhedron.hl:126). -/
def cyclicSet (W : Set V3) (v w : V3) : Prop :=
  v ≠ w ∧ W.Finite ∧
    (∀ p ∈ W, ∀ q ∈ W, ∀ h : ℝ, p - q = h • (v - w) → p = q) ∧
    W ∩ affineSpan ℝ ({v, w} : Set V3) = ∅

theorem CYCLIC_SET (W : Set V3) (v w : V3) :
    cyclicSet W v w ↔ v ≠ w ∧ W.Finite ∧
      (∀ p ∈ W, ∀ q ∈ W, ∀ h : ℝ, p - q = h • (v - w) → p = q) ∧
      W ∩ affineSpan ℝ ({v, w} : Set V3) = ∅ :=
  Iff.rfl

end Kepler.Text
