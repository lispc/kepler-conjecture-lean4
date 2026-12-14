/-
Kepler 2.0 `S7` Tightened-Tame Definitions (`Kepler.Graphs.TameTight.Defs`).

Pure-additive definition layer on top of `Kepler.Graphs.Tame`:
- Zero edits to `Tame.lean` (so Tri/Quad/Hex require ZERO recompilation).
- `tameTightS7 g` shares a SINGLE weight function `w : Face → Nat` across
  legacy `admissible w g` AND the `S7` `r ≥ 1` vertex-squander lower bounds.
- `tameTightS7_imp_tame : tameTightS7 g → tame g` is a 1-line projection.

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`.
-/
import Kepler.Graphs.Tame
import Kepler.Graphs.StaticPeel.SquanderConsts

namespace Kepler.Graphs.TameTight
open Kepler.Graphs

/-- Predicate for faces of length ≤ 4 (triangles and quadrilaterals). -/
def triOrQuad (f : Face) : Bool := decide (f.vertices.length ≤ 4)

/-- Number of final pentagons meeting vertex `v`. -/
def pent (g : Graph) (v : Vertex) : Nat :=
  ((g.facesAt v).filter (fun f => f.final && f.vertices.length == 5)).length

/-- Number of final hexagons meeting vertex `v`. -/
def hex (g : Graph) (v : Vertex) : Nat :=
  ((g.facesAt v).filter (fun f => f.final && f.vertices.length == 6)).length

-- `squanderVertexS7` moved to `Kepler.Graphs.StaticPeel.SquanderConsts`.

/-- Additional `S7` triangle-only (`mode = 2`) vertex bounds for `r = 1`. -/
def admissibleTriS7 (w : Face → Nat) (g : Graph) : Prop :=
  (∀ v ∈ g.vertices, vertextype g v = (2, 0, 1) →
    1734 ≤ (((g.facesAt v).filter triangle).map w).sum) ∧
  (∀ v ∈ g.vertices, vertextype g v = (4, 0, 1) →
    535 ≤ (((g.facesAt v).filter triangle).map w).sum)

/-- Additional `S7` tri+quad (`|f| ≤ 4`, `mode = 3`) vertex bounds for `r ≥ 1`. -/
def admissibleTQS7 (w : Face → Nat) (g : Graph) : Prop :=
  (∀ v ∈ g.vertices, vertextype g v = (3, 1, 1) →
    3164 ≤ (((g.facesAt v).filter triOrQuad).map w).sum) ∧
  (∀ v ∈ g.vertices, vertextype g v = (2, 2, 1) →
    7667 ≤ (((g.facesAt v).filter triOrQuad).map w).sum) ∧
  (∀ v ∈ g.vertices, vertextype g v = (2, 1, 2) →
    2664 ≤ (((g.facesAt v).filter triOrQuad).map w).sum)

/-- Additional `S7` total-star (`mode = 1`) vertex bounds for all `(t, q, r5, r6)`. -/
def admissibleTotS7 (w : Face → Nat) (g : Graph) : Prop :=
  ∀ v ∈ g.vertices,
    squanderVertexS7 (tri g v) (quad g v) (pent g v) (hex g v) ≤ ((g.facesAt v).map w).sum

/-- Full `S7` admissibility extending `admissible w g` with the same weight function `w`. -/
def admissibleS7 (w : Face → Nat) (g : Graph) : Prop :=
  admissible w g ∧ admissibleTriS7 w g ∧ admissibleTQS7 w g ∧ admissibleTotS7 w g

/-- `S7` weight existence predicate. -/
def tame13aS7 (g : Graph) : Prop :=
  ∃ w : Face → Nat, admissibleS7 w g ∧ (g.faces.map w).sum < squanderTarget

/-- Tightened `S7` tameness predicate (pure-additive refinement of `tame`). -/
def tameTightS7 (g : Graph) : Prop :=
  tame9a g ∧ tame10 g ∧ tame11a g ∧ tame11b g ∧ tame12o g ∧ tame13aS7 g

/-- 1-line projection back to legacy `tame` (zero recompilation for Tri/Quad/Hex). -/
theorem tameTightS7_imp_tame {g : Graph} (h : tameTightS7 g) : tame g :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    let ⟨w, hw, hsum⟩ := h.2.2.2.2.2
    ⟨w, hw.1, hsum⟩⟩

end Kepler.Graphs.TameTight
