/-
Kepler.Text.TaylorCert.QAL0000Cover — lane `qitnpea-align-assembly-w1` (2026-12-03).

`G4Leaf` instance for the tag-10 fleet leaf `L0000` (the Phase-1 leaf) and the
one-leaf cover-tree instance: the assembly skeleton's leaf interface is
discharged by `QAL0000Leaf.L0000LocalBank`.

`L0000CoverLo/Hi` are the leaf's box in `ℚ` (the certificate's own
`(L0000Lo i).toQ` values), so `boxMem L0000CoverLo L0000CoverHi x` is exactly
the certificate box `x ∈ L0000Ctx.D`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorCert.QACoverAssembly
import Kepler.Text.TaylorCert.QAL0000Leaf

namespace Kepler.Text.QitnpeaAlign

open Kepler.Text
open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The leaf box in `ℚ`. -/
def L0000CoverLo : Fin 6 → ℚ := fun i => (L0000Lo i).toQ

/-- The leaf box in `ℚ` (upper corner). -/
def L0000CoverHi : Fin 6 → ℚ := fun i => (L0000Hi i).toQ

theorem L0000CoverMem_iff {x : Fin 6 → ℝ} :
    boxMem L0000CoverLo L0000CoverHi x ↔ x ∈ L0000Ctx.D := Iff.rfl

/-- **The `L0000` cover leaf**: its box plus `L0000LocalBank` as the γ4 leaf
obligation. -/
noncomputable def L0000Leaf : G4Leaf where
  lo := L0000CoverLo
  hi := L0000CoverHi
  hpos := fun x hx hs => L0000LocalBank (L0000CoverMem_iff.mp hx) hs

/-- The one-leaf cover tree for `L0000`. -/
noncomputable def L0000Tree : CoverTree := .leaf L0000Leaf

theorem L0000Tree_ok : L0000Tree.ok := trivial

/-- The leaf's contribution in the assembly's shape. -/
theorem L0000Tree_leaf_pos {x : Fin 6 → ℝ}
    (hx : boxMem L0000Tree.boxLo L0000Tree.boxHi x) (hs : stmtBox x) :
    gamma4fgcy (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) lmfun / 2 > 0.0057 :=
  L0000Leaf.hpos x hx hs

#print axioms L0000CoverMem_iff
#print axioms L0000Leaf
#print axioms L0000Tree_ok
#print axioms L0000Tree_leaf_pos

end Kepler.Text.QitnpeaAlign
