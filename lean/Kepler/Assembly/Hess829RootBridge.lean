/-
Kepler.Assembly.Hess829RootBridge — lane `829-root-bridge-w1` (2026-12-04).

The statement-level cover interface for `lpIneqStatement_099` (`8293089898`):
a pointwise cover of the x-space root box by the f1/f2 branches (with the
dihedral guard on the f2 side) implies the literal LP statement.

The cover payload `Cover829` and the box map `sq_mem_rootBox829` live in
`Kepler.Text.TaylorSecond.Hess829.RootBridge` (Text side, no Assembly
import); this module only wires them to the Assembly registry statement
`lpIneqStatement_099` (`LpIneqProps.lean:1162`).  Leaf fields, the 333-subbox
split tree and the `nliLp_8293089898` wiring are out of scope (orchestrator).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Assembly.LpIneqProps
import Kepler.Text.TaylorSecond.Hess829.RootBridge

namespace Kepler.Assembly

open Kepler.Text
open Kepler.Text.TaylorSecond.Hess829

set_option autoImplicit false

/-- **Cover interface for `lpIneqStatement_099`**: if every point of the
x-space root box is either in the f1 branch (`f1F < 0`) or in the f2 branch
(`f2F < 0`) with the dihedral guard `GoodAll`, then the LP statement holds.

The guard is part of the payload, not an extra hypothesis: the root box
contains `Δ ≤ 0` points (sub-0 `negctl_guard`), where `f2F` carries no
`taum` meaning, so `f2F < 0` alone cannot imply `taum > −0.026`. -/
theorem lpIneq099_of_cover
    (hcover : ∀ x : Fin 6 → ℝ, x ∈ rootBox829.set → Cover829 x) :
    lpIneqStatement_099 := by
  intro y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6
  have hmem : sq ![y1, y2, y3, y4, y5, y6] ∈ rootBox829.set :=
    sq_mem_rootBox829 h1 h2 h3 h4 h5 h6
  rcases hcover (sq ![y1, y2, y3, y4, y5, y6]) hmem with hf1 | ⟨hf2, hg⟩
  · exact Or.inl ((f1_bridge ![y1, y2, y3, y4, y5, y6]).mpr hf1)
  · have hy1 : (0 : ℝ) < y1 := by linarith [h1.1]
    have hy2 : (0 : ℝ) < y2 := by linarith [h2.1]
    have hy3 : (0 : ℝ) < y3 := by linarith [h3.1]
    exact Or.inr ((f2_bridge ![y1, y2, y3, y4, y5, y6] hg hy1 hy2 hy3).mp hf2)

#print axioms lpIneq099_of_cover

end Kepler.Assembly
