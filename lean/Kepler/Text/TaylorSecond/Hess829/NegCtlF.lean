/-
Kepler.Text.TaylorSecond.Hess829.NegCtlF — lane `829-dyadic-backend-w1` (2026-12-04).

Negative controls for the Dyadic backend: corrupted certificates must be
rejected by the Dyadic checker exactly as by the baseline, and the directed
rounding itself is pinned by op-level controls (inward rounding and wrong
exponents are caught).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.Hess829.CheckF
import Kepler.Text.TaylorSecond.Hess829.Leaf0F
import Kepler.Text.TaylorSecond.Hess829.NegCtlS

namespace Kepler.Text.TaylorSecond
namespace Hess829

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet

set_option autoImplicit false
set_option maxRecDepth 64000

/-- **Negative control (sqrt bracket)**: a shrunk bracket is rejected. -/
theorem negctlF_sqrt :
    checkLeafF leafBox boxTabs ptTabs tamperedBrackets = none := by
  decide +kernel

/-- **Negative control (guard)**: the sub-0 root box is rejected. -/
theorem negctlF_guard :
    checkLeafF rootBox boxTabs ptTabs leafBrackets = none := by
  decide +kernel

/-- **Negative control (wrong node)**: the mutated table replaces `q2T0` in
the environment; the genuine atom is not found and the checker rejects. -/
theorem negctlF_wrongnode :
    checkLeafF leafBox boxTabsMut ptTabs leafBrackets = none := by
  decide +kernel

/-- **Negative control (wrong table in the scan)**: the Dyadic scan agrees
with the baseline on the mutated table too, and differs from the genuine
one. -/
theorem negctlF_coeff :
    pevT1SF leafBox q2T0mut = pevT1 leafBox q2T0mut
      ∧ pevT1SF leafBox q2T0mut ≠ pevT1 leafBox q2T0 := by
  constructor
  · exact pevT1SF_eq_pevT1 _ _
  · decide +kernel

/-- **Negative control (inward rounding)**: the product `2^-600` is not
grid-representable: its grid floor is `0` and its grid ceil is `1`, so an
inward-rounded "enclosure" `[2^-256, 0]` would exclude the true value — the
outward choice (floor for lo, ceil for hi) is forced. -/
theorem negctlF_inward :
    DY.gridFloor (DY.mul ⟨1, -300⟩ ⟨1, -300⟩) = 0
      ∧ DY.gridCeil (DY.mul ⟨1, -300⟩ ⟨1, -300⟩) = 1 := by
  decide +kernel

/-- **Negative control (wrong exponent)**: an off-by-one exponent in the
product doubles the value; the grid mantissa changes (`2^256 → 2^257`), so
the wrong-exponent backend is caught by the value equality. -/
theorem negctlF_exp :
    DY.gridFloor (DY.mul ⟨2 ^ 256, -256⟩ ⟨2 ^ 256, -256⟩) = 2 ^ 256
      ∧ DY.gridFloor ((DY.mul ⟨2 ^ 256, -256⟩ ⟨2 ^ 256, -256⟩).shiftUp 1)
        = 2 ^ 257 := by
  decide +kernel

#print axioms negctlF_sqrt
#print axioms negctlF_guard
#print axioms negctlF_wrongnode
#print axioms negctlF_coeff
#print axioms negctlF_inward
#print axioms negctlF_exp

end Hess829
end Kepler.Text.TaylorSecond
