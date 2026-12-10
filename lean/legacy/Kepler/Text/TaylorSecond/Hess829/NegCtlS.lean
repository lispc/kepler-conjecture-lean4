/-
Kepler.Text.TaylorSecond.Hess829.NegCtlS — lane `829-hessian-dag-w1` (2026-12-03),
Phase 2 negative controls: corrupted certificates must be rejected by the
specialized checker exactly as by the baseline.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.Hess829.NegCtlA
import Kepler.Text.TaylorSecond.Hess829.Leaf0S

namespace Kepler.Text.TaylorSecond
namespace Hess829

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet

set_option autoImplicit false
set_option maxRecDepth 64000

/-- **Negative control (sqrt bracket), Phase 2**: rejected. -/
theorem negctlS_sqrt :
    checkLeafS leafBox boxTabs ptTabs tamperedBrackets = none := by
  decide +kernel

/-- **Negative control (guard), Phase 2**: the sub-0 root box is rejected. -/
theorem negctlS_guard :
    checkLeafS rootBox boxTabs ptTabs leafBrackets = none := by
  decide +kernel

/-- **Negative control (wrong node), Phase 2**: the mutated table replaces
`q2T0` in the environment; the genuine atom is not found and the checker
rejects. -/
theorem negctlS_wrongnode :
    checkLeafS leafBox boxTabsMut ptTabs leafBrackets = none := by
  decide +kernel

/-- **Negative control (wrong table in the scan)**: a mutated `q2T0` changes
the specialized evaluation (the fast paths do not erase table content) —
the specialized and baseline atom evaluations agree on the mutated table
too, and differ from the genuine one. -/
theorem negctlS_coeff :
    pevT1S leafBox q2T0mut = pevT1 leafBox q2T0mut
      ∧ pevT1S leafBox q2T0mut ≠ pevT1 leafBox q2T0 := by
  constructor
  · exact pevT1S_eq _ _
  · decide +kernel

#print axioms negctlS_sqrt
#print axioms negctlS_guard
#print axioms negctlS_wrongnode
#print axioms negctlS_coeff

end Hess829
end Kepler.Text.TaylorSecond
