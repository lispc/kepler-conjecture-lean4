/-
Kepler.Text.TaylorSecond.Hess829.NegCtlA — lane `829-hessian-dag-w1` (2026-12-03).

Negative controls for the arm-B2 (shared atom environment) checker:

* `negctlA_sqrt`: every sqrt bracket shrunk to a point — rejected;
* `negctlA_guard`: the sub-0 root box — rejected;
* `negctlA_wrongnode`: the environment with `q2T0` replaced by the mutated
  table (wrong DAG node) — the lookup of `q2T 0` fails and the checker
  REJECTS (no silent fallthrough);
* `negctlA_correct`: an environment storing a wrong VALUE for `q2T0`
  violates the `Correct` side condition — the soundness theorem is
  inapplicable to it (the guard that keeps wrong values out of the trust
  base).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.Hess829.NegCtl
import Kepler.Text.TaylorSecond.Hess829.Leaf0A

namespace Kepler.Text.TaylorSecond
namespace Hess829

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet

set_option autoImplicit false
set_option maxRecDepth 64000

/-- **Negative control (sqrt bracket), arm B2**: rejected. -/
theorem negctlA_sqrt :
    checkLeafA leafBox boxTabs ptTabs tamperedBrackets = none := by
  decide +kernel

/-- **Negative control (guard), arm B2**: the root box is rejected. -/
theorem negctlA_guard :
    checkLeafA rootBox boxTabs ptTabs leafBrackets = none := by
  decide +kernel

/-- The box atom list with `q2T0` replaced by the mutated table. -/
def boxTabsMut : List Poly6 :=
  boxTabs.map fun t => if polyBeq t q2T0 then q2T0mut else t

/-- **Negative control (wrong node), arm B2**: with the mutated table in the
environment, the genuine `q2T 0` atom is not found and the checker rejects. -/
theorem negctlA_wrongnode :
    checkLeafA leafBox boxTabsMut ptTabs leafBrackets = none := by
  decide +kernel

/-- A wrong-value environment. -/
def envBad : AtomEnv := [(q2T0, pevT1 leafBox deltaT)]

/-- **Negative control (wrong value)**: the wrong-value environment violates
`Correct`, so no soundness statement applies to it. -/
theorem negctlA_correct : ¬ AtomEnv.Correct envBad leafBox := by
  intro h
  have h1 : (q2T0, pevT1 leafBox deltaT) ∈ envBad := by simp [envBad]
  have h2 := h q2T0 _ h1
  have h3 : pevT1 leafBox deltaT ≠ pevT1 leafBox q2T0 := by decide +kernel
  exact h3 h2

#print axioms negctlA_sqrt
#print axioms negctlA_guard
#print axioms negctlA_wrongnode
#print axioms negctlA_correct

end Hess829
end Kepler.Text.TaylorSecond
