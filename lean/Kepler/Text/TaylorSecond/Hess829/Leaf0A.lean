/-
Kepler.Text.TaylorSecond.Hess829.Leaf0A — lane `829-hessian-dag-w1` (2026-12-03).

Arm B2 (shared atom environment) on the same real closed leaf as `Leaf0`:
coverage of the concrete environment is discharged by `decide`;
`leaf_checkA` replays the M4b computation over the shared environment in the
kernel; `leaf0A_sound` is the end-to-end leaf theorem — **statement
identical** to `leaf0_sound`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.Hess829.DagA
import Kepler.Text.TaylorSecond.Hess829.Leaf0

namespace Kepler.Text.TaylorSecond
namespace Hess829

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet

set_option autoImplicit false
set_option maxRecDepth 64000

/-- The concrete atom environments cover every evaluated AST. -/
theorem leafCoversOk : CoversOk leafBox boxTabs ptTabs := by
  decide

/-- **The kernel check, arm B2**: the whole M4b leaf computation closes over
the shared atom environment. -/
theorem leaf_checkA :
    (checkLeafA leafBox boxTabs ptTabs leafBrackets).isSome = true := by
  decide +kernel

/-- **End-to-end leaf theorem (arm B2)**: `f2 < 0` on the whole leaf box. -/
theorem leaf0A_sound : ∀ x ∈ leafBox.set, f2F x < 0 := by
  cases h : checkLeafA leafBox boxTabs ptTabs leafBrackets with
  | none =>
      exfalso
      have h2 := leaf_checkA
      rw [h] at h2
      exact absurd h2 (by simp)
  | some cert =>
      obtain ⟨v, g2, H2, ub⟩ := cert
      exact checkLeafA_sound leafBox leafBox_pos leafBox_ne boxTabs ptTabs
        leafBrackets leafCoversOk v g2 H2 ub h

#print axioms leaf0A_sound

end Hess829
end Kepler.Text.TaylorSecond
