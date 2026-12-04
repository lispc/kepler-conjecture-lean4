/-
Kepler.Text.TaylorSecond.Hess829.Leaf0S — lane `829-hessian-dag-w1` (2026-12-03),
Phase 2 (polynomial-evaluation specialization over the shared atom
environment).

Same real closed leaf as `Leaf0`; coverage reuses `leafCoversOk` (the
specialized environment is literally equal to the Phase-1 environment);
`leaf_checkS` replays the M4b computation in the kernel;
`leaf0S_sound` is the end-to-end leaf theorem — **statement identical** to
`leaf0_sound`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.Hess829.PevS
import Kepler.Text.TaylorSecond.Hess829.Leaf0A

namespace Kepler.Text.TaylorSecond
namespace Hess829

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet

set_option autoImplicit false
set_option maxRecDepth 64000

/-- **The kernel check, Phase 2**: the whole M4b leaf computation closes over
the degree-specialized, sign-fast-pathed shared environment. -/
theorem leaf_checkS :
    (checkLeafS leafBox boxTabs ptTabs leafBrackets).isSome = true := by
  decide +kernel

/-- **End-to-end leaf theorem (Phase 2)**: `f2 < 0` on the whole leaf box. -/
theorem leaf0S_sound : ∀ x ∈ leafBox.set, f2F x < 0 := by
  cases h : checkLeafS leafBox boxTabs ptTabs leafBrackets with
  | none =>
      exfalso
      have h2 := leaf_checkS
      rw [h] at h2
      exact absurd h2 (by simp)
  | some cert =>
      obtain ⟨v, g2, H2, ub⟩ := cert
      exact checkLeafS_sound leafBox leafBox_pos leafBox_ne boxTabs ptTabs
        leafBrackets leafCoversOk v g2 H2 ub h

#print axioms leaf0S_sound

end Hess829
end Kepler.Text.TaylorSecond
