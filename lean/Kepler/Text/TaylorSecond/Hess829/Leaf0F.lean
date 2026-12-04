/-
Kepler.Text.TaylorSecond.Hess829.Leaf0F — lane `829-dyadic-backend-w1` (2026-12-04).

Same real closed leaf as `Leaf0`/`Leaf0S`; the checker is the Dyadic-backend
`checkLeafF`.  `leaf_checkF` replays the whole M4b computation in the kernel
over the Dyadic scan; `leaf_checkF_eq` records that the returned certificate
is **literally** the Phase-2 one (ub drift ≡ 0); `leaf0F_sound` is the
end-to-end leaf theorem — **statement identical** to `leaf0_sound`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.Hess829.CheckF
import Kepler.Text.TaylorSecond.Hess829.Leaf0S

namespace Kepler.Text.TaylorSecond
namespace Hess829

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet

set_option autoImplicit false
set_option maxRecDepth 64000

/-- **The kernel check, Dyadic backend**: the whole M4b leaf computation
closes over the Dyadic-fast shared atom environment. -/
theorem leaf_checkF :
    (checkLeafF leafBox boxTabs ptTabs leafBrackets).isSome = true := by
  decide +kernel

/-- The Dyadic leaf returns exactly the Phase-2 certificate (ub drift ≡ 0). -/
theorem leaf_checkF_eq :
    checkLeafF leafBox boxTabs ptTabs leafBrackets
      = checkLeafS leafBox boxTabs ptTabs leafBrackets :=
  checkLeafF_eq _ _ _ _

/-- **End-to-end leaf theorem (Dyadic backend)**: `f2 < 0` on the whole leaf
box. -/
theorem leaf0F_sound : ∀ x ∈ leafBox.set, f2F x < 0 := by
  cases h : checkLeafF leafBox boxTabs ptTabs leafBrackets with
  | none =>
      exfalso
      have h2 := leaf_checkF
      rw [h] at h2
      exact absurd h2 (by simp)
  | some cert =>
      obtain ⟨v, g2, H2, ub⟩ := cert
      exact checkLeafF_sound leafBox leafBox_pos leafBox_ne boxTabs ptTabs
        leafBrackets leafCoversOk v g2 H2 ub h

#print axioms leaf_checkF
#print axioms leaf_checkF_eq
#print axioms leaf0F_sound

end Hess829
end Kepler.Text.TaylorSecond
