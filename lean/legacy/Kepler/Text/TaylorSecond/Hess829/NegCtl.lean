/-
Kepler.Text.TaylorSecond.Hess829.NegCtl — lane `829-hessian-lean-w1` (2026-12-03).

Negative controls (the checker must REJECT corrupted certificates):

* `negctl_sqrt`: the leaf certificate with the `√Δ` bracket shrunk below
  validity is rejected (`checkLeaf = none`);
* `negctl_guard`: the sub-0 ROOT box (where the Δ-guard fails) is rejected;
* `negctl_coeff`: a mutated `Q2` coefficient breaks the L-M4.4 identity
  (so the identity layer cannot be instantiated for the mutated table).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.Hess829.Leaf0

namespace Kepler.Text.TaylorSecond
namespace Hess829

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet

set_option autoImplicit false

/-- The leaf bracket list with EVERY bracket's upper end collapsed to its
lower end (all invalid as square brackets). -/
def tamperedBrackets : List QI :=
  leafBrackets.map (fun b => ⟨b.lo, b.lo⟩)

/-- **Negative control (sqrt bracket)**: rejected. -/
theorem negctl_sqrt : checkLeaf leafBox tamperedBrackets = none := by
  decide +kernel

/-- The sub-0 root box (guard fails there). -/
def rootBox : QBox :=
  ⟨![(⟨4, 0⟩ : QR), ⟨4, 0⟩, ⟨4, 0⟩, ⟨6469, 1249⟩, ⟨90601, 9999⟩, ⟨4, 0⟩],
    ![(⟨6469, 1249⟩ : QR), ⟨6469, 1249⟩, ⟨6469, 1249⟩, ⟨3969, 624⟩,
      ⟨423903, 39999⟩, ⟨3969, 624⟩]⟩

/-- **Negative control (guard)**: the root box is rejected. -/
theorem negctl_guard : checkLeaf rootBox leafBrackets = none := by
  decide +kernel

/-- The mutated Q2 table (first coefficient of `q2T0` raised by 1). -/
def q2T0mut : Poly6 :=
  match q2T0 with
  | (e, c) :: rest => (e, c.add ⟨1, 0⟩) :: rest
  | [] => []

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8000 in
/-- **Negative control (coefficient)**: the mutated Q2 breaks the L-M4.4
identity at the rational test point `(4,4,4,4,9,4)`. -/
theorem negctl_coeff :
    ¬ (∀ x : Fin 6 → ℝ, Ef 0 (slotY2 0) x
        = x (ax 0) * uaf 0 x * Poly6.eval q2T0mut x) := by
  intro h
  have h0 := h (fun i => if i = 4 then 9 else 4)
  simp [Ef, Pjf, Pf, Df, dD, d4f, dd4f, uaf, ax, slotY2, d4T, d4T0, uaT,
    uaT0, q2T0mut, q2T0, deltaT, Poly6.eval, Poly6.pdiff, mval, e6, qR,
    QR.mul, QR.add, QR.toQ] at h0
  norm_num at h0

#print axioms negctl_sqrt
#print axioms negctl_guard
#print axioms negctl_coeff

end Hess829
end Kepler.Text.TaylorSecond
