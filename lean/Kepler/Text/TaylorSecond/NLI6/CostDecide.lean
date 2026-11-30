/-
Cost probe: the single 6-node, 28-channel `decide +kernel` of the Step 3c
certificate, with **no** context proofs (import + one decision).
-/
import Kepler.Text.TaylorSecond.NLI6.Sound

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace Probe6

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dOne dZero dRat)

set_option autoImplicit false

def toyCert : NLICert6 where
  lo := fun _ => ⟨0, 0⟩
  hi := fun _ => ⟨1, 1⟩
  cq := fun _ => ⟨1, 3⟩
  wq := fun _ => ⟨1, 3⟩
  nodes := [
    ⟨0, 0, 0, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, 0, 0, dRat (n := 6) dZero⟩,
    ⟨1, 0, 0, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, 0, 0, dRat (n := 6) dZero⟩,
    ⟨1, 1, 0, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, 0, 0, dRat (n := 6) dZero⟩,
    ⟨2, 0, 1, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, 0, 0, dRat (n := 6) dZero⟩,
    ⟨2, 3, 2, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, 0, 0, dRat (n := 6) dZero⟩,
    ⟨6, 4, 0, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, 0, 0, dRat (n := 6) dZero⟩
  ]

def toyPre (nd : NNode 6) : Bool := nodeOK nd && decide (nd.op ≤ 6)

theorem toyCheck : checkNLI6 toyPre toyCert = true := by decide +kernel

end Probe6
end NLI6
end Kepler.Text.TaylorSecond
