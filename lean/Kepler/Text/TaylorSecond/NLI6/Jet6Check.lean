/-
Kepler.Text.TaylorSecond.NLI6.Jet6Check — lane `nli-6d-lift-w1` (2026-11-29).

**Step 1 gate**: every data op is usable at the literal `n = 6`, and a 3-node
decide (`cst 1`, `cst 1`, `add`) reduces in the kernel under **default limits**.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option`.
-/
import Kepler.Text.TaylorSecond.NLI6.Jet6

namespace Kepler.Text.TaylorSecond
namespace NLI6

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dOne dZero roundQI dZeroI)

set_option autoImplicit false

/-! ## `#check` of every op at `n = 6` -/

#check @Jet 6
#check @Jet.eL 6
#check @dZeroJet 6
#check @dSum2 6
#check @dErr 6
#check @dInfl 6
#check @dVB 6
#check @dPB 6
#check @dSlackOk 6
#check @dLit 6
#check @dRat 6
#check @dCst 6
#check @dCoordK 6
#check @dAdd 6
#check @dSub 6
#check @dMul 6
#check @dInv 6
#check @dSqrt 6
#check @dMatan 6
#check @dMatanOK 6

/-- The 3-node gate certificate's root: `add (rat 1) (rat 1)`. -/
def gateRoot : Jet 6 := dAdd (n := 6) (dRat (n := 6) dOne) (dRat (n := 6) dOne)

/-- **Kernel value channel**: `1 + 1 = 2` on the `1/2^256` grid. -/
example : gateRoot.v.lo.n = 2 * 2 ^ 256 := by decide +kernel

/-- **Kernel value channel (upper end). -/
example : gateRoot.v.hi.n = 2 * 2 ^ 256 := by decide +kernel

/-- **Kernel gradient channel** `g 5` (the 6th coordinate) is the rounded zero. -/
example : (gateRoot.g 5).lo.n = 0 := by decide +kernel

/-- **Kernel Hessian entry** `e 5 1`. -/
example : (gateRoot.e 5 1).lo.n = 0 := by decide +kernel

/-- **Kernel canonical accessor** `eL 1 5` reads the transposed entry `e 5 1`. -/
example : (gateRoot.eL 1 5).lo.n = 0 := by decide +kernel

/-- The gate root's inflation is `0` (all Hessian/gradient channels vanish). -/
example : (dInfl (n := 6) (fun _ => dZero) gateRoot).n = 0 := by decide +kernel

#print axioms gateRoot

end NLI6
end Kepler.Text.TaylorSecond
