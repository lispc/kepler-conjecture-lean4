/-
C549 pilot cost probe (`c549-taylorcert-pilot-w1`): the exact data fold
decision alone on the leaf-0 data.
-/
import Kepler.Text.TaylorCert.C549Pilot.Leaf0

namespace Kepler.Text.TaylorCert
namespace C549Pilot
namespace Probe

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorCert.C549Shared
open Kepler.Text.TaylorCert.C549Pilot.Leaf0

set_option autoImplicit false

/-- **Probe**: the exact data fold decision alone (`Fold evalStep`). -/
theorem probeFold : (c549DataFold c549Cert).isSome = true := by
  unfold c549DataFold
  decide +kernel

#print axioms probeFold

end Probe
end C549Pilot
end Kepler.Text.TaylorCert
