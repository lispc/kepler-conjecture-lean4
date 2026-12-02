/-
C549 pilot cost probe baseline (`c549-taylorcert-pilot-w1`): import + open
overhead only, no kernel decision (subtracted from the other probes).
-/
import Kepler.Text.TaylorCert.C549Pilot.Leaf0

namespace Kepler.Text.TaylorCert
namespace C549Pilot
namespace Probe

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorCert.C549Shared
open Kepler.Text.TaylorCert.NliKit
open Kepler.Text.TaylorCert.C549Pilot.Leaf0

set_option autoImplicit false

/-- Trivial closed fact (the module's fixed elaboration cost). -/
theorem probeBase : (1 + 1 : Nat) = 2 := rfl

end Probe
end C549Pilot
end Kepler.Text.TaylorCert
