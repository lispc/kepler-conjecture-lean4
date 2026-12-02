/-
C549 pilot cost probe (`c549-taylorcert-pilot-w1`): the exact S1 checker
decision alone on the leaf-0 data.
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

/-- **Probe**: the exact S1 checker decision alone (`checkNLI6`). -/
theorem probeCheck : checkNLI6 c549Pre c549Cert = true := by
  decide +kernel

#print axioms probeCheck

end Probe
end C549Pilot
end Kepler.Text.TaylorCert
