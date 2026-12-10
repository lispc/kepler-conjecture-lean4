/-
C549 pilot cost probe (`c549-taylorcert-pilot-w1`): the packed checker
decision alone on the leaf-0 data (scale `2^-96`).
-/
import Kepler.Text.TaylorCert.C549Pilot.Leaf0
import Kepler.Text.TaylorCert.C549SharedPacked

namespace Kepler.Text.TaylorCert
namespace C549Pilot
namespace Probe

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorCert.C549Shared
open Kepler.Text.TaylorCert.NliKit
open Kepler.Text.TaylorCert.Packed
open Kepler.Text.TaylorCert.C549Pilot.Leaf0

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Packed upward widths of leaf 0. -/
def WP : Fin 6 → PInt := fun i => packQRup (c549Wq i)

/-- **Probe**: the packed checker decision alone (`pCheck`, 93 nodes, `2^-96`). -/
theorem probe : pCheck c549Lit7P WP c549Cert = true := by
  decide +kernel

#print axioms probe

end Probe
end C549Pilot
end Kepler.Text.TaylorCert
