/-
Kepler.Text.TaylorCert.PackedBenchC549 — lane `taylor-cert-packed-checker-w1`,
updated by `taylor-cert-packed-sound-w1` (scale `2^-96`, validity check).

Packed recompute check of the C549 leaf.  The tag-7 `π` literal is a
per-cert table entry (packed outward); `sqrt`, `inv`, `atan` are delegated to
the kit's `evalStep` (outward re-packed).

At `2^-48` the delegated `sqrt` at node 82 failed the kit's tight `dSqrtOK`
bracket test (packed prefix a few ulps wider than the exact fold).  At
`2^-96` the packed prefix is fine enough and the whole 93-node leaf passes,
with the certificate unchanged.
-/
import Kepler.Text.TaylorCert.PackedRule
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1006

namespace Kepler.Text.TaylorCert
namespace PackedBenchC549

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero dOne dZeroI dCst)
open Kepler.Text.TaylorSecond.NLI6 (NLICert NNode Jet Fold)
open Kepler.Text.TaylorSecond.NLI6.C549NLI1006
open Kepler.Text.TaylorCert.Packed


set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Upward packing of a width `QR`. -/
def packQRup (q : QR) : PInt := (PQI.pack (Kepler.Text.TaylorSecond.Wt0Jet.QI.const q)).hi

def c549WP : Fin 6 → PInt := fun i => packQRup (c549Wq i)

/-- The per-cert tag-7 table: `a = 0` is the packed `π` bracket. -/
noncomputable def c549Lit7 : NNode 6 → Option (PJet 6) :=
  fun nd => if nd.a = 0 then some (packJet (Kepler.Text.TaylorSecond.NLI6.dCst (n := 6) (Kepler.Text.TaylorCert.JetTrace.jpiV : QI))) else none

noncomputable def c549PCheck : Bool := pCheck c549Lit7 c549WP c549Cert

/-- Nodes 0–81 pass (unchanged from the `2^-48` lane). -/
theorem c549P82 : pCheckNodes c549Lit7 c549WP c549Cert (c549Cert.nodes.take 82) [] = true := by
  decide +kernel

/-- Node 82 (the delegated `sqrt`) now passes at `2^-96`. -/
theorem c549P83 : pCheckNodes c549Lit7 c549WP c549Cert (c549Cert.nodes.take 83) [] = true := by
  decide +kernel

/-- **The whole 93-node C549 leaf passes the packed checker.** -/
theorem c549PAll : c549PCheck = true := by
  decide +kernel

end PackedBenchC549
end Kepler.Text.TaylorCert
