/-
Kepler.Text.TaylorCert.PackedBench — lane `taylor-cert-packed-checker-w1`.

Kernel-cost benchmark of the packed recompute checker (`pCheck`) on

* the Ox `vol_t` 93-node slice, all 8 leaf boxes (`OxSlice.oxCert0..7`);
* the C549 93-node leaf (`C549NLI0.c549Cert`, `sqrt`+`2 inv`+`atan` delegated).

The certificate data is only the DAG + the box; the box widths are rounded
*up* to the `2^-96` grid (`packQRup`), and the C549 `π` literal is packed
outward.  Times are measured by `time` on the island compile.
-/
import Kepler.Text.TaylorCert.PackedRule
import Kepler.Text.TaylorCert.OxSlice
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1006

namespace Kepler.Text.TaylorCert
namespace PackedBench

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI roundQI dZero dOne dZeroI)
open Kepler.Text.TaylorSecond.NLI6 (NLICert NNode Jet Fold)
open Kepler.Text.TaylorCert.Packed
open Kepler.Text.TaylorCert.OxSlice

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Upward packing of a width `QR` to the `2^-96` grid. -/
def packQRup (q : QR) : PInt := (PQI.pack (Kepler.Text.TaylorSecond.Wt0Jet.QI.const q)).hi

/-- Packed width vector. -/
def packW {n : Nat} (wq : Fin n → QR) : Fin n → PInt := fun i => packQRup (wq i)

/-- Ox leaf `i` packed: the same DAG, packed widths, no tag-7 literal. -/
noncomputable def oxPCheck (c : NLICert 6) : Bool :=
  pCheck (fun _ => none) (packW c.wq) c

/-- One Ox leaf (the packed check). -/
theorem oxP0 : oxPCheck oxCert0 = true := by decide +kernel
theorem oxP1 : oxPCheck oxCert1 = true := by decide +kernel
theorem oxP2 : oxPCheck oxCert2 = true := by decide +kernel
theorem oxP3 : oxPCheck oxCert3 = true := by decide +kernel
theorem oxP4 : oxPCheck oxCert4 = true := by decide +kernel
theorem oxP5 : oxPCheck oxCert5 = true := by decide +kernel
theorem oxP6 : oxPCheck oxCert6 = true := by decide +kernel
theorem oxP7 : oxPCheck oxCert7 = true := by decide +kernel

end PackedBench
end Kepler.Text.TaylorCert
