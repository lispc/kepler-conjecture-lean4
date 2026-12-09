/- Lane-only negative controls for group `G09` (leaf `L227`, the group representative).  Both must be **rejected**:

1. **corrupted `sqrt` bracket** — node `37` of the certificate is an `mks` node; lowering its `p1` upper bracket (`mks 36 ⟨(14702484183599 : Int), 999999999999⟩ ⟨(3638864835441 : Int), 249999999999⟩ ⟨(1721589008967 : Int), 124999999999⟩ ⟨(3894214334489 : Int), 249999999999⟩` in the emitted token) must make the packed check `pCheckFuseTPS` return `false` (the `dSqrtOK` guard is load-bearing);

2. **point outside the box** — `y = (3,…,3)` is outside the leaf box (`y 3 ≤ ⟨(102897 : Int), 49999⟩`), so `Box6.mem` must reject it.

Trust: no `axiom` / `sorry` / `admit` / `native_decide` (the kernel decisions are `decide +kernel` / `norm_num` on closed data).
-/
import Kepler.Text.Oxn2_i44.LeafG09B0
import Kepler.Text.TaylorCert.PackedFuseTight
import Kepler.Text.TaylorSecond.NLI6.Cover6

namespace Kepler.Text.Oxn2_i44.NegCtlG09

open Kepler.Text
open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.NLI6.T11Pilot
open Kepler.Text.TaylorSecond.Wt0Jet (QR QR.toQ)
open Kepler.Text.TaylorCert.Packed
open Kepler.Text.TaylorCert.QitnpeaTerm (lit7P)
open Kepler.Text.Oxn2_i44.LeafG09B0

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Node `37` with its `p1` upper bracket **corrupted**. -/
def badNode37 : NNode 6 :=
  mks 36 ⟨(14702484183599 : Int), 999999999999⟩ ⟨(3638864835441 : Int), 249999999999⟩ ⟨(1721589008967 : Int), 124999999999⟩ ⟨(3894214334489 : Int), 249999999999⟩

def badNodes : List (NNode 6) := L227_nodes.set 37 badNode37

def badCert : NLICert 6 := ⟨L227_lo, L227_hi, L227_cq, L227_wq, badNodes⟩

/-- **Negative control 1**: the corrupted `sqrt` bracket is rejected. -/
theorem pcheck_bad : pCheckFuseTPS lit7P L227_wp badCert = false := by
  decide +kernel

/-- **Negative control 2**: a point outside the leaf box is rejected. -/
theorem mem_bad : ¬ b227.mem (fun _ => (3 : ℝ)) := by
  have hv : L227_hi 3 = ⟨(102897 : Int), 49999⟩ := rfl
  intro h
  have h3 : (3 : ℝ) ≤ ((L227_hi 3).toQ : ℝ) := (h 3).2
  rw [hv] at h3
  norm_num [QR.toQ] at h3

#print axioms pcheck_bad
#print axioms mem_bad

end Kepler.Text.Oxn2_i44.NegCtlG09
