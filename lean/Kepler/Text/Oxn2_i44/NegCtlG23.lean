/- Lane-only negative controls for group `G23` (leaf `L609`, the group representative).  Both must be **rejected**:

1. **corrupted `sqrt` bracket** — node `37` of the certificate is an `mks` node; lowering its `p1` upper bracket (`mks 36 ⟨(380588954593 : Int), 24999999999⟩ ⟨(1507132260188379 : Int), 99999999999999⟩ ⟨(2859535554267 : Int), 199999999999⟩ ⟨(4024067111559 : Int), 249999999999⟩` in the emitted token) must make the packed check `pCheckFuseTPS` return `false` (the `dSqrtOK` guard is load-bearing);

2. **point outside the box** — `y = (3,…,3)` is outside the leaf box (`y 3 ≤ ⟨(102897 : Int), 49999⟩`), so `Box6.mem` must reject it.

Trust: no `axiom` / `sorry` / `admit` / `native_decide` (the kernel decisions are `decide +kernel` / `norm_num` on closed data).
-/
import Kepler.Text.Oxn2_i44.LeafG23B0
import Kepler.Text.TaylorCert.PackedFuseTight
import Kepler.Text.TaylorSecond.NLI6.Cover6

namespace Kepler.Text.Oxn2_i44.NegCtlG23

open Kepler.Text
open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.NLI6.T11Pilot
open Kepler.Text.TaylorSecond.Wt0Jet (QR QR.toQ)
open Kepler.Text.TaylorCert.Packed
open Kepler.Text.TaylorCert.QitnpeaTerm (lit7P)
open Kepler.Text.Oxn2_i44.LeafG23B0

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Node `37` with its `p1` upper bracket **corrupted**. -/
def badNode37 : NNode 6 :=
  mks 36 ⟨(380588954593 : Int), 24999999999⟩ ⟨(1507132260188379 : Int), 99999999999999⟩ ⟨(2859535554267 : Int), 199999999999⟩ ⟨(4024067111559 : Int), 249999999999⟩

def badNodes : List (NNode 6) := L609_nodes.set 37 badNode37

def badCert : NLICert 6 := ⟨L609_lo, L609_hi, L609_cq, L609_wq, badNodes⟩

/-- **Negative control 1**: the corrupted `sqrt` bracket is rejected. -/
theorem pcheck_bad : pCheckFuseTPS lit7P L609_wp badCert = false := by
  decide +kernel

/-- **Negative control 2**: a point outside the leaf box is rejected. -/
theorem mem_bad : ¬ b609.mem (fun _ => (3 : ℝ)) := by
  have hv : L609_hi 3 = ⟨(102897 : Int), 49999⟩ := rfl
  intro h
  have h3 : (3 : ℝ) ≤ ((L609_hi 3).toQ : ℝ) := (h 3).2
  rw [hv] at h3
  norm_num [QR.toQ] at h3

#print axioms pcheck_bad
#print axioms mem_bad

end Kepler.Text.Oxn2_i44.NegCtlG23
