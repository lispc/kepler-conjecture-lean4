/- Lane-only negative controls for group `G17` (leaf `L466`, the group representative).  Both must be **rejected**:

1. **corrupted `sqrt` bracket** — node `37` of the certificate is an `mks` node; lowering its `p1` upper bracket (`mks 36 ⟨(16267556192573 : Int), 999999999999⟩ ⟨(805244031532413 : Int), 49999999999999⟩ ⟨(1900934114659 : Int), 124999999999⟩ ⟨(1726266307461 : Int), 99999999999⟩` in the emitted token) must make the packed check `pCheckFuseTPS` return `false` (the `dSqrtOK` guard is load-bearing);

2. **point outside the box** — `y = (3,…,3)` is outside the leaf box (`y 3 ≤ ⟨(102897 : Int), 49999⟩`), so `Box6.mem` must reject it.

Trust: no `axiom` / `sorry` / `admit` / `native_decide` (the kernel decisions are `decide +kernel` / `norm_num` on closed data).
-/
import Kepler.Text.Oxn2_i44.LeafG17B0
import Kepler.Text.TaylorCert.PackedFuseTight
import Kepler.Text.TaylorSecond.NLI6.Cover6

namespace Kepler.Text.Oxn2_i44.NegCtlG17

open Kepler.Text
open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.NLI6.T11Pilot
open Kepler.Text.TaylorSecond.Wt0Jet (QR QR.toQ)
open Kepler.Text.TaylorCert.Packed
open Kepler.Text.TaylorCert.QitnpeaTerm (lit7P)
open Kepler.Text.Oxn2_i44.LeafG17B0

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Node `37` with its `p1` upper bracket **corrupted**. -/
def badNode37 : NNode 6 :=
  mks 36 ⟨(16267556192573 : Int), 999999999999⟩ ⟨(805244031532413 : Int), 49999999999999⟩ ⟨(1900934114659 : Int), 124999999999⟩ ⟨(1726266307461 : Int), 99999999999⟩

def badNodes : List (NNode 6) := L466_nodes.set 37 badNode37

def badCert : NLICert 6 := ⟨L466_lo, L466_hi, L466_cq, L466_wq, badNodes⟩

/-- **Negative control 1**: the corrupted `sqrt` bracket is rejected. -/
theorem pcheck_bad : pCheckFuseTPS lit7P L466_wp badCert = false := by
  decide +kernel

/-- **Negative control 2**: a point outside the leaf box is rejected. -/
theorem mem_bad : ¬ b466.mem (fun _ => (3 : ℝ)) := by
  have hv : L466_hi 3 = ⟨(102897 : Int), 49999⟩ := rfl
  intro h
  have h3 : (3 : ℝ) ≤ ((L466_hi 3).toQ : ℝ) := (h 3).2
  rw [hv] at h3
  norm_num [QR.toQ] at h3

#print axioms pcheck_bad
#print axioms mem_bad

end Kepler.Text.Oxn2_i44.NegCtlG17
