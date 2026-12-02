/-
C549 shared-DAG pilot — **same-statement bridge for all 10 pilot leaves**
(lane `c549-taylorcert-pilot-w1`, 2026-12-02).

Each theorem below has the **landed** `C549NLInnn.leaf_pos` type: the landed
certificate, context and semantic step (`sStepC`).  `sStep_eq_*` is `rfl` (the
landed `sStepC` and the canonical `nliStep` are definitionally the same
function), and `c549Pre` is the landed `preC`; so the shared generic assembly
proves exactly the landed proposition, re-deciding `checkNLI6` on the landed
certificate.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorCert.C549Shared
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI0
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI991
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1982
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI80
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI506
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1677
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1263
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1264
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI988
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI137

namespace Kepler.Text.TaylorCert
namespace C549Pilot
namespace StmtBridgeAll

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorCert.C549Shared
open Kepler.Text.TaylorCert.NliKit

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem sStep_eq_0 :
    Kepler.Text.TaylorSecond.NLI6.C549NLI0.sStepC = nliStep Kepler.Text.TaylorSecond.NLI6.C549NLI0.c549Cert Kepler.Text.TaylorSecond.NLI6.C549NLI0.ctxC := rfl

/-- The landed `C549NLI0.leaf_pos` statement, through the shared assembly. -/
theorem c549NLI0_leaf_pos :
    ∀ x ∈ Kepler.Text.TaylorSecond.NLI6.C549NLI0.ctxC.D, 0 < (sRoot Kepler.Text.TaylorSecond.NLI6.C549NLI0.c549Cert Kepler.Text.TaylorSecond.NLI6.C549NLI0.ctxC Kepler.Text.TaylorSecond.NLI6.C549NLI0.sStepC).f x := by
  have h := c549LeafPos Kepler.Text.TaylorSecond.NLI6.C549NLI0.c549Cert Kepler.Text.TaylorSecond.NLI6.C549NLI0.ctxC (by decide +kernel)
  simpa only [sStep_eq_0] using h

theorem sStep_eq_991 :
    Kepler.Text.TaylorSecond.NLI6.C549NLI991.sStepC = nliStep Kepler.Text.TaylorSecond.NLI6.C549NLI991.c549Cert Kepler.Text.TaylorSecond.NLI6.C549NLI991.ctxC := rfl

/-- The landed `C549NLI991.leaf_pos` statement, through the shared assembly. -/
theorem c549NLI991_leaf_pos :
    ∀ x ∈ Kepler.Text.TaylorSecond.NLI6.C549NLI991.ctxC.D, 0 < (sRoot Kepler.Text.TaylorSecond.NLI6.C549NLI991.c549Cert Kepler.Text.TaylorSecond.NLI6.C549NLI991.ctxC Kepler.Text.TaylorSecond.NLI6.C549NLI991.sStepC).f x := by
  have h := c549LeafPos Kepler.Text.TaylorSecond.NLI6.C549NLI991.c549Cert Kepler.Text.TaylorSecond.NLI6.C549NLI991.ctxC (by decide +kernel)
  simpa only [sStep_eq_991] using h

theorem sStep_eq_1982 :
    Kepler.Text.TaylorSecond.NLI6.C549NLI1982.sStepC = nliStep Kepler.Text.TaylorSecond.NLI6.C549NLI1982.c549Cert Kepler.Text.TaylorSecond.NLI6.C549NLI1982.ctxC := rfl

/-- The landed `C549NLI1982.leaf_pos` statement, through the shared assembly. -/
theorem c549NLI1982_leaf_pos :
    ∀ x ∈ Kepler.Text.TaylorSecond.NLI6.C549NLI1982.ctxC.D, 0 < (sRoot Kepler.Text.TaylorSecond.NLI6.C549NLI1982.c549Cert Kepler.Text.TaylorSecond.NLI6.C549NLI1982.ctxC Kepler.Text.TaylorSecond.NLI6.C549NLI1982.sStepC).f x := by
  have h := c549LeafPos Kepler.Text.TaylorSecond.NLI6.C549NLI1982.c549Cert Kepler.Text.TaylorSecond.NLI6.C549NLI1982.ctxC (by decide +kernel)
  simpa only [sStep_eq_1982] using h

theorem sStep_eq_80 :
    Kepler.Text.TaylorSecond.NLI6.C549NLI80.sStepC = nliStep Kepler.Text.TaylorSecond.NLI6.C549NLI80.c549Cert Kepler.Text.TaylorSecond.NLI6.C549NLI80.ctxC := rfl

/-- The landed `C549NLI80.leaf_pos` statement, through the shared assembly. -/
theorem c549NLI80_leaf_pos :
    ∀ x ∈ Kepler.Text.TaylorSecond.NLI6.C549NLI80.ctxC.D, 0 < (sRoot Kepler.Text.TaylorSecond.NLI6.C549NLI80.c549Cert Kepler.Text.TaylorSecond.NLI6.C549NLI80.ctxC Kepler.Text.TaylorSecond.NLI6.C549NLI80.sStepC).f x := by
  have h := c549LeafPos Kepler.Text.TaylorSecond.NLI6.C549NLI80.c549Cert Kepler.Text.TaylorSecond.NLI6.C549NLI80.ctxC (by decide +kernel)
  simpa only [sStep_eq_80] using h

theorem sStep_eq_506 :
    Kepler.Text.TaylorSecond.NLI6.C549NLI506.sStepC = nliStep Kepler.Text.TaylorSecond.NLI6.C549NLI506.c549Cert Kepler.Text.TaylorSecond.NLI6.C549NLI506.ctxC := rfl

/-- The landed `C549NLI506.leaf_pos` statement, through the shared assembly. -/
theorem c549NLI506_leaf_pos :
    ∀ x ∈ Kepler.Text.TaylorSecond.NLI6.C549NLI506.ctxC.D, 0 < (sRoot Kepler.Text.TaylorSecond.NLI6.C549NLI506.c549Cert Kepler.Text.TaylorSecond.NLI6.C549NLI506.ctxC Kepler.Text.TaylorSecond.NLI6.C549NLI506.sStepC).f x := by
  have h := c549LeafPos Kepler.Text.TaylorSecond.NLI6.C549NLI506.c549Cert Kepler.Text.TaylorSecond.NLI6.C549NLI506.ctxC (by decide +kernel)
  simpa only [sStep_eq_506] using h

theorem sStep_eq_1677 :
    Kepler.Text.TaylorSecond.NLI6.C549NLI1677.sStepC = nliStep Kepler.Text.TaylorSecond.NLI6.C549NLI1677.c549Cert Kepler.Text.TaylorSecond.NLI6.C549NLI1677.ctxC := rfl

/-- The landed `C549NLI1677.leaf_pos` statement, through the shared assembly. -/
theorem c549NLI1677_leaf_pos :
    ∀ x ∈ Kepler.Text.TaylorSecond.NLI6.C549NLI1677.ctxC.D, 0 < (sRoot Kepler.Text.TaylorSecond.NLI6.C549NLI1677.c549Cert Kepler.Text.TaylorSecond.NLI6.C549NLI1677.ctxC Kepler.Text.TaylorSecond.NLI6.C549NLI1677.sStepC).f x := by
  have h := c549LeafPos Kepler.Text.TaylorSecond.NLI6.C549NLI1677.c549Cert Kepler.Text.TaylorSecond.NLI6.C549NLI1677.ctxC (by decide +kernel)
  simpa only [sStep_eq_1677] using h

theorem sStep_eq_1263 :
    Kepler.Text.TaylorSecond.NLI6.C549NLI1263.sStepC = nliStep Kepler.Text.TaylorSecond.NLI6.C549NLI1263.c549Cert Kepler.Text.TaylorSecond.NLI6.C549NLI1263.ctxC := rfl

/-- The landed `C549NLI1263.leaf_pos` statement, through the shared assembly. -/
theorem c549NLI1263_leaf_pos :
    ∀ x ∈ Kepler.Text.TaylorSecond.NLI6.C549NLI1263.ctxC.D, 0 < (sRoot Kepler.Text.TaylorSecond.NLI6.C549NLI1263.c549Cert Kepler.Text.TaylorSecond.NLI6.C549NLI1263.ctxC Kepler.Text.TaylorSecond.NLI6.C549NLI1263.sStepC).f x := by
  have h := c549LeafPos Kepler.Text.TaylorSecond.NLI6.C549NLI1263.c549Cert Kepler.Text.TaylorSecond.NLI6.C549NLI1263.ctxC (by decide +kernel)
  simpa only [sStep_eq_1263] using h

theorem sStep_eq_1264 :
    Kepler.Text.TaylorSecond.NLI6.C549NLI1264.sStepC = nliStep Kepler.Text.TaylorSecond.NLI6.C549NLI1264.c549Cert Kepler.Text.TaylorSecond.NLI6.C549NLI1264.ctxC := rfl

/-- The landed `C549NLI1264.leaf_pos` statement, through the shared assembly. -/
theorem c549NLI1264_leaf_pos :
    ∀ x ∈ Kepler.Text.TaylorSecond.NLI6.C549NLI1264.ctxC.D, 0 < (sRoot Kepler.Text.TaylorSecond.NLI6.C549NLI1264.c549Cert Kepler.Text.TaylorSecond.NLI6.C549NLI1264.ctxC Kepler.Text.TaylorSecond.NLI6.C549NLI1264.sStepC).f x := by
  have h := c549LeafPos Kepler.Text.TaylorSecond.NLI6.C549NLI1264.c549Cert Kepler.Text.TaylorSecond.NLI6.C549NLI1264.ctxC (by decide +kernel)
  simpa only [sStep_eq_1264] using h

theorem sStep_eq_988 :
    Kepler.Text.TaylorSecond.NLI6.C549NLI988.sStepC = nliStep Kepler.Text.TaylorSecond.NLI6.C549NLI988.c549Cert Kepler.Text.TaylorSecond.NLI6.C549NLI988.ctxC := rfl

/-- The landed `C549NLI988.leaf_pos` statement, through the shared assembly. -/
theorem c549NLI988_leaf_pos :
    ∀ x ∈ Kepler.Text.TaylorSecond.NLI6.C549NLI988.ctxC.D, 0 < (sRoot Kepler.Text.TaylorSecond.NLI6.C549NLI988.c549Cert Kepler.Text.TaylorSecond.NLI6.C549NLI988.ctxC Kepler.Text.TaylorSecond.NLI6.C549NLI988.sStepC).f x := by
  have h := c549LeafPos Kepler.Text.TaylorSecond.NLI6.C549NLI988.c549Cert Kepler.Text.TaylorSecond.NLI6.C549NLI988.ctxC (by decide +kernel)
  simpa only [sStep_eq_988] using h

theorem sStep_eq_137 :
    Kepler.Text.TaylorSecond.NLI6.C549NLI137.sStepC = nliStep Kepler.Text.TaylorSecond.NLI6.C549NLI137.c549Cert Kepler.Text.TaylorSecond.NLI6.C549NLI137.ctxC := rfl

/-- The landed `C549NLI137.leaf_pos` statement, through the shared assembly. -/
theorem c549NLI137_leaf_pos :
    ∀ x ∈ Kepler.Text.TaylorSecond.NLI6.C549NLI137.ctxC.D, 0 < (sRoot Kepler.Text.TaylorSecond.NLI6.C549NLI137.c549Cert Kepler.Text.TaylorSecond.NLI6.C549NLI137.ctxC Kepler.Text.TaylorSecond.NLI6.C549NLI137.sStepC).f x := by
  have h := c549LeafPos Kepler.Text.TaylorSecond.NLI6.C549NLI137.c549Cert Kepler.Text.TaylorSecond.NLI6.C549NLI137.ctxC (by decide +kernel)
  simpa only [sStep_eq_137] using h

#print axioms sStep_eq_0
#print axioms c549NLI0_leaf_pos
#print axioms c549NLI991_leaf_pos
#print axioms c549NLI1982_leaf_pos
#print axioms c549NLI80_leaf_pos
#print axioms c549NLI506_leaf_pos
#print axioms c549NLI1677_leaf_pos
#print axioms c549NLI1263_leaf_pos
#print axioms c549NLI1264_leaf_pos
#print axioms c549NLI988_leaf_pos
#print axioms c549NLI137_leaf_pos

end StmtBridgeAll
end C549Pilot
end Kepler.Text.TaylorCert
