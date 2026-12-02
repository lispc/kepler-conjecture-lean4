/-
C549 shared-DAG pilot — **same-statement bridge** (lane `c549-taylorcert-pilot-w1`,
2026-12-02).

The shared generic assembly proves the **landed** `C549NLI55.leaf_pos`
statement verbatim: the certificate, the context and the semantic step are the
landed ones (`C549NLI55.c549Cert` / `ctxC` / `sStepC`), and `c549Pre` is the
landed `preC` (same `π` literal).  `sStep_eq` is `rfl`: the landed `sStepC` and
the canonical `nliStep` are definitionally the same function, so the conclusion
below is the same proposition as the landed `leaf_pos`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorCert.C549Shared
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI55

namespace Kepler.Text.TaylorCert
namespace C549Pilot
namespace StmtBridge

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorCert.C549Shared
open Kepler.Text.TaylorCert.NliKit

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The landed `C549NLI55.sStepC` and the canonical `nliStep` are the same
function (definitional equality: both are `if op = 7 then π-jet else stdStep`,
with the same `π` literal). -/
theorem sStep_eq :
    Kepler.Text.TaylorSecond.NLI6.C549NLI55.sStepC
      = nliStep Kepler.Text.TaylorSecond.NLI6.C549NLI55.c549Cert
          Kepler.Text.TaylorSecond.NLI6.C549NLI55.ctxC := rfl

/-- **The landed `C549NLI55.leaf_pos` statement**, proved through the shared
generic assembly.  The statement is written out with the landed names, so its
type is the landed theorem's type. -/
theorem c549NLI55_leaf_pos :
    ∀ x ∈ Kepler.Text.TaylorSecond.NLI6.C549NLI55.ctxC.D,
      0 < (sRoot Kepler.Text.TaylorSecond.NLI6.C549NLI55.c549Cert
            Kepler.Text.TaylorSecond.NLI6.C549NLI55.ctxC
            Kepler.Text.TaylorSecond.NLI6.C549NLI55.sStepC).f x := by
  have h := c549LeafPos Kepler.Text.TaylorSecond.NLI6.C549NLI55.c549Cert
    Kepler.Text.TaylorSecond.NLI6.C549NLI55.ctxC (by decide +kernel)
  simpa only [sStep_eq] using h

#print axioms sStep_eq
#print axioms c549NLI55_leaf_pos

end StmtBridge
end C549Pilot
end Kepler.Text.TaylorCert
