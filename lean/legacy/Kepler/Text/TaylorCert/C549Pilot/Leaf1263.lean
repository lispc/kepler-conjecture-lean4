/-
C549 leaf `C549NLI1263` — shared-DAG pilot form (lane `c549-taylorcert-pilot-w1`, 2026-12-02).

Per-leaf data (`lo`/`hi`/centre/widths and the four `sqrt` endpoints) is
**byte-identical** to the landed `NLI6/C549/C549NLI1263.lean`; the 93-node DAG
is the shared `C549Shared.c549Nodes`, whose only per-leaf node is index 82 (the
single `sqrt`).  The conclusion is the landed `leaf_pos` statement
(`ctxC.D`, `sRoot … .f`), with the canonical `nliStep` in place of the
byte-identical landed `sStepC`; the proof is the shared generic assembly
`c549LeafPos` (one `checkNLI6` kernel decision).

depth=34, generator upper=-0.008127315236442062.
-/
import Kepler.Text.TaylorCert.C549Shared

namespace Kepler.Text.TaylorCert
namespace C549Pilot
namespace Leaf1263

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero dCst dOne QR.toQ)
open Kepler.Text.TaylorCert.C549Shared
open Kepler.Text.TaylorCert.NliKit

set_option autoImplicit false

/-! ## Per-leaf data (byte-identical to the landed leaf) -/

def c549Lo : Fin 6 → QR := ![⟨(252547 : Int), 39999⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(125539 : Int), 19999⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩]

def c549Hi : Fin 6 → QR := ![⟨(3969 : Int), 624⟩, ⟨(161469 : Int), 39999⟩, ⟨(161469 : Int), 39999⟩, ⟨(252547 : Int), 39999⟩, ⟨(81469 : Int), 19999⟩, ⟨(81469 : Int), 19999⟩]

def c549Cq : Fin 6 → QR := ![⟨(506563 : Int), 79999⟩, ⟨(321469 : Int), 79999⟩, ⟨(321469 : Int), 79999⟩, ⟨(4029 : Int), 639⟩, ⟨(161469 : Int), 39999⟩, ⟨(161469 : Int), 39999⟩]

def c549Wq : Fin 6 → QR := ![⟨(1469 : Int), 79999⟩, ⟨(1469 : Int), 79999⟩, ⟨(1469 : Int), 79999⟩, ⟨(1469 : Int), 79999⟩, ⟨(1469 : Int), 39999⟩, ⟨(1469 : Int), 39999⟩]

/-- The 93-node certificate: shared DAG, leaf data (`c549MkCert`). -/
def c549Cert : NLICert 6 :=
  c549MkCert c549Lo c549Hi c549Cq c549Wq
    ⟨(14824656384073 : Int), 249999999999⟩ ⟨(59298625536293 : Int), 999999999999⟩
    ⟨(58251076129153 : Int), 999999999999⟩ ⟨(12065597557987 : Int), 199999999999⟩

/-! ## The semantic context (`mkCtx`, four rational comparisons) -/

theorem cq_low (i : Fin 6) :
    ((c549Cert.lo i).toQ : ℝ) ≤ ((c549Cert.cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [c549Cert, c549MkCert, c549Lo, c549Cq, QR.toQ]

theorem cq_high (i : Fin 6) :
    ((c549Cert.cq i).toQ : ℝ) ≤ ((c549Cert.hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [c549Cert, c549MkCert, c549Hi, c549Cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    ((c549Cert.cq i).toQ : ℝ) - ((c549Cert.lo i).toQ : ℝ) ≤ ((c549Cert.wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [c549Cert, c549MkCert, c549Lo, c549Cq, c549Wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    ((c549Cert.hi i).toQ : ℝ) - ((c549Cert.cq i).toQ : ℝ) ≤ ((c549Cert.wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [c549Cert, c549MkCert, c549Hi, c549Cq, c549Wq, QR.toQ]

/-- The generic semantic context. -/
noncomputable def ctxC : NLCtx c549Cert :=
  mkCtx c549Cert cq_low cq_high w_ge_lo w_ge_hi

/-! ## The exact-S1 decision and the leaf statement -/

/-- **One kernel decision over the whole shared-DAG leaf.** -/
theorem c549Check : checkNLI6 c549Pre c549Cert = true := by
  decide +kernel

/-- **The landed `C549NLI1263.leaf_pos` statement** (positive on the same box),
through the shared generic assembly. -/
theorem leaf_pos :
    ∀ x ∈ ctxC.D, 0 < (sRoot c549Cert ctxC (nliStep c549Cert ctxC)).f x :=
  c549LeafPos c549Cert ctxC c549Check

#print axioms c549Check
#print axioms leaf_pos

end Leaf1263
end C549Pilot
end Kepler.Text.TaylorCert
