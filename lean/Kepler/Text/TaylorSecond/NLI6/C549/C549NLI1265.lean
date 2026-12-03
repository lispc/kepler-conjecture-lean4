/-
C549 leaf `C549NLI1265` — shared-DAG re-emission (lane `c549-full-reemission-w1`, 2026-12-03).
Landed module path, namespace and declaration names preserved verbatim;
per-leaf data (`c549Lo`/`c549Hi`/`c549Cq`/`c549Wq`, node-82 `sqrt` endpoints)
byte-identical to the landed `NLI6/C549/C549NLI1265.lean`.  The 93-node DAG is
`C549Shared.c549Nodes`, the context `NliKit.mkCtx`, `sStepC` keeps the landed
`if op = 7 then some piSJet else stdStep …` shape, and the positivity proof is
`C549Shared.c549LeafPos` (one `checkNLI6` kernel decision).
depth=33, generator upper=-0.005215806851021407.
-/
import Kepler.Text.TaylorSecond.NLI6.AccKit
import Kepler.Text.TaylorCert.C549Shared

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace C549NLI1265

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero dOne dCst QR.toQ)
open Kepler.Text.TaylorCert.NliKit (mkCtx nliPiSJet nliStep)
open Kepler.Text.TaylorCert.C549Shared (c549MkCert c549PiV c549PiLit c549Hstep c549LeafPos)

set_option autoImplicit false

def c549Lo : Fin 6 → QR := ![⟨(252547 : Int), 39999⟩, ⟨(4 : Int), 0⟩, ⟨(161469 : Int), 39999⟩, ⟨(125539 : Int), 19999⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩]
def c549Hi : Fin 6 → QR := ![⟨(3969 : Int), 624⟩, ⟨(161469 : Int), 39999⟩, ⟨(81469 : Int), 19999⟩, ⟨(3969 : Int), 624⟩, ⟨(81469 : Int), 19999⟩, ⟨(81469 : Int), 19999⟩]
def c549Cq : Fin 6 → QR := ![⟨(506563 : Int), 79999⟩, ⟨(321469 : Int), 79999⟩, ⟨(324407 : Int), 79999⟩, ⟨(252547 : Int), 39999⟩, ⟨(161469 : Int), 39999⟩, ⟨(161469 : Int), 39999⟩]
def c549Wq : Fin 6 → QR := ![⟨(1469 : Int), 79999⟩, ⟨(1469 : Int), 79999⟩, ⟨(1469 : Int), 79999⟩, ⟨(1469 : Int), 39999⟩, ⟨(1469 : Int), 39999⟩, ⟨(1469 : Int), 39999⟩]

def piV : QI := c549PiV
def piLit : Jet 6 := c549PiLit

def c549Cert : NLICert6 :=
  c549MkCert c549Lo c549Hi c549Cq c549Wq
    ⟨(5954113732497 : Int), 99999999999⟩ ⟨(59541137324971 : Int), 999999999999⟩
    ⟨(116834483669 : Int), 1999999999⟩ ⟨(60644207673541 : Int), 999999999999⟩

def preC (nd : NNode 6) : Bool :=
  nodeOK nd &&
    (decide (nd.op ≤ 6) || decide (nd.op = 10) || (decide (nd.op = 7) && jetEqB nd.lit piLit))

def boxC : Set (Fin 6 → ℝ) := {x | ∀ i, (c549Lo i).toQ ≤ x i ∧ x i ≤ (c549Hi i).toQ}
def cC : Fin 6 → ℝ := fun i => (c549Cq i).toQ
def wC : Fin 6 → ℚ := fun i => (c549Wq i).toQ

theorem c549Cq_low (i : Fin 6) : ((c549Lo i).toQ : ℝ) ≤ cC i := by
  fin_cases i <;> norm_num [cC, c549Lo, c549Cq, QR.toQ]
theorem c549Cq_high (i : Fin 6) : cC i ≤ ((c549Hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cC, c549Hi, c549Cq, QR.toQ]
theorem wC_ge_lo (i : Fin 6) : cC i - ((c549Lo i).toQ : ℝ) ≤ ((c549Wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cC, c549Lo, c549Cq, c549Wq, QR.toQ]
theorem wC_ge_hi (i : Fin 6) : ((c549Hi i).toQ : ℝ) - cC i ≤ ((c549Wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cC, c549Hi, c549Cq, c549Wq, QR.toQ]

noncomputable def ctxC : NLCtx c549Cert :=
  mkCtx c549Cert c549Cq_low c549Cq_high wC_ge_lo wC_ge_hi

theorem piMem : piV.toQI.mem Real.pi := Kepler.Text.TaylorCert.JetTrace.jpiV_mem

noncomputable def piSJet : SJet ctxC.D ctxC.c ctxC.wQ := nliPiSJet ctxC

noncomputable def sStepC (prev : List (SJet ctxC.D ctxC.c ctxC.wQ)) (nd : NNode 6) :
    Option (SJet ctxC.D ctxC.c ctxC.wQ) :=
  if nd.op = 7 then some piSJet else stdStep c549Cert ctxC prev nd

theorem hstepC : ∀ (prev : List (SJet ctxC.D ctxC.c ctxC.wQ)) (nd : NNode 6) (X : Jet 6),
    preC nd = true → evalStep c549Cert (prev.map (·.X)) nd = some X →
    ∃ S, sStepC prev nd = some S ∧ S.X = X :=
  c549Hstep c549Cert ctxC

theorem c549Check : checkNLI6 preC c549Cert = true := by
  decide +kernel

theorem c549LeafAux
    (sStep : List (SJet ctxC.D ctxC.c ctxC.wQ) → NNode 6 → Option (SJet ctxC.D ctxC.c ctxC.wQ))
    (hstep : ∀ (prev : List (SJet ctxC.D ctxC.c ctxC.wQ)) (nd : NNode 6) (X : Jet 6),
      preC nd = true → evalStep c549Cert (prev.map (·.X)) nd = some X →
      ∃ S, sStep prev nd = some S ∧ S.X = X) :
    ∀ x ∈ ctxC.D, 0 < ((sRoot c549Cert ctxC sStep : SJet ctxC.D ctxC.c ctxC.wQ)).f x :=
  checkNLI6_sound preC c549Cert ctxC sStep hstep c549Check

theorem leaf_pos :
    ∀ x ∈ ctxC.D, 0 < ((sRoot c549Cert ctxC sStepC : SJet ctxC.D ctxC.c ctxC.wQ)).f x := by
  rw [show sStepC = nliStep c549Cert ctxC from rfl]
  exact c549LeafPos c549Cert ctxC c549Check

#print axioms c549Check
#print axioms hstepC
#print axioms c549LeafAux
#print axioms leaf_pos

end C549NLI1265
end NLI6
end Kepler.Text.TaylorSecond
