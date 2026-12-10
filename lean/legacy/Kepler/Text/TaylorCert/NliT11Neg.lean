/-
Kepler.Text.TaylorCert.NliT11Neg — lane `taylor-cert-t11-generic-w1` (2026-12-02).

**Negative controls for the generic API on the T11 `1_1_1` certificate.**

All controls are kernel-decided `nliCheckWith = false`:

1. `negNarrowRootE` — the root hint's Hessian narrowed to `[0,0]`;
2. `negRevRootV` — the root hint's value interval endpoints reversed;
3. `negShiftRootE` — the root hint's Hessian shifted to `[3,3]`, so it cannot
   contain the recalculation (the "root e does not contain H" control);
4. `negIdxFwd` — node 5's operand index replaced by a forward index (the
   acyclicity/arity guard rejects it);
5. `negDropHint` — one hint short (the length guard rejects it).

The landed semantic control `S1Neg`/`Toy.narrowHintA_check` +
`Toy.narrowHintA_notValid` (a consistently narrowed `H_int` with positive slack
passes `tmCheckA` but is not `ValidA`) is re-exported by reference.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; `maxRecDepth` /
`maxHeartbeats` are elaboration-only.
-/
import Kepler.Text.TaylorCert.NliT11
import Kepler.Text.TaylorCert.S1Neg

namespace Kepler.Text.TaylorCert
namespace NliT11Neg

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.NLI6.T11Pilot
open Kepler.Text.TaylorCert.NliKit
open Kepler.Text.TaylorCert.S1Trace
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZeroI)

noncomputable section

set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 0

/-- `3` as a rational. -/
def q3 : QR := ⟨3, 0⟩

/-- The root hint (last node's hint, fold order head). -/
def rootHint : Jet 6 :=
  match NliT11.hints with
  | [] => dZeroJet 6
  | X :: _ => X

/-- The remaining hints (fold order). -/
def restHints : List (Jet 6) :=
  match NliT11.hints with
  | [] => []
  | _ :: xs => xs

/-- Root Hessian narrowed to `[0,0]`. -/
def narrowE (X : Jet 6) : Jet 6 := { X with e := fun _ _ => dZeroI }

/-- Root value interval endpoints reversed. -/
def revV (X : Jet 6) : Jet 6 := { X with v := ⟨X.v.hi, X.v.lo⟩ }

/-- Root Hessian shifted to `[3,3]`. -/
def shiftE (X : Jet 6) : Jet 6 := { X with e := fun _ _ => ⟨q3, q3⟩ }

/-- **1. Narrowed root Hessian is rejected.** -/
theorem negNarrowRootE :
    nliCheckWith NliT11.t11Lit7 ⟨NliT11.cert, narrowE rootHint :: restHints⟩ = false := by
  decide +kernel

/-- **2. Reversed root value endpoints are rejected.** -/
theorem negRevRootV :
    nliCheckWith NliT11.t11Lit7 ⟨NliT11.cert, revV rootHint :: restHints⟩ = false := by
  decide +kernel

/-- **3. A root Hessian that does not contain the recalculation is rejected.** -/
theorem negShiftRootE :
    nliCheckWith NliT11.t11Lit7 ⟨NliT11.cert, shiftE rootHint :: restHints⟩ = false := by
  decide +kernel

/-- Node 5 with a forward operand index. -/
def node5bad : NNode 6 :=
  { (NliT11.cert.nodes.get ⟨5, by decide⟩) with a := 10 }

/-- The DAG with node 5's operand replaced. -/
def certIdx : NLICert 6 := { NliT11.cert with nodes := NliT11.cert.nodes.set 5 node5bad }

/-- **4. A forward operand index is rejected by the acyclicity/arity guard.** -/
theorem negIdxFwd :
    nliCheckWith NliT11.t11Lit7 ⟨certIdx, NliT11.hints⟩ = false := by
  decide +kernel

/-- **5. A missing hint is rejected by the length guard.** -/
theorem negDropHint :
    nliCheckWith NliT11.t11Lit7 ⟨NliT11.cert, NliT11.hints.tail⟩ = false := by
  decide +kernel

/-- The landed semantic `¬ ValidA` control: a consistently narrowed `H_int`
with positive slack passes `tmCheckA` but is not `ValidA`.  Re-exported as a
statement (proof by reference to the landed `S1Neg`). -/
theorem negSemanticNarrow_notValid :
    ¬ ValidA Toy.toy1 Toy.certNarrowHintA.box Toy.certNarrowHintA.data :=
  S1Neg.negSemanticNarrow_notValid

#print axioms negNarrowRootE
#print axioms negRevRootV
#print axioms negShiftRootE
#print axioms negIdxFwd
#print axioms negDropHint
#print axioms negSemanticNarrow_notValid

end

end NliT11Neg
end Kepler.Text.TaylorCert
