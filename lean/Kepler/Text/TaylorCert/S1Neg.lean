/-
Kepler.Text.TaylorCert.S1Neg — lane `taylor-cert-s1-checker-w1` (2026-12-02).

**Negative controls for the S1 checker** (all kernel-decided), on a two-node
toy `f x = x₀²` on `[0,2]` (centre `1`, widths `1`), whose exact root Hessian
is `[2,2]`:

1. `negNarrowE` — root `e` narrowed to `[0,0]`;
2. `negRevE` — root `e` endpoints reversed (`[3,1]`);
3. `negRootE` — root `e` shifted to `[3,3]` (does not contain the recalculation);
4. `negInvZero` — `inv` node whose child value box crosses `0` (`dInvOK` fails);
5. `negSqrtNeg` — `sqrt` node whose value bracket has `lo = 0` (`dSqrtOK` fails);
6. `negIdxOor` — binary node with a forward/out-of-range operand index;
7. `negWeightCheck` / `negWeightNoBound` — a certificate with the understated
   width `w = 0` is accepted by the data checker, while the box-width hypothesis
   (`hw`, consumed by the soundness theorem) is false: the checker alone is not
   the semantics.

Plus the landed semantic control `Toy.narrowHintA_check` + `Toy.narrowHintA_notValid`
(a consistently narrowed `H_int` with a positive slack passes `tmCheckA` but is
not `ValidA`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; `maxRecDepth` is
elaboration-only.
-/
import Kepler.Text.TaylorCert.S1Sound
import Kepler.Text.TaylorCert.Toy

namespace Kepler.Text.TaylorCert
namespace S1Neg

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero dOne dZeroI)
open Kepler.Text.TaylorCert.S1Trace

set_option autoImplicit false
set_option maxRecDepth 4000

def q0 : QR := ⟨0, 0⟩
def q1 : QR := ⟨1, 0⟩
def q2 : QR := ⟨2, 0⟩
def q3 : QR := ⟨3, 0⟩

theorem q0_toQ : q0.toQ = 0 := by norm_num [q0, QR.toQ]
theorem q1_toQ : q1.toQ = 1 := by norm_num [q1, QR.toQ]
theorem q2_toQ : q2.toQ = 2 := by norm_num [q2, QR.toQ]

/-! ## The toy certificate (`f x = x₀²` on `[0,2]`) -/

def toyNode0 : NNode 1 := ⟨1, 0, 0, q0, q0, q0, q0, 0, 0, dZeroJet 1⟩
def toyNode1 : NNode 1 := ⟨4, 0, 0, q0, q0, q0, q0, 0, 0, dZeroJet 1⟩
def toyNodes : List (NNode 1) := [toyNode0, toyNode1]

def toyCert : NLICert 1 where
  lo := fun _ => q0
  hi := fun _ => q2
  cq := fun _ => q1
  wq := fun _ => q1
  nodes := toyNodes

noncomputable def toyTrace : List (NNode 1 × Jet 1) :=
  (s1EvalTrace toyCert [] toyNodes).getD []

theorem toyCheck : s1check toyCert [] toyTrace = true := by decide +kernel

/-! ## 1–3: root `e` tampering -/

/-- Root `e` narrowed to `[0,0]` (true `[2,2]`). -/
def narrowE (X : Jet 1) : Jet 1 := { X with e := fun _ _ => dZeroI }

/-- Root `e` endpoints reversed. -/
def revE (X : Jet 1) : Jet 1 := { X with e := fun _ _ => ⟨q3, q1⟩ }

/-- Root `e` shifted to `[3,3]` (does not contain the recalculation `[2,2]`). -/
def shiftE (X : Jet 1) : Jet 1 := { X with e := fun _ _ => ⟨q3, q3⟩ }

/-- The root hint of the toy trace (last node, evaluation order index 1). -/
noncomputable def toyRoot : Jet 1 := (toyTrace.getD 1 (toyNode1, dZeroJet 1)).2

theorem negNarrowE : s1check toyCert [] (toyTrace.set 1 (toyNode1, narrowE toyRoot)) = false := by
  decide +kernel

theorem negRevE : s1check toyCert [] (toyTrace.set 1 (toyNode1, revE toyRoot)) = false := by
  decide +kernel

theorem negRootE : s1check toyCert [] (toyTrace.set 1 (toyNode1, shiftE toyRoot)) = false := by
  decide +kernel

/-! ## 4: `inv` across zero -/

def invNode0 : NNode 1 := ⟨1, 0, 0, q0, q0, q0, q0, 0, 0, dZeroJet 1⟩
def invNode1 : NNode 1 := ⟨5, 0, 0, q0, q0, q0, q0, 0, 0, dZeroJet 1⟩
def invNodes : List (NNode 1) := [invNode0, invNode1]

/-- Box `[-1,1]`, centre `0`: the reciprocal's value box crosses zero. -/
def invCert : NLICert 1 where
  lo := fun _ => ⟨-1, 0⟩
  hi := fun _ => q1
  cq := fun _ => q0
  wq := fun _ => q1
  nodes := invNodes

noncomputable def invTrace : List (NNode 1 × Jet 1) :=
  (s1EvalTrace invCert [] [invNode0]).getD [] ++ [(invNode1, dZeroJet 1)]

theorem negInvZero : s1check invCert [] invTrace = false := by decide +kernel

/-! ## 5: `sqrt` with a zero lower bracket -/

def sqrtNode0 : NNode 1 := ⟨1, 0, 0, q0, q0, q0, q0, 0, 0, dZeroJet 1⟩
def sqrtNode1 : NNode 1 := ⟨6, 0, 0, q0, q1, q1, q2, 0, 0, dZeroJet 1⟩
def sqrtNodes : List (NNode 1) := [sqrtNode0, sqrtNode1]

def sqrtCert : NLICert 1 where
  lo := fun _ => q0
  hi := fun _ => q2
  cq := fun _ => q1
  wq := fun _ => q1
  nodes := sqrtNodes

noncomputable def sqrtTrace : List (NNode 1 × Jet 1) :=
  (s1EvalTrace sqrtCert [] [sqrtNode0]).getD [] ++ [(sqrtNode1, dZeroJet 1)]

theorem negSqrtNeg : s1check sqrtCert [] sqrtTrace = false := by decide +kernel

/-! ## 6: forward/out-of-range operand index -/

def idxNodes : List (NNode 1) :=
  [ ⟨1, 0, 0, q0, q0, q0, q0, 0, 0, dZeroJet 1⟩,
    ⟨1, 0, 0, q0, q0, q0, q0, 0, 0, dZeroJet 1⟩,
    ⟨4, 2, 0, q0, q0, q0, q0, 0, 0, dZeroJet 1⟩ ]

def idxCert : NLICert 1 where
  lo := fun _ => q0
  hi := fun _ => q2
  cq := fun _ => q1
  wq := fun _ => q1
  nodes := idxNodes

theorem negIdxOor : s1check idxCert [] (idxNodes.zip [dZeroJet 1, dZeroJet 1, dZeroJet 1]) = false := by
  decide +kernel

/-! ## 7: understated width (`w = 0` on `[0,2]`) -/

def w0Cert : NLICert 1 where
  lo := fun _ => q0
  hi := fun _ => q2
  cq := fun _ => q1
  wq := fun _ => q0
  nodes := toyNodes

noncomputable def w0Trace : List (NNode 1 × Jet 1) :=
  (s1EvalTrace w0Cert [] toyNodes).getD []

/-- The checker accepts the understated-width certificate (it only checks the
local arithmetic). -/
theorem negWeightCheck : s1check w0Cert [] w0Trace = true := by decide +kernel

/-- ... but the box-width hypothesis consumed by `s1check_sound` is false:
`|2 − 1| = 1 > w_0 = 0`. -/
theorem negWeightNoBound :
    ¬ (∀ x ∈ (⟨(fun _ => q0), (fun _ => q2)⟩ : Box 1).toSet,
        ∀ i, |x i - (q1.toQ : ℝ)| ≤ (q0.toQ : ℝ)) := by
  intro h
  have hx : (fun _ : Fin 1 => (2 : ℝ)) ∈ (⟨(fun _ => q0), (fun _ => q2)⟩ : Box 1).toSet := by
    intro i
    norm_num [Box.toSet, q0_toQ, q2_toQ]
  have h1 := h (fun _ => 2) hx 0
  have h2 : |(2 : ℝ) - (q1.toQ : ℝ)| = 1 := by norm_num [q1_toQ]
  rw [h2] at h1
  norm_num [q0_toQ] at h1

/-! ## 8: semantic control (landed toy) -/

/-- Re-export: a consistently narrowed `H_int` with a positive slack still
passes the Variant A data check. -/
theorem negSemanticNarrow_check : tmCheckA Toy.certNarrowHintA = true :=
  Toy.narrowHintA_check

/-- Re-export: that certificate is nevertheless not `ValidA` (the true entry is
`2 ∉ [0,0]` at the box corner). -/
theorem negSemanticNarrow_notValid :
    ¬ ValidA Toy.toy1 Toy.certNarrowHintA.box Toy.certNarrowHintA.data :=
  Toy.narrowHintA_notValid

#print axioms toyCheck
#print axioms negNarrowE
#print axioms negRevE
#print axioms negRootE
#print axioms negInvZero
#print axioms negSqrtNeg
#print axioms negIdxOor
#print axioms negWeightCheck
#print axioms negWeightNoBound
#print axioms negSemanticNarrow_check
#print axioms negSemanticNarrow_notValid

end S1Neg
end Kepler.Text.TaylorCert
