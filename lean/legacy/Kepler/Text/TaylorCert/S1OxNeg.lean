/-
Kepler.Text.TaylorCert.S1OxNeg — lane `taylor-cert-oxfamily-ext-w1` (2026-12-02).

**Negative controls for the extended S1 checker** (tags `8`/`9`/`11`), on
one-dimensional toy certificates (kernel-decided):

1.  `neg8NarrowE`   — tag `8` root Hessian narrowed to `[0,0]`;
2.  `neg8RevE`      — tag `8` root Hessian endpoints reversed (`[3,1]`);
3.  `neg8ShiftE`    — tag `8` root Hessian shifted to `[3,3]`;
4.  `neg8NarrowV`   — tag `8` root value narrowed to `[0,0]`;
5.  `neg8Guard`     — tag `8` child value box misses `(0,∞)` (`dMatanOK` false);
6.  `neg9ArmB`      — tag `9` with arm id `b = 0` (only arm `1` is wired);
7.  `neg9NarrowE`   — tag `9` root Hessian narrowed;
8.  `neg11NarrowV`  — tag `11` root value narrowed;
9.  `neg11Index`    — tag `11` with a forward/out-of-range operand index;
10. `negTag12`      — unsupported tag `12`;
11. `negMulWeight`  — a tag-4 trace generated with `w = 0` checked against a
    certificate with `w = 1` (the `dMul` weight is wrong);
12. `negRootENotH`  — a tag-8 chain whose root `e` does not contain `H`.

The landed `S1Neg.negInvZero` / `S1Neg.negSqrtNeg` (tags `5`/`6`) remain the
cross-zero controls for the shared base checker.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; `maxRecDepth` and
`maxHeartbeats` are elaboration-only.
-/
import Kepler.Text.TaylorCert.S1Ox

namespace Kepler.Text.TaylorCert
namespace S1OxNeg

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero dOne dZeroI)
open Kepler.Text.TaylorCert.S1Trace

set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 0

def q0 : QR := ⟨0, 0⟩
def q1 : QR := ⟨1, 0⟩
def q2 : QR := ⟨2, 0⟩
def q3 : QR := ⟨3, 0⟩

/-! ## A four-node chain: `x`, `matan x`, arm `9`, wide `atan x` -/

def nCoord : NNode 1 := ⟨1, 0, 0, q0, q0, q0, q0, 0, 0, dZeroJet 1⟩
def n8 : NNode 1 := ⟨8, 0, 0, q0, q0, q0, q0, 0, 0, dZeroJet 1⟩
def n9 : NNode 1 := ⟨9, 1, 1, q0, q0, q0, q0, 0, 0, dZeroJet 1⟩
def n11 : NNode 1 := ⟨11, 0, 0, q0, q0, q0, q0, 0, 0, dZeroJet 1⟩
def toyNodes : List (NNode 1) := [nCoord, n8, n9, n11]

def toyCert : NLICert 1 where
  lo := fun _ => q1
  hi := fun _ => q2
  cq := fun _ => ⟨3, 1⟩
  wq := fun _ => ⟨1, 1⟩
  nodes := toyNodes

noncomputable def toyTrace : List (NNode 1 × Jet 1) :=
  (s1EvalTraceX toyCert [] toyNodes).getD []

theorem toyCheck : s1checkX toyCert [] toyTrace = true := by
  decide +kernel

/-- The tag-8 node of the toy trace (evaluation-order index 1). -/
noncomputable def root8 : Jet 1 := (toyTrace.getD 1 (n8, dZeroJet 1)).2
/-- The tag-9 node (index 2). -/
noncomputable def root9 : Jet 1 := (toyTrace.getD 2 (n9, dZeroJet 1)).2
/-- The tag-11 node (index 3). -/
noncomputable def root11 : Jet 1 := (toyTrace.getD 3 (n11, dZeroJet 1)).2

def narrowE (X : Jet 1) : Jet 1 := { X with e := fun _ _ => dZeroI }
def revE (X : Jet 1) : Jet 1 := { X with e := fun _ _ => ⟨q3, q1⟩ }
def shiftE (X : Jet 1) : Jet 1 := { X with e := fun _ _ => ⟨q3, q3⟩ }
def narrowV (X : Jet 1) : Jet 1 := { X with v := ⟨q0, q0⟩ }

/-! ## 1–4: tag-8 hint tampering -/

theorem neg8NarrowE :
    s1checkX toyCert [] (toyTrace.set 1 (n8, narrowE root8)) = false := by
  decide +kernel

theorem neg8RevE :
    s1checkX toyCert [] (toyTrace.set 1 (n8, revE root8)) = false := by
  decide +kernel

theorem neg8ShiftE :
    s1checkX toyCert [] (toyTrace.set 1 (n8, shiftE root8)) = false := by
  decide +kernel

theorem neg8NarrowV :
    s1checkX toyCert [] (toyTrace.set 1 (n8, narrowV root8)) = false := by
  decide +kernel

/-! ## 5: `matan` domain guard (negative child value box) -/

def nCoordNeg : NNode 1 := ⟨1, 0, 0, q0, q0, q0, q0, 0, 0, dZeroJet 1⟩
def n8Neg : NNode 1 := ⟨8, 0, 0, q0, q0, q0, q0, 0, 0, dZeroJet 1⟩
def guardNodes : List (NNode 1) := [nCoordNeg, n8Neg]

def guardCert : NLICert 1 where
  lo := fun _ => ⟨-2, 0⟩
  hi := fun _ => ⟨-1, 0⟩
  cq := fun _ => ⟨-3, 1⟩
  wq := fun _ => ⟨1, 1⟩
  nodes := guardNodes

theorem neg8Guard :
    s1checkX guardCert [] (guardNodes.zip [dZeroJet 1, dZeroJet 1]) = false := by
  decide +kernel

/-! ## 6–7: tag-9 arm and hint controls -/

def n9b0 : NNode 1 := ⟨9, 0, 0, q0, q0, q0, q0, 0, 0, dZeroJet 1⟩
def armNodes : List (NNode 1) := [nCoord, n9b0]

def armCert : NLICert 1 where
  lo := fun _ => q1
  hi := fun _ => q2
  cq := fun _ => ⟨3, 1⟩
  wq := fun _ => ⟨1, 1⟩
  nodes := armNodes

theorem neg9ArmB :
    s1checkX armCert [] (armNodes.zip [dZeroJet 1, dZeroJet 1]) = false := by
  decide +kernel

theorem neg9NarrowE :
    s1checkX toyCert [] (toyTrace.set 2 (n9, narrowE root9)) = false := by
  decide +kernel

/-! ## 8–10: tag-11 and unsupported tags -/

theorem neg11NarrowV :
    s1checkX toyCert [] (toyTrace.set 3 (n11, narrowV root11)) = false := by
  decide +kernel

def n11Bad : NNode 1 := ⟨11, 1, 0, q0, q0, q0, q0, 0, 0, dZeroJet 1⟩
def idxNodes : List (NNode 1) := [nCoord, n11Bad]

def idxCert : NLICert 1 where
  lo := fun _ => q1
  hi := fun _ => q2
  cq := fun _ => ⟨3, 1⟩
  wq := fun _ => ⟨1, 1⟩
  nodes := idxNodes

theorem neg11Index :
    s1checkX idxCert [] (idxNodes.zip [dZeroJet 1, dZeroJet 1]) = false := by
  decide +kernel

def n12 : NNode 1 := ⟨12, 0, 0, q0, q0, q0, q0, 0, 0, dZeroJet 1⟩
def tag12Nodes : List (NNode 1) := [nCoord, n12]

theorem negTag12 :
    s1checkX toyCert [] (tag12Nodes.zip [dZeroJet 1, dZeroJet 1]) = false := by
  decide +kernel

/-! ## 11: `dMul` weight mismatch -/

def mulNode : NNode 1 := ⟨4, 1, 1, q0, q0, q0, q0, 0, 0, dZeroJet 1⟩
def mulNodes : List (NNode 1) := [nCoord, n8, mulNode]

def mulCert0 : NLICert 1 where
  lo := fun _ => q1
  hi := fun _ => q2
  cq := fun _ => q1
  wq := fun _ => q0
  nodes := mulNodes

def mulCert1 : NLICert 1 where
  lo := fun _ => q1
  hi := fun _ => q2
  cq := fun _ => q1
  wq := fun _ => q1
  nodes := mulNodes

/-- The trace is generated with `w = 0` ... -/
noncomputable def mulTrace0 : List (NNode 1 × Jet 1) :=
  (s1EvalTraceX mulCert0 [] mulNodes).getD []

theorem negMulWeight : s1checkX mulCert1 [] mulTrace0 = false := by
  decide +kernel

/-! ## 12: root `e` not containing `H` (tag-8 chain) -/

def m8Nodes : List (NNode 1) := [nCoord, n8]

def m8Cert : NLICert 1 where
  lo := fun _ => q1
  hi := fun _ => q2
  cq := fun _ => ⟨3, 1⟩
  wq := fun _ => ⟨1, 1⟩
  nodes := m8Nodes

noncomputable def m8Trace : List (NNode 1 × Jet 1) :=
  (s1EvalTraceX m8Cert [] m8Nodes).getD []

noncomputable def m8Root : Jet 1 := (m8Trace.getD 1 (n8, dZeroJet 1)).2

theorem negRootENotH : s1checkX m8Cert [] (m8Trace.set 1 (n8, shiftE m8Root)) = false := by
  decide +kernel

#print axioms toyCheck
#print axioms neg8NarrowE
#print axioms neg8RevE
#print axioms neg8ShiftE
#print axioms neg8NarrowV
#print axioms neg8Guard
#print axioms neg9ArmB
#print axioms neg9NarrowE
#print axioms neg11NarrowV
#print axioms neg11Index
#print axioms negTag12
#print axioms negMulWeight
#print axioms negRootENotH

end S1OxNeg
end Kepler.Text.TaylorCert
