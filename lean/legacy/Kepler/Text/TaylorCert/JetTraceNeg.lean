/-
Kepler.Text.TaylorCert.JetTraceNeg — lane `taylor-cert-jet-trace-w1` (2026-12-02).

**Toy end-to-end and negative controls for the Jet-channel checker.**

Toy: `f x = x 0 * x 1` on `[1,2]^6` (a 3-node trace: `coord 0`, `coord 1`,
`mul`).  The checker certifies the whole `(v,g,e)` triple; the root entry
`e (1,0)` covers `∂²_{0,1} f = 1` and the other consumed entries are `[0,0]`.
The certified `H_int` also drives `tmCheckA`; a *consistent narrowing* of the
Hessian channel (slack still positive) keeps `tmCheckA = true` while `ValidA`
fails — the same semantic control as `TraceHmem.narrowNotValid`, now on the
Jet-channel certificate.

Negative controls (all kernel-checked):

1. `neg_narrowG`     — declared gradient channel narrowed;
2. `neg_revE`        — reversed `e` endpoints;
3. `neg_dropCross`   — `e` of the `mul` node set to `0` (cross terms dropped);
4. `neg_wrongPair`   — `e` of `x*x` wired as `g_i·g_j` instead of the full
   product rule;
5. `neg_invZero`     — `inv` on a box straddling `0` (guard fails);
6. `neg_sqrtNeg`     — `sqrt` on a box with non-positive lower end (guard);
7. `neg_sqrtBracket` — `sqrt` with a bracket that does not square-cover the
   child box;
8. `neg_idxOor`      — child index not behind the current node;
9. `neg_rootH`       — the root `e` narrowed below the recomputed value;
10. `neg_narrowSemantic` — `tmCheckA = true` but `¬ ValidA`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option`.
-/
import Kepler.Text.TaylorCert.JetTraceCheck
import Kepler.Text.TaylorCert.TraceHmem

namespace Kepler.Text.TaylorCert
namespace JetTraceNeg

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorCert.JetTrace
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero dZeroI dOne dTwo)

set_option autoImplicit false

/-! ## Toy `f x = x 0 * x 1` on `[1,2]^6` -/

def q1 : QR := ⟨1, 0⟩
def q2 : QR := ⟨2, 0⟩

theorem q1_toQ : q1.toQ = 1 := by norm_num [q1, QR.toQ]
theorem q2_toQ : q2.toQ = 2 := by norm_num [q2, QR.toQ]

def toyBox : Box 6 := ⟨fun _ => q1, fun _ => q2⟩

def nodeCoord0 : NNode 6 := ⟨1, 0, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩
def nodeCoord1 : NNode 6 := ⟨1, 1, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩
def nodeMul : NNode 6 := ⟨4, 0, 1, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩

def toyNodes : List (NNode 6) := [nodeCoord0, nodeCoord1, nodeMul]

def toyHints : List (JetQI 6) := (jEvalOpt toyBox [] toyNodes).getD []

/-- The certified root triple. -/
def toyRootJ : JetQI 6 := toyHints.getD 2 (JetQI.zero 6)

theorem toyCheck : jcheckNodes toyBox [] toyNodes toyHints = true := by decide

theorem toyEncl : Encl toyBox toyRootJ (fun x => x 0 * x 1) :=
  jetTraceCheck_node_sound toyCheck 2 (by decide)

/-- **End-to-end `h_mem`** for the toy (all consumed entries). -/
theorem toyHmem : ∀ x ∈ toyBox.toSet, ∀ i j (hij : j ≤ i),
    (toyRootJ.e i j).toQI.mem (partial2 j i (fun x => x 0 * x 1) x) :=
  fun x hx i j hij => toyEncl.e_mem i j hij x hx

/-- The mixed entry covers `[1,1]`; the diagonal covers `0`. -/
theorem toyCovers10 : covers (toyRootJ.e 1 0) (⟨q1, q1⟩ : QI) = true := by decide
theorem toyCovers00 : covers (toyRootJ.e 0 0) (⟨dZero, dZero⟩ : QI) = true := by decide

/-- Coordinate partials of the two linear coordinates (concrete indices). -/
theorem p1_00 (x : Fin 6 → ℝ) : partial1 0 (fun y : Fin 6 → ℝ => y 0) x = 1 := by
  rw [JetTrace.partial1_coord]
  split_ifs with h
  · rfl
  · exact absurd rfl h
theorem p1_01 (x : Fin 6 → ℝ) : partial1 1 (fun y : Fin 6 → ℝ => y 0) x = 0 := by
  rw [JetTrace.partial1_coord]
  split_ifs with h
  · exact absurd h (by simp)
  · rfl
theorem p1_10 (x : Fin 6 → ℝ) : partial1 0 (fun y : Fin 6 → ℝ => y 1) x = 0 := by
  rw [JetTrace.partial1_coord]
  split_ifs with h
  · exact absurd h (by simp)
  · rfl
theorem p1_11 (x : Fin 6 → ℝ) : partial1 1 (fun y : Fin 6 → ℝ => y 1) x = 1 := by
  rw [JetTrace.partial1_coord]
  split_ifs with h
  · rfl
  · exact absurd rfl h
theorem p2z (j i m : Fin 6) (x : Fin 6 → ℝ) :
    partial2 j i (fun y : Fin 6 → ℝ => y m) x = 0 := by
  rw [JetTrace.partial2_coord]

/-- `∂²_{0,1}(x 0 * x 1) = 1` everywhere. -/
theorem partial2_xy (x : Fin 6 → ℝ) : partial2 0 1 (fun y => y 0 * y 1) x = 1 := by
  have hf : ContDiffAt ℝ 2 (fun y : Fin 6 → ℝ => y 0) x := by fun_prop
  have hg : ContDiffAt ℝ 2 (fun y : Fin 6 → ℝ => y 1) x := by fun_prop
  rw [partial2_mul hf hg 0 1, p1_11 x, p1_00 x, p1_01 x, p1_10 x,
    p2z 0 1 1 x, p2z 0 1 0 x]
  ring

/-! ## Adversarial traces for the guarded rules (all rejected) -/

/-- 1D box `[-1,1]`. -/
def sqBox1 : Box 1 := ⟨fun _ => ⟨-1, 0⟩, fun _ => q1⟩
/-- 1D box `[1,4]`. -/
def sqBox14 : Box 1 := ⟨fun _ => q1, fun _ => ⟨4, 0⟩⟩

def nodeCoord1d : NNode 1 := ⟨1, 0, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 1⟩
def nodeInv1d : NNode 1 := ⟨5, 0, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 1⟩
def nodeSqrt1d (b0 b1 : QR) : NNode 1 := ⟨6, 0, 0, dZero, dZero, b0, b1, 0, 0, dZeroJet 1⟩

/-- `inv` on `[-1,1]`: the `dInvOK` guard rejects. -/
theorem neg_invZero :
    (jEvalOpt sqBox1 [] [nodeCoord1d, nodeInv1d]).isSome = false := by decide

/-- `sqrt` on `[-1,1]`: the positivity guard rejects. -/
theorem neg_sqrtNeg :
    (jEvalOpt sqBox1 [] [nodeCoord1d, nodeSqrt1d ⟨1, 1⟩ ⟨3, 1⟩]).isSome = false := by
  decide

/-- `sqrt` on `[1,4]` with bracket `[1/10, 1/5]`: the square test rejects. -/
theorem neg_sqrtBracket :
    (jEvalOpt sqBox14 [] [nodeCoord1d, nodeSqrt1d ⟨1, 9⟩ ⟨1, 4⟩]).isSome = false := by
  decide

/-- Child index not behind the node: rejected. -/
def nodeBadIdx : NNode 1 := ⟨4, 3, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 1⟩
theorem neg_idxOor : (jEvalOpt sqBox14 [] [nodeCoord1d, nodeBadIdx]).isSome = false := by
  decide

/-! ## Declared-data negative controls (toy) -/

/-- Narrow the gradient channel of the root (`0` instead of `1`). -/
def toyNarrowG : List (JetQI 6) :=
  [toyHints.getD 0 (JetQI.zero 6), toyHints.getD 1 (JetQI.zero 6),
   { toyRootJ with g := fun _ => dZeroI }]

theorem neg_narrowG : jcheckNodes toyBox [] toyNodes toyNarrowG = false := by decide

/-- Reversed `e` endpoints on the root entry `(1,0)`. -/
def toyRevE : List (JetQI 6) :=
  [toyHints.getD 0 (JetQI.zero 6), toyHints.getD 1 (JetQI.zero 6),
   { toyRootJ with e := fun i j =>
      if i = 1 ∧ j = 0 then (⟨q2, ⟨-1, 0⟩⟩ : QI) else toyRootJ.e i j }]

theorem neg_revE : jcheckNodes toyBox [] toyNodes toyRevE = false := by decide

/-- Drop the cross terms: `e ≡ 0` at the root. -/
def toyDropCross : List (JetQI 6) :=
  [toyHints.getD 0 (JetQI.zero 6), toyHints.getD 1 (JetQI.zero 6),
   { toyRootJ with e := fun _ _ => (⟨dZero, dZero⟩ : QI) }]

theorem neg_dropCross : jcheckNodes toyBox [] toyNodes toyDropCross = false := by decide

/-- The root `e` narrowed below the recomputed value. -/
def toyNarrowRootE : List (JetQI 6) :=
  [toyHints.getD 0 (JetQI.zero 6), toyHints.getD 1 (JetQI.zero 6),
   { toyRootJ with e := fun _ _ => (⟨dZero, dZero⟩ : QI) }]

theorem neg_rootH : jcheckNodes toyBox [] toyNodes toyNarrowRootE = false := by decide

/-- `x*x` with the wrong pairing (`g_i·g_j` instead of the full product rule). -/
def nodeMulSelf : NNode 6 := ⟨4, 0, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩
def toySelfNodes : List (NNode 6) := [nodeCoord0, nodeMulSelf]
def toySelfHints : List (JetQI 6) := (jEvalOpt toyBox [] toySelfNodes).getD []
def toySelfRoot : JetQI 6 := toySelfHints.getD 1 (JetQI.zero 6)

/-- True `∂²(x*x) = 2`; wiring it as `g_i·g_j = 1` is rejected. -/
def toySelfWrong : List (JetQI 6) :=
  [toySelfHints.getD 0 (JetQI.zero 6),
   { toySelfRoot with e := fun i j => if i = 0 ∧ j = 0 then (⟨q1, q1⟩ : QI) else dZeroI }]

theorem neg_wrongPair : jcheckNodes toyBox [] toySelfNodes toySelfWrong = false := by
  decide

/-! ## Semantic control: consistent narrowing keeps `tmCheckA`, breaks `ValidA` -/

/-- The expansion centre `3/2`. -/
def toyC : QR := ⟨3, 1⟩

def toyData : AffineData 6 where
  c := fun _ => toyC
  w := fun _ => ⟨1, 1⟩
  fint := ⟨⟨9, 3⟩, ⟨9, 3⟩⟩
  gint := fun i => if i = 0 ∨ i = 1 then (⟨⟨3, 1⟩, ⟨3, 1⟩⟩ : QI) else dZeroI
  Hint := fun i j => toyRootJ.e i j

def toyCert : CertA 6 := ⟨toyBox, toyData⟩

theorem toyCheckA : tmCheckA toyCert = true := by decide

theorem toyPartial (x : Fin 6 → ℝ) :
    partial1 0 (fun y => y 0 * y 1) x = x 1 ∧
      partial1 1 (fun y => y 0 * y 1) x = x 0 := by
  have hf : ContDiffAt ℝ 1 (fun y : Fin 6 → ℝ => y 0) x := by fun_prop
  have hg : ContDiffAt ℝ 1 (fun y : Fin 6 → ℝ => y 1) x := by fun_prop
  constructor
  · rw [partial1_mul hf hg 0, p1_10 x, p1_00 x]; ring
  · rw [partial1_mul hf hg 1, p1_11 x, p1_01 x]; ring

/-- Consistent narrowing: `H_int ≡ [0,0]` (the slack only grows, so the data
check still passes). -/
def toyDataNarrow : AffineData 6 :=
  { toyData with Hint := fun _ _ => (⟨dZero, dZero⟩ : QI) }

def toyCertNarrow : CertA 6 := ⟨toyBox, toyDataNarrow⟩

theorem toyCheckNarrow : tmCheckA toyCertNarrow = true := by decide

/-- ... but `ValidA` fails: at `(1,1,…)` the true entry is `1 ∉ [0,0]`. -/
theorem toyNarrowNotValid : ¬ ValidA (fun x => x 0 * x 1) toyBox toyDataNarrow := by
  intro hV
  have hx : (fun _ : Fin 6 => (1 : ℝ)) ∈ toyBox.toSet := by
    intro i
    norm_num [toyBox, q1_toQ, q2_toQ]
  have h := hV.h_mem (fun _ => (1 : ℝ)) hx 1 0 (by norm_num)
  rw [partial2_xy] at h
  norm_num [toyDataNarrow, toyData, dZero, QR.toQ, QI.toQI, QInterval.mem] at h

#print axioms toyHmem
#print axioms toyCheck
#print axioms neg_narrowG
#print axioms neg_revE
#print axioms neg_dropCross
#print axioms neg_wrongPair
#print axioms neg_invZero
#print axioms neg_sqrtNeg
#print axioms neg_sqrtBracket
#print axioms neg_idxOor
#print axioms neg_rootH
#print axioms toyCheckNarrow
#print axioms toyNarrowNotValid

end JetTraceNeg
end Kepler.Text.TaylorCert
