/-
Kepler.Text.TaylorSecond.NLI6.LP829Family.Align829 — lane `lp-829-wave1-close-w2`
(2026-12-09).

Shared DAG templates, leaf-independent `pre829` & `evalFun829` fold alignments,
target real functions, and one-shot leaf terminals for all 5 Wave-1 covers:
  1. `targetMain829` (88-node Branch-S, 2 sqrt, tag pairs (11,11) and (12,11));
  2. `targetX4lb829` (41-node pure 5D polynomial, `x4* > 2`);
  3. `targetDen2` / `targetDen3` (42-node inv-free 2-sqrt Mobius denominators);
  4. `targetP3d` (58-node parameterized 3D polynomial, 8 corners of `(x4,x5,x6)`).

Generated whole-file by `emit_all_829.py`. Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.LP829Family.Kit829

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace LP829Family

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero QR.toQ)
open Kepler.Text.TaylorCert.Packed

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-! ## 0. Root boxes and fold helper -/

def rootBox5D : BoxN 5 := (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(39 : Int), 9⟩, ⟨(63 : Int), 24⟩] : BoxN 5)
def rootBox3D : BoxN 3 := (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3)

private theorem fold_step {n : Nat} {acc : List ((Fin n → ℝ) → ℝ)} {nd : NNode n}
    {rest : List (NNode n)} {f : (Fin n → ℝ) → ℝ} {out : Option (List ((Fin n → ℝ) → ℝ))}
    (h1 : evalFun829 acc nd = some f) (h2 : Fold evalFun829 rest (f :: acc) = out) :
    Fold evalFun829 (nd :: rest) acc = out := by simp only [Fold, h1, h2]

/-! ## 1. Main Branch-S (88 nodes, 5D, 2 sqrt, tag pairs (11,11) and (12,11)) -/

noncomputable def targetMain829 (x : Fin 5 → ℝ) : ℝ :=
  let y1 := x 0; let y2 := x 1; let y3 := x 2; let y5 := x 3; let y6 := x 4
  let x1 := y1 * y1; let x2 := y2 * y2; let x3 := y3 * y3; let x5 := y5 * y5; let x6 := y6 * y6
  let u126 := x1 * (2 * (x2 + x6) - x1) - (x2 - x6) * (x2 - x6)
  let u135 := x1 * (2 * (x3 + x5) - x1) - (x3 - x5) * (x3 - x5)
  let s126 := Real.sqrt u126
  let s135 := Real.sqrt u135
  let p126 := x1 + x2 - x6
  let p135 := x1 + x3 - x5
  let scp1 := Real.sqrt (1833 / 1000 : ℝ)
  let twoSc := 2 * Real.sqrt (833 / 1000 : ℝ)
  let q2 := scp1 * (p135 * s126)
  let q3 := scp1 * (p126 * s135)
  let w2 := twoSc * (y1 * y2)
  let w3 := twoSc * (y1 * y3)
  let num2 := (2 * p126 - w2) * s135 - 2 * q2
  let den2 := (p126 + 2 * w2) * s135 - q2
  let u2 := num2 * den2⁻¹
  let num3 := (2 * p135 + w3) * s126 - 2 * q3
  let den3 := (2 * w3 - p135) * s126 + q3
  let u3 := num3 * den3⁻¹
  let d2 := (Real.pi / 2 + Real.arctan (1 / 2 : ℝ)) + Real.arctan u2
  let d3 := (Real.pi / 2 - Real.arctan (1 / 2 : ℝ)) + Real.arctan u3
  let cLy := const1 * (25 / 13 : ℝ)
  let rho1 := 1 + cLy * (y1 - 2)
  let rho2 := 1 + cLy * (y2 - 2)
  let rho3 := 1 + cLy * (y3 - 2)
  (rho1 * Real.arctan (Real.sqrt (833 / 1000 : ℝ)) + (rho2 * d2 + rho3 * d3)) -
    ((1 + const1) * Real.pi - 13 / 500)

def nodesSPre : List (NNode 5) := [
  ⟨1, 0, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨1, 1, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨1, 2, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨1, 3, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨1, 4, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 0, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 1, 1, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 2, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 3, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 4, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨0, 0, 0, ⟨(1 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨0, 0, 0, ⟨(2 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 6, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 6, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 11, 13, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 14, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 5, 15, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 12, 12, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 16, 17, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 7, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 7, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 11, 20, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 21, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 5, 22, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 19, 19, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 23, 24, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩
]
def mkSqrtS1 (s0 s1 s2 s3 : QR) : NNode 5 := ⟨6, 18, 0, s0, s1, s2, s3, 0, 0, dZeroJet 5⟩
def mkSqrtS2 (s4 s5 s6 s7 : QR) : NNode 5 := ⟨6, 25, 0, s4, s5, s6, s7, 0, 0, dZeroJet 5⟩
def nodesSMid : List (NNode 5) := [
  ⟨2, 5, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 28, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 5, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 30, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨7, 0, 0, dZero, dZero, dZero, dZero, 0, 0, litSqrtCp1 5⟩,
  ⟨7, 1, 0, dZero, dZero, dZero, dZero, 0, 0, litTwoSqrtC 5⟩,
  ⟨4, 31, 26, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 32, 34, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 29, 27, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 32, 36, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 0, 1, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 33, 38, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 0, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 33, 40, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 11, 29, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 42, 39, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 43, 27, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 11, 35, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 44, 45, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 11, 39, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 29, 47, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 48, 27, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 49, 35, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨5, 50, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 46, 51, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 11, 31, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 53, 41, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 54, 26, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 11, 37, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 55, 56, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 11, 41, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 58, 31, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 59, 26, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 60, 37, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨5, 61, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 57, 62, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨7, 3, 0, dZero, dZero, dZero, dZero, 0, 0, litPi2PlusAh 5⟩
]
def atanSA11 : NNode 5 := ⟨11, 52, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩
def atanSA12 : NNode 5 := ⟨12, 52, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩
def nodesSPost : List (NNode 5) := [
  ⟨2, 64, 65, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨7, 4, 0, dZero, dZero, dZero, dZero, 0, 0, litPi2MinusAh 5⟩,
  ⟨11, 63, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 67, 68, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨7, 5, 0, dZero, dZero, dZero, dZero, 0, 0, litCLy 5⟩,
  ⟨3, 0, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 70, 71, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 10, 72, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 1, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 70, 74, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 10, 75, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 2, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 70, 77, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 10, 78, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨7, 2, 0, dZero, dZero, dZero, dZero, 0, 0, litDih1 5⟩,
  ⟨4, 73, 80, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 76, 66, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 79, 69, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 82, 83, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 81, 84, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨7, 6, 0, dZero, dZero, dZero, dZero, 0, 0, litConstSub 5⟩,
  ⟨3, 85, 86, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩
]
def nodesS11 (s0 s1 s2 s3 s4 s5 s6 s7 : QR) : List (NNode 5) :=
  nodesSPre ++ [mkSqrtS1 s0 s1 s2 s3, mkSqrtS2 s4 s5 s6 s7] ++ nodesSMid ++ [atanSA11] ++ nodesSPost
def nodesS12 (s0 s1 s2 s3 s4 s5 s6 s7 : QR) : List (NNode 5) :=
  nodesSPre ++ [mkSqrtS1 s0 s1 s2 s3, mkSqrtS2 s4 s5 s6 s7] ++ nodesSMid ++ [atanSA12] ++ nodesSPost
private theorem preS_ok : nodesSPre.all pre829 = true := by decide +kernel
private theorem midS_ok : nodesSMid.all pre829 = true := by decide +kernel
private theorem postS_ok : nodesSPost.all pre829 = true := by decide +kernel
private theorem sqrtS1_ok (s0 s1 s2 s3 : QR) : pre829 (mkSqrtS1 s0 s1 s2 s3) = true := rfl
private theorem sqrtS2_ok (s4 s5 s6 s7 : QR) : pre829 (mkSqrtS2 s4 s5 s6 s7) = true := rfl
private theorem atanSA11_ok : pre829 atanSA11 = true := rfl
private theorem atanSA12_ok : pre829 atanSA12 = true := rfl
theorem nodesS11_pre829 (s0 s1 s2 s3 s4 s5 s6 s7 : QR) :
    (nodesS11 s0 s1 s2 s3 s4 s5 s6 s7).all pre829 = true := by
  simp only [nodesS11, List.all_append, List.all_cons, List.all_nil,
    preS_ok, midS_ok, postS_ok, sqrtS1_ok, sqrtS2_ok, atanSA11_ok, Bool.and_true]
theorem nodesS12_pre829 (s0 s1 s2 s3 s4 s5 s6 s7 : QR) :
    (nodesS12 s0 s1 s2 s3 s4 s5 s6 s7).all pre829 = true := by
  simp only [nodesS12, List.all_append, List.all_cons, List.all_nil,
    preS_ok, midS_ok, postS_ok, sqrtS1_ok, sqrtS2_ok, atanSA12_ok, Bool.and_true]
private noncomputable def fS_0 : (Fin 5 → ℝ) → ℝ := fun x => x ⟨0, by omega⟩
private noncomputable def fS_1 : (Fin 5 → ℝ) → ℝ := fun x => x ⟨1, by omega⟩
private noncomputable def fS_2 : (Fin 5 → ℝ) → ℝ := fun x => x ⟨2, by omega⟩
private noncomputable def fS_3 : (Fin 5 → ℝ) → ℝ := fun x => x ⟨3, by omega⟩
private noncomputable def fS_4 : (Fin 5 → ℝ) → ℝ := fun x => x ⟨4, by omega⟩
private noncomputable def fS_5 : (Fin 5 → ℝ) → ℝ := fun x => fS_0 x * fS_0 x
private noncomputable def fS_6 : (Fin 5 → ℝ) → ℝ := fun x => fS_1 x * fS_1 x
private noncomputable def fS_7 : (Fin 5 → ℝ) → ℝ := fun x => fS_2 x * fS_2 x
private noncomputable def fS_8 : (Fin 5 → ℝ) → ℝ := fun x => fS_3 x * fS_3 x
private noncomputable def fS_9 : (Fin 5 → ℝ) → ℝ := fun x => fS_4 x * fS_4 x
private noncomputable def fS_10 : (Fin 5 → ℝ) → ℝ := fun _ => (((((⟨(1 : Int), 0⟩ : QR).n : ℚ) / ((((⟨(1 : Int), 0⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def fS_11 : (Fin 5 → ℝ) → ℝ := fun _ => (((((⟨(2 : Int), 0⟩ : QR).n : ℚ) / ((((⟨(2 : Int), 0⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def fS_12 : (Fin 5 → ℝ) → ℝ := fun x => fS_6 x - fS_9 x
private noncomputable def fS_13 : (Fin 5 → ℝ) → ℝ := fun x => fS_6 x + fS_9 x
private noncomputable def fS_14 : (Fin 5 → ℝ) → ℝ := fun x => fS_11 x * fS_13 x
private noncomputable def fS_15 : (Fin 5 → ℝ) → ℝ := fun x => fS_14 x - fS_5 x
private noncomputable def fS_16 : (Fin 5 → ℝ) → ℝ := fun x => fS_5 x * fS_15 x
private noncomputable def fS_17 : (Fin 5 → ℝ) → ℝ := fun x => fS_12 x * fS_12 x
private noncomputable def fS_18 : (Fin 5 → ℝ) → ℝ := fun x => fS_16 x - fS_17 x
private noncomputable def fS_19 : (Fin 5 → ℝ) → ℝ := fun x => fS_7 x - fS_8 x
private noncomputable def fS_20 : (Fin 5 → ℝ) → ℝ := fun x => fS_7 x + fS_8 x
private noncomputable def fS_21 : (Fin 5 → ℝ) → ℝ := fun x => fS_11 x * fS_20 x
private noncomputable def fS_22 : (Fin 5 → ℝ) → ℝ := fun x => fS_21 x - fS_5 x
private noncomputable def fS_23 : (Fin 5 → ℝ) → ℝ := fun x => fS_5 x * fS_22 x
private noncomputable def fS_24 : (Fin 5 → ℝ) → ℝ := fun x => fS_19 x * fS_19 x
private noncomputable def fS_25 : (Fin 5 → ℝ) → ℝ := fun x => fS_23 x - fS_24 x
private noncomputable def fS_26 : (Fin 5 → ℝ) → ℝ := fun x => Real.sqrt (fS_18 x)
private noncomputable def fS_27 : (Fin 5 → ℝ) → ℝ := fun x => Real.sqrt (fS_25 x)
private noncomputable def fS_28 : (Fin 5 → ℝ) → ℝ := fun x => fS_5 x + fS_6 x
private noncomputable def fS_29 : (Fin 5 → ℝ) → ℝ := fun x => fS_28 x - fS_9 x
private noncomputable def fS_30 : (Fin 5 → ℝ) → ℝ := fun x => fS_5 x + fS_7 x
private noncomputable def fS_31 : (Fin 5 → ℝ) → ℝ := fun x => fS_30 x - fS_8 x
private noncomputable def fS_32 : (Fin 5 → ℝ) → ℝ := fun _ => val829 0
private noncomputable def fS_33 : (Fin 5 → ℝ) → ℝ := fun _ => val829 1
private noncomputable def fS_34 : (Fin 5 → ℝ) → ℝ := fun x => fS_31 x * fS_26 x
private noncomputable def fS_35 : (Fin 5 → ℝ) → ℝ := fun x => fS_32 x * fS_34 x
private noncomputable def fS_36 : (Fin 5 → ℝ) → ℝ := fun x => fS_29 x * fS_27 x
private noncomputable def fS_37 : (Fin 5 → ℝ) → ℝ := fun x => fS_32 x * fS_36 x
private noncomputable def fS_38 : (Fin 5 → ℝ) → ℝ := fun x => fS_0 x * fS_1 x
private noncomputable def fS_39 : (Fin 5 → ℝ) → ℝ := fun x => fS_33 x * fS_38 x
private noncomputable def fS_40 : (Fin 5 → ℝ) → ℝ := fun x => fS_0 x * fS_2 x
private noncomputable def fS_41 : (Fin 5 → ℝ) → ℝ := fun x => fS_33 x * fS_40 x
private noncomputable def fS_42 : (Fin 5 → ℝ) → ℝ := fun x => fS_11 x * fS_29 x
private noncomputable def fS_43 : (Fin 5 → ℝ) → ℝ := fun x => fS_42 x - fS_39 x
private noncomputable def fS_44 : (Fin 5 → ℝ) → ℝ := fun x => fS_43 x * fS_27 x
private noncomputable def fS_45 : (Fin 5 → ℝ) → ℝ := fun x => fS_11 x * fS_35 x
private noncomputable def fS_46 : (Fin 5 → ℝ) → ℝ := fun x => fS_44 x - fS_45 x
private noncomputable def fS_47 : (Fin 5 → ℝ) → ℝ := fun x => fS_11 x * fS_39 x
private noncomputable def fS_48 : (Fin 5 → ℝ) → ℝ := fun x => fS_29 x + fS_47 x
private noncomputable def fS_49 : (Fin 5 → ℝ) → ℝ := fun x => fS_48 x * fS_27 x
private noncomputable def fS_50 : (Fin 5 → ℝ) → ℝ := fun x => fS_49 x - fS_35 x
private noncomputable def fS_51 : (Fin 5 → ℝ) → ℝ := fun x => (fS_50 x)⁻¹
private noncomputable def fS_52 : (Fin 5 → ℝ) → ℝ := fun x => fS_46 x * fS_51 x
private noncomputable def fS_53 : (Fin 5 → ℝ) → ℝ := fun x => fS_11 x * fS_31 x
private noncomputable def fS_54 : (Fin 5 → ℝ) → ℝ := fun x => fS_53 x + fS_41 x
private noncomputable def fS_55 : (Fin 5 → ℝ) → ℝ := fun x => fS_54 x * fS_26 x
private noncomputable def fS_56 : (Fin 5 → ℝ) → ℝ := fun x => fS_11 x * fS_37 x
private noncomputable def fS_57 : (Fin 5 → ℝ) → ℝ := fun x => fS_55 x - fS_56 x
private noncomputable def fS_58 : (Fin 5 → ℝ) → ℝ := fun x => fS_11 x * fS_41 x
private noncomputable def fS_59 : (Fin 5 → ℝ) → ℝ := fun x => fS_58 x - fS_31 x
private noncomputable def fS_60 : (Fin 5 → ℝ) → ℝ := fun x => fS_59 x * fS_26 x
private noncomputable def fS_61 : (Fin 5 → ℝ) → ℝ := fun x => fS_60 x + fS_37 x
private noncomputable def fS_62 : (Fin 5 → ℝ) → ℝ := fun x => (fS_61 x)⁻¹
private noncomputable def fS_63 : (Fin 5 → ℝ) → ℝ := fun x => fS_57 x * fS_62 x
private noncomputable def fS_64 : (Fin 5 → ℝ) → ℝ := fun _ => val829 3
private noncomputable def fS_65 : (Fin 5 → ℝ) → ℝ := fun x => Real.arctan (fS_52 x)
private noncomputable def fS_66 : (Fin 5 → ℝ) → ℝ := fun x => fS_64 x + fS_65 x
private noncomputable def fS_67 : (Fin 5 → ℝ) → ℝ := fun _ => val829 4
private noncomputable def fS_68 : (Fin 5 → ℝ) → ℝ := fun x => Real.arctan (fS_63 x)
private noncomputable def fS_69 : (Fin 5 → ℝ) → ℝ := fun x => fS_67 x + fS_68 x
private noncomputable def fS_70 : (Fin 5 → ℝ) → ℝ := fun _ => val829 5
private noncomputable def fS_71 : (Fin 5 → ℝ) → ℝ := fun x => fS_0 x - fS_11 x
private noncomputable def fS_72 : (Fin 5 → ℝ) → ℝ := fun x => fS_70 x * fS_71 x
private noncomputable def fS_73 : (Fin 5 → ℝ) → ℝ := fun x => fS_10 x + fS_72 x
private noncomputable def fS_74 : (Fin 5 → ℝ) → ℝ := fun x => fS_1 x - fS_11 x
private noncomputable def fS_75 : (Fin 5 → ℝ) → ℝ := fun x => fS_70 x * fS_74 x
private noncomputable def fS_76 : (Fin 5 → ℝ) → ℝ := fun x => fS_10 x + fS_75 x
private noncomputable def fS_77 : (Fin 5 → ℝ) → ℝ := fun x => fS_2 x - fS_11 x
private noncomputable def fS_78 : (Fin 5 → ℝ) → ℝ := fun x => fS_70 x * fS_77 x
private noncomputable def fS_79 : (Fin 5 → ℝ) → ℝ := fun x => fS_10 x + fS_78 x
private noncomputable def fS_80 : (Fin 5 → ℝ) → ℝ := fun _ => val829 2
private noncomputable def fS_81 : (Fin 5 → ℝ) → ℝ := fun x => fS_73 x * fS_80 x
private noncomputable def fS_82 : (Fin 5 → ℝ) → ℝ := fun x => fS_76 x * fS_66 x
private noncomputable def fS_83 : (Fin 5 → ℝ) → ℝ := fun x => fS_79 x * fS_69 x
private noncomputable def fS_84 : (Fin 5 → ℝ) → ℝ := fun x => fS_82 x + fS_83 x
private noncomputable def fS_85 : (Fin 5 → ℝ) → ℝ := fun x => fS_81 x + fS_84 x
private noncomputable def fS_86 : (Fin 5 → ℝ) → ℝ := fun _ => val829 6
private noncomputable def fS_87 : (Fin 5 → ℝ) → ℝ := fun x => fS_85 x - fS_86 x
private theorem fold_nodesS11_raw (s0 s1 s2 s3 s4 s5 s6 s7 : QR) :
    Fold evalFun829 (nodesS11 s0 s1 s2 s3 s4 s5 s6 s7) [] = some (fS_87 :: [fS_86, fS_85, fS_84, fS_83, fS_82, fS_81, fS_80, fS_79, fS_78, fS_77, fS_76, fS_75, fS_74, fS_73, fS_72, fS_71, fS_70, fS_69, fS_68, fS_67, fS_66, fS_65, fS_64, fS_63, fS_62, fS_61, fS_60, fS_59, fS_58, fS_57, fS_56, fS_55, fS_54, fS_53, fS_52, fS_51, fS_50, fS_49, fS_48, fS_47, fS_46, fS_45, fS_44, fS_43, fS_42, fS_41, fS_40, fS_39, fS_38, fS_37, fS_36, fS_35, fS_34, fS_33, fS_32, fS_31, fS_30, fS_29, fS_28, fS_27, fS_26, fS_25, fS_24, fS_23, fS_22, fS_21, fS_20, fS_19, fS_18, fS_17, fS_16, fS_15, fS_14, fS_13, fS_12, fS_11, fS_10, fS_9, fS_8, fS_7, fS_6, fS_5, fS_4, fS_3, fS_2, fS_1, fS_0]) := by
  dsimp only [nodesS11, nodesSPre, nodesSMid, nodesSPost, mkSqrtS1, mkSqrtS2, atanSA11, atanSA12, List.cons_append, List.nil_append]
  refine fold_step (f := fS_0) rfl ?_; refine fold_step (f := fS_1) rfl ?_; refine fold_step (f := fS_2) rfl ?_; refine fold_step (f := fS_3) rfl ?_; refine fold_step (f := fS_4) rfl ?_
  refine fold_step (f := fS_5) rfl ?_; refine fold_step (f := fS_6) rfl ?_; refine fold_step (f := fS_7) rfl ?_; refine fold_step (f := fS_8) rfl ?_; refine fold_step (f := fS_9) rfl ?_
  refine fold_step (f := fS_10) rfl ?_; refine fold_step (f := fS_11) rfl ?_; refine fold_step (f := fS_12) rfl ?_; refine fold_step (f := fS_13) rfl ?_; refine fold_step (f := fS_14) rfl ?_
  refine fold_step (f := fS_15) rfl ?_; refine fold_step (f := fS_16) rfl ?_; refine fold_step (f := fS_17) rfl ?_; refine fold_step (f := fS_18) rfl ?_; refine fold_step (f := fS_19) rfl ?_
  refine fold_step (f := fS_20) rfl ?_; refine fold_step (f := fS_21) rfl ?_; refine fold_step (f := fS_22) rfl ?_; refine fold_step (f := fS_23) rfl ?_; refine fold_step (f := fS_24) rfl ?_
  refine fold_step (f := fS_25) rfl ?_; refine fold_step (f := fS_26) rfl ?_; refine fold_step (f := fS_27) rfl ?_; refine fold_step (f := fS_28) rfl ?_; refine fold_step (f := fS_29) rfl ?_
  refine fold_step (f := fS_30) rfl ?_; refine fold_step (f := fS_31) rfl ?_; refine fold_step (f := fS_32) rfl ?_; refine fold_step (f := fS_33) rfl ?_; refine fold_step (f := fS_34) rfl ?_
  refine fold_step (f := fS_35) rfl ?_; refine fold_step (f := fS_36) rfl ?_; refine fold_step (f := fS_37) rfl ?_; refine fold_step (f := fS_38) rfl ?_; refine fold_step (f := fS_39) rfl ?_
  refine fold_step (f := fS_40) rfl ?_; refine fold_step (f := fS_41) rfl ?_; refine fold_step (f := fS_42) rfl ?_; refine fold_step (f := fS_43) rfl ?_; refine fold_step (f := fS_44) rfl ?_
  refine fold_step (f := fS_45) rfl ?_; refine fold_step (f := fS_46) rfl ?_; refine fold_step (f := fS_47) rfl ?_; refine fold_step (f := fS_48) rfl ?_; refine fold_step (f := fS_49) rfl ?_
  refine fold_step (f := fS_50) rfl ?_; refine fold_step (f := fS_51) rfl ?_; refine fold_step (f := fS_52) rfl ?_; refine fold_step (f := fS_53) rfl ?_; refine fold_step (f := fS_54) rfl ?_
  refine fold_step (f := fS_55) rfl ?_; refine fold_step (f := fS_56) rfl ?_; refine fold_step (f := fS_57) rfl ?_; refine fold_step (f := fS_58) rfl ?_; refine fold_step (f := fS_59) rfl ?_
  refine fold_step (f := fS_60) rfl ?_; refine fold_step (f := fS_61) rfl ?_; refine fold_step (f := fS_62) rfl ?_; refine fold_step (f := fS_63) rfl ?_; refine fold_step (f := fS_64) rfl ?_
  refine fold_step (f := fS_65) rfl ?_; refine fold_step (f := fS_66) rfl ?_; refine fold_step (f := fS_67) rfl ?_; refine fold_step (f := fS_68) rfl ?_; refine fold_step (f := fS_69) rfl ?_
  refine fold_step (f := fS_70) rfl ?_; refine fold_step (f := fS_71) rfl ?_; refine fold_step (f := fS_72) rfl ?_; refine fold_step (f := fS_73) rfl ?_; refine fold_step (f := fS_74) rfl ?_
  refine fold_step (f := fS_75) rfl ?_; refine fold_step (f := fS_76) rfl ?_; refine fold_step (f := fS_77) rfl ?_; refine fold_step (f := fS_78) rfl ?_; refine fold_step (f := fS_79) rfl ?_
  refine fold_step (f := fS_80) rfl ?_; refine fold_step (f := fS_81) rfl ?_; refine fold_step (f := fS_82) rfl ?_; refine fold_step (f := fS_83) rfl ?_; refine fold_step (f := fS_84) rfl ?_
  refine fold_step (f := fS_85) rfl ?_; refine fold_step (f := fS_86) rfl ?_; refine fold_step (f := fS_87) rfl ?_
  rfl
private theorem fold_nodesS12_raw (s0 s1 s2 s3 s4 s5 s6 s7 : QR) :
    Fold evalFun829 (nodesS12 s0 s1 s2 s3 s4 s5 s6 s7) [] = some (fS_87 :: [fS_86, fS_85, fS_84, fS_83, fS_82, fS_81, fS_80, fS_79, fS_78, fS_77, fS_76, fS_75, fS_74, fS_73, fS_72, fS_71, fS_70, fS_69, fS_68, fS_67, fS_66, fS_65, fS_64, fS_63, fS_62, fS_61, fS_60, fS_59, fS_58, fS_57, fS_56, fS_55, fS_54, fS_53, fS_52, fS_51, fS_50, fS_49, fS_48, fS_47, fS_46, fS_45, fS_44, fS_43, fS_42, fS_41, fS_40, fS_39, fS_38, fS_37, fS_36, fS_35, fS_34, fS_33, fS_32, fS_31, fS_30, fS_29, fS_28, fS_27, fS_26, fS_25, fS_24, fS_23, fS_22, fS_21, fS_20, fS_19, fS_18, fS_17, fS_16, fS_15, fS_14, fS_13, fS_12, fS_11, fS_10, fS_9, fS_8, fS_7, fS_6, fS_5, fS_4, fS_3, fS_2, fS_1, fS_0]) := by
  dsimp only [nodesS12, nodesSPre, nodesSMid, nodesSPost, mkSqrtS1, mkSqrtS2, atanSA11, atanSA12, List.cons_append, List.nil_append]
  refine fold_step (f := fS_0) rfl ?_; refine fold_step (f := fS_1) rfl ?_; refine fold_step (f := fS_2) rfl ?_; refine fold_step (f := fS_3) rfl ?_; refine fold_step (f := fS_4) rfl ?_
  refine fold_step (f := fS_5) rfl ?_; refine fold_step (f := fS_6) rfl ?_; refine fold_step (f := fS_7) rfl ?_; refine fold_step (f := fS_8) rfl ?_; refine fold_step (f := fS_9) rfl ?_
  refine fold_step (f := fS_10) rfl ?_; refine fold_step (f := fS_11) rfl ?_; refine fold_step (f := fS_12) rfl ?_; refine fold_step (f := fS_13) rfl ?_; refine fold_step (f := fS_14) rfl ?_
  refine fold_step (f := fS_15) rfl ?_; refine fold_step (f := fS_16) rfl ?_; refine fold_step (f := fS_17) rfl ?_; refine fold_step (f := fS_18) rfl ?_; refine fold_step (f := fS_19) rfl ?_
  refine fold_step (f := fS_20) rfl ?_; refine fold_step (f := fS_21) rfl ?_; refine fold_step (f := fS_22) rfl ?_; refine fold_step (f := fS_23) rfl ?_; refine fold_step (f := fS_24) rfl ?_
  refine fold_step (f := fS_25) rfl ?_; refine fold_step (f := fS_26) rfl ?_; refine fold_step (f := fS_27) rfl ?_; refine fold_step (f := fS_28) rfl ?_; refine fold_step (f := fS_29) rfl ?_
  refine fold_step (f := fS_30) rfl ?_; refine fold_step (f := fS_31) rfl ?_; refine fold_step (f := fS_32) rfl ?_; refine fold_step (f := fS_33) rfl ?_; refine fold_step (f := fS_34) rfl ?_
  refine fold_step (f := fS_35) rfl ?_; refine fold_step (f := fS_36) rfl ?_; refine fold_step (f := fS_37) rfl ?_; refine fold_step (f := fS_38) rfl ?_; refine fold_step (f := fS_39) rfl ?_
  refine fold_step (f := fS_40) rfl ?_; refine fold_step (f := fS_41) rfl ?_; refine fold_step (f := fS_42) rfl ?_; refine fold_step (f := fS_43) rfl ?_; refine fold_step (f := fS_44) rfl ?_
  refine fold_step (f := fS_45) rfl ?_; refine fold_step (f := fS_46) rfl ?_; refine fold_step (f := fS_47) rfl ?_; refine fold_step (f := fS_48) rfl ?_; refine fold_step (f := fS_49) rfl ?_
  refine fold_step (f := fS_50) rfl ?_; refine fold_step (f := fS_51) rfl ?_; refine fold_step (f := fS_52) rfl ?_; refine fold_step (f := fS_53) rfl ?_; refine fold_step (f := fS_54) rfl ?_
  refine fold_step (f := fS_55) rfl ?_; refine fold_step (f := fS_56) rfl ?_; refine fold_step (f := fS_57) rfl ?_; refine fold_step (f := fS_58) rfl ?_; refine fold_step (f := fS_59) rfl ?_
  refine fold_step (f := fS_60) rfl ?_; refine fold_step (f := fS_61) rfl ?_; refine fold_step (f := fS_62) rfl ?_; refine fold_step (f := fS_63) rfl ?_; refine fold_step (f := fS_64) rfl ?_
  refine fold_step (f := fS_65) rfl ?_; refine fold_step (f := fS_66) rfl ?_; refine fold_step (f := fS_67) rfl ?_; refine fold_step (f := fS_68) rfl ?_; refine fold_step (f := fS_69) rfl ?_
  refine fold_step (f := fS_70) rfl ?_; refine fold_step (f := fS_71) rfl ?_; refine fold_step (f := fS_72) rfl ?_; refine fold_step (f := fS_73) rfl ?_; refine fold_step (f := fS_74) rfl ?_
  refine fold_step (f := fS_75) rfl ?_; refine fold_step (f := fS_76) rfl ?_; refine fold_step (f := fS_77) rfl ?_; refine fold_step (f := fS_78) rfl ?_; refine fold_step (f := fS_79) rfl ?_
  refine fold_step (f := fS_80) rfl ?_; refine fold_step (f := fS_81) rfl ?_; refine fold_step (f := fS_82) rfl ?_; refine fold_step (f := fS_83) rfl ?_; refine fold_step (f := fS_84) rfl ?_
  refine fold_step (f := fS_85) rfl ?_; refine fold_step (f := fS_86) rfl ?_; refine fold_step (f := fS_87) rfl ?_
  rfl
private theorem fS_87_eq : fS_87 = targetMain829 := by
  funext x
  simp only [fS_87, fS_86, fS_85, fS_84, fS_83, fS_82, fS_81, fS_80, fS_79, fS_78, fS_77, fS_76, fS_75, fS_74, fS_73, fS_72, fS_71, fS_70, fS_69, fS_68, fS_67, fS_66, fS_65, fS_64, fS_63, fS_62, fS_61, fS_60, fS_59, fS_58, fS_57, fS_56, fS_55, fS_54, fS_53, fS_52, fS_51, fS_50, fS_49, fS_48, fS_47, fS_46, fS_45, fS_44, fS_43, fS_42, fS_41, fS_40, fS_39, fS_38, fS_37, fS_36, fS_35, fS_34, fS_33, fS_32, fS_31, fS_30, fS_29, fS_28, fS_27, fS_26, fS_25, fS_24, fS_23, fS_22, fS_21, fS_20, fS_19, fS_18, fS_17, fS_16, fS_15, fS_14, fS_13, fS_12, fS_11, fS_10, fS_9, fS_8, fS_7, fS_6, fS_5, fS_4, fS_3, fS_2, fS_1, fS_0, targetMain829, val829,
    show (⟨0, by omega⟩ : Fin 5) = 0 from rfl, show (⟨1, by omega⟩ : Fin 5) = 1 from rfl,
    show (⟨2, by omega⟩ : Fin 5) = 2 from rfl, show (⟨3, by omega⟩ : Fin 5) = 3 from rfl,
    show (⟨4, by omega⟩ : Fin 5) = 4 from rfl]
  norm_num
theorem fold_nodesS11 (s0 s1 s2 s3 s4 s5 s6 s7 : QR) :
    ∃ fs, Fold evalFun829 (nodesS11 s0 s1 s2 s3 s4 s5 s6 s7) [] = some (targetMain829 :: fs) := by
  rw [← fS_87_eq]; exact ⟨_, fold_nodesS11_raw s0 s1 s2 s3 s4 s5 s6 s7⟩
theorem fold_nodesS12 (s0 s1 s2 s3 s4 s5 s6 s7 : QR) :
    ∃ fs, Fold evalFun829 (nodesS12 s0 s1 s2 s3 s4 s5 s6 s7) [] = some (targetMain829 :: fs) := by
  rw [← fS_87_eq]; exact ⟨_, fold_nodesS12_raw s0 s1 s2 s3 s4 s5 s6 s7⟩

theorem leafMain11 (lo hi cq wq : Fin 5 → QR) (s0 s1 s2 s3 s4 s5 s6 s7 : QR)
    (hok : boxOkBN lo hi cq wq = true)
    (hpack : pCheckFuseSymK2 lit7P829
      (wp829 ⟨lo, hi, cq, wq, nodesS11 s0 s1 s2 s3 s4 s5 s6 s7⟩)
      ⟨lo, hi, cq, wq, nodesS11 s0 s1 s2 s3 s4 s5 s6 s7⟩ = true) :
    ∀ x, (BoxN.mk lo hi).mem x → 0 < targetMain829 x :=
  leaf829_of_packed lo hi cq wq (nodesS11 s0 s1 s2 s3 s4 s5 s6 s7)
    (nodesS11_pre829 s0 s1 s2 s3 s4 s5 s6 s7) (fold_nodesS11 s0 s1 s2 s3 s4 s5 s6 s7) hok hpack

theorem leafMain12 (lo hi cq wq : Fin 5 → QR) (s0 s1 s2 s3 s4 s5 s6 s7 : QR)
    (hok : boxOkBN lo hi cq wq = true)
    (hpack : pCheckFuseSymK2 lit7P829
      (wp829 ⟨lo, hi, cq, wq, nodesS12 s0 s1 s2 s3 s4 s5 s6 s7⟩)
      ⟨lo, hi, cq, wq, nodesS12 s0 s1 s2 s3 s4 s5 s6 s7⟩ = true) :
    ∀ x, (BoxN.mk lo hi).mem x → 0 < targetMain829 x :=
  leaf829_of_packed lo hi cq wq (nodesS12 s0 s1 s2 s3 s4 s5 s6 s7)
    (nodesS12_pre829 s0 s1 s2 s3 s4 s5 s6 s7) (fold_nodesS12 s0 s1 s2 s3 s4 s5 s6 s7) hok hpack

/-! ## 2. Prereq 1: `x4*(0.833) > 2` (41 nodes, 5D pure polynomial) -/

noncomputable def targetX4lb829 (x : Fin 5 → ℝ) : ℝ :=
  let y1 := x 0; let y2 := x 1; let y3 := x 2; let y5 := x 3; let y6 := x 4
  let x1 := y1 * y1; let x2 := y2 * y2; let x3 := y3 * y3; let x5 := y5 * y5; let x6 := y6 * y6
  let s2356 := (x2 + x3) + (x5 + x6)
  let d4 := (x2 - x6) * (x5 - x3) + x1 * ((s2356 - x1) - 4)
  let u126 := x1 * (2 * (x2 + x6) - x1) - (x2 - x6) * (x2 - x6)
  let u135 := x1 * (2 * (x3 + x5) - x1) - (x3 - x5) * (x3 - x5)
  (1833 / 1000 : ℝ) * (d4 * d4) - u126 * u135

def nodesX4lb : List (NNode 5) := [
  ⟨1, 0, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨1, 1, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨1, 2, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨1, 3, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨1, 4, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 0, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 1, 1, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 2, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 3, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 4, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨0, 0, 0, ⟨(2 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨0, 0, 0, ⟨(4 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 6, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 8, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 12, 13, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 6, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 8, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 15, 16, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 14, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 18, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 5, 19, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 17, 20, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 6, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 6, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 10, 23, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 24, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 5, 25, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 22, 22, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 26, 27, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 7, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 7, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 10, 30, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 31, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 5, 32, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 29, 29, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 33, 34, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 28, 35, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨0, 0, 0, ⟨(1833 : Int), 999⟩, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 21, 21, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 37, 38, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 39, 36, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩
]
theorem nodesX4lb_pre829 : nodesX4lb.all pre829 = true := by decide +kernel
private noncomputable def fLb_0 : (Fin 5 → ℝ) → ℝ := fun x => x ⟨0, by omega⟩
private noncomputable def fLb_1 : (Fin 5 → ℝ) → ℝ := fun x => x ⟨1, by omega⟩
private noncomputable def fLb_2 : (Fin 5 → ℝ) → ℝ := fun x => x ⟨2, by omega⟩
private noncomputable def fLb_3 : (Fin 5 → ℝ) → ℝ := fun x => x ⟨3, by omega⟩
private noncomputable def fLb_4 : (Fin 5 → ℝ) → ℝ := fun x => x ⟨4, by omega⟩
private noncomputable def fLb_5 : (Fin 5 → ℝ) → ℝ := fun x => fLb_0 x * fLb_0 x
private noncomputable def fLb_6 : (Fin 5 → ℝ) → ℝ := fun x => fLb_1 x * fLb_1 x
private noncomputable def fLb_7 : (Fin 5 → ℝ) → ℝ := fun x => fLb_2 x * fLb_2 x
private noncomputable def fLb_8 : (Fin 5 → ℝ) → ℝ := fun x => fLb_3 x * fLb_3 x
private noncomputable def fLb_9 : (Fin 5 → ℝ) → ℝ := fun x => fLb_4 x * fLb_4 x
private noncomputable def fLb_10 : (Fin 5 → ℝ) → ℝ := fun _ => (((((⟨(2 : Int), 0⟩ : QR).n : ℚ) / ((((⟨(2 : Int), 0⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def fLb_11 : (Fin 5 → ℝ) → ℝ := fun _ => (((((⟨(4 : Int), 0⟩ : QR).n : ℚ) / ((((⟨(4 : Int), 0⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def fLb_12 : (Fin 5 → ℝ) → ℝ := fun x => fLb_6 x + fLb_7 x
private noncomputable def fLb_13 : (Fin 5 → ℝ) → ℝ := fun x => fLb_8 x + fLb_9 x
private noncomputable def fLb_14 : (Fin 5 → ℝ) → ℝ := fun x => fLb_12 x + fLb_13 x
private noncomputable def fLb_15 : (Fin 5 → ℝ) → ℝ := fun x => fLb_6 x - fLb_9 x
private noncomputable def fLb_16 : (Fin 5 → ℝ) → ℝ := fun x => fLb_8 x - fLb_7 x
private noncomputable def fLb_17 : (Fin 5 → ℝ) → ℝ := fun x => fLb_15 x * fLb_16 x
private noncomputable def fLb_18 : (Fin 5 → ℝ) → ℝ := fun x => fLb_14 x - fLb_5 x
private noncomputable def fLb_19 : (Fin 5 → ℝ) → ℝ := fun x => fLb_18 x - fLb_11 x
private noncomputable def fLb_20 : (Fin 5 → ℝ) → ℝ := fun x => fLb_5 x * fLb_19 x
private noncomputable def fLb_21 : (Fin 5 → ℝ) → ℝ := fun x => fLb_17 x + fLb_20 x
private noncomputable def fLb_22 : (Fin 5 → ℝ) → ℝ := fun x => fLb_6 x - fLb_9 x
private noncomputable def fLb_23 : (Fin 5 → ℝ) → ℝ := fun x => fLb_6 x + fLb_9 x
private noncomputable def fLb_24 : (Fin 5 → ℝ) → ℝ := fun x => fLb_10 x * fLb_23 x
private noncomputable def fLb_25 : (Fin 5 → ℝ) → ℝ := fun x => fLb_24 x - fLb_5 x
private noncomputable def fLb_26 : (Fin 5 → ℝ) → ℝ := fun x => fLb_5 x * fLb_25 x
private noncomputable def fLb_27 : (Fin 5 → ℝ) → ℝ := fun x => fLb_22 x * fLb_22 x
private noncomputable def fLb_28 : (Fin 5 → ℝ) → ℝ := fun x => fLb_26 x - fLb_27 x
private noncomputable def fLb_29 : (Fin 5 → ℝ) → ℝ := fun x => fLb_7 x - fLb_8 x
private noncomputable def fLb_30 : (Fin 5 → ℝ) → ℝ := fun x => fLb_7 x + fLb_8 x
private noncomputable def fLb_31 : (Fin 5 → ℝ) → ℝ := fun x => fLb_10 x * fLb_30 x
private noncomputable def fLb_32 : (Fin 5 → ℝ) → ℝ := fun x => fLb_31 x - fLb_5 x
private noncomputable def fLb_33 : (Fin 5 → ℝ) → ℝ := fun x => fLb_5 x * fLb_32 x
private noncomputable def fLb_34 : (Fin 5 → ℝ) → ℝ := fun x => fLb_29 x * fLb_29 x
private noncomputable def fLb_35 : (Fin 5 → ℝ) → ℝ := fun x => fLb_33 x - fLb_34 x
private noncomputable def fLb_36 : (Fin 5 → ℝ) → ℝ := fun x => fLb_28 x * fLb_35 x
private noncomputable def fLb_37 : (Fin 5 → ℝ) → ℝ := fun _ => (((((⟨(1833 : Int), 999⟩ : QR).n : ℚ) / ((((⟨(1833 : Int), 999⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def fLb_38 : (Fin 5 → ℝ) → ℝ := fun x => fLb_21 x * fLb_21 x
private noncomputable def fLb_39 : (Fin 5 → ℝ) → ℝ := fun x => fLb_37 x * fLb_38 x
private noncomputable def fLb_40 : (Fin 5 → ℝ) → ℝ := fun x => fLb_39 x - fLb_36 x
private theorem fold_nodesX4lb_raw : Fold evalFun829 nodesX4lb [] = some (fLb_40 :: [fLb_39, fLb_38, fLb_37, fLb_36, fLb_35, fLb_34, fLb_33, fLb_32, fLb_31, fLb_30, fLb_29, fLb_28, fLb_27, fLb_26, fLb_25, fLb_24, fLb_23, fLb_22, fLb_21, fLb_20, fLb_19, fLb_18, fLb_17, fLb_16, fLb_15, fLb_14, fLb_13, fLb_12, fLb_11, fLb_10, fLb_9, fLb_8, fLb_7, fLb_6, fLb_5, fLb_4, fLb_3, fLb_2, fLb_1, fLb_0]) := by
  dsimp only [nodesX4lb]
  refine fold_step (f := fLb_0) rfl ?_; refine fold_step (f := fLb_1) rfl ?_; refine fold_step (f := fLb_2) rfl ?_; refine fold_step (f := fLb_3) rfl ?_; refine fold_step (f := fLb_4) rfl ?_
  refine fold_step (f := fLb_5) rfl ?_; refine fold_step (f := fLb_6) rfl ?_; refine fold_step (f := fLb_7) rfl ?_; refine fold_step (f := fLb_8) rfl ?_; refine fold_step (f := fLb_9) rfl ?_
  refine fold_step (f := fLb_10) rfl ?_; refine fold_step (f := fLb_11) rfl ?_; refine fold_step (f := fLb_12) rfl ?_; refine fold_step (f := fLb_13) rfl ?_; refine fold_step (f := fLb_14) rfl ?_
  refine fold_step (f := fLb_15) rfl ?_; refine fold_step (f := fLb_16) rfl ?_; refine fold_step (f := fLb_17) rfl ?_; refine fold_step (f := fLb_18) rfl ?_; refine fold_step (f := fLb_19) rfl ?_
  refine fold_step (f := fLb_20) rfl ?_; refine fold_step (f := fLb_21) rfl ?_; refine fold_step (f := fLb_22) rfl ?_; refine fold_step (f := fLb_23) rfl ?_; refine fold_step (f := fLb_24) rfl ?_
  refine fold_step (f := fLb_25) rfl ?_; refine fold_step (f := fLb_26) rfl ?_; refine fold_step (f := fLb_27) rfl ?_; refine fold_step (f := fLb_28) rfl ?_; refine fold_step (f := fLb_29) rfl ?_
  refine fold_step (f := fLb_30) rfl ?_; refine fold_step (f := fLb_31) rfl ?_; refine fold_step (f := fLb_32) rfl ?_; refine fold_step (f := fLb_33) rfl ?_; refine fold_step (f := fLb_34) rfl ?_
  refine fold_step (f := fLb_35) rfl ?_; refine fold_step (f := fLb_36) rfl ?_; refine fold_step (f := fLb_37) rfl ?_; refine fold_step (f := fLb_38) rfl ?_; refine fold_step (f := fLb_39) rfl ?_
  refine fold_step (f := fLb_40) rfl ?_
  rfl
private theorem fLb_root_eq : fLb_40 = targetX4lb829 := by
  funext x
  simp only [fLb_40, fLb_39, fLb_38, fLb_37, fLb_36, fLb_35, fLb_34, fLb_33, fLb_32, fLb_31, fLb_30, fLb_29, fLb_28, fLb_27, fLb_26, fLb_25, fLb_24, fLb_23, fLb_22, fLb_21, fLb_20, fLb_19, fLb_18, fLb_17, fLb_16, fLb_15, fLb_14, fLb_13, fLb_12, fLb_11, fLb_10, fLb_9, fLb_8, fLb_7, fLb_6, fLb_5, fLb_4, fLb_3, fLb_2, fLb_1, fLb_0, targetX4lb829,
    show (⟨0, by omega⟩ : Fin 5) = 0 from rfl, show (⟨1, by omega⟩ : Fin 5) = 1 from rfl,
    show (⟨2, by omega⟩ : Fin 5) = 2 from rfl, show (⟨3, by omega⟩ : Fin 5) = 3 from rfl,
    show (⟨4, by omega⟩ : Fin 5) = 4 from rfl]
  norm_num
theorem fold_nodesX4lb : ∃ fs, Fold evalFun829 nodesX4lb [] = some (targetX4lb829 :: fs) := by
  rw [← fLb_root_eq]; exact ⟨_, fold_nodesX4lb_raw⟩

theorem leafX4lb (lo hi cq wq : Fin 5 → QR)
    (hok : boxOkBN lo hi cq wq = true)
    (hpack : pCheckFuseSymK2 lit7P829 (wp829 ⟨lo, hi, cq, wq, nodesX4lb⟩) ⟨lo, hi, cq, wq, nodesX4lb⟩ = true) :
    ∀ x, (BoxN.mk lo hi).mem x → 0 < targetX4lb829 x :=
  leaf829_of_packed lo hi cq wq nodesX4lb nodesX4lb_pre829 fold_nodesX4lb hok hpack

/-! ## Prereq `den2` (42 nodes, 5D, 2 sqrt) -/

noncomputable def targetDen2 (x : Fin 5 → ℝ) : ℝ :=
  let y1 := x 0; let y2 := x 1; let y3 := x 2; let y5 := x 3; let y6 := x 4
  let x1 := y1 * y1; let x2 := y2 * y2; let x3 := y3 * y3; let x5 := y5 * y5; let x6 := y6 * y6
  let u126 := x1 * (2 * (x2 + x6) - x1) - (x2 - x6) * (x2 - x6)
  let u135 := x1 * (2 * (x3 + x5) - x1) - (x3 - x5) * (x3 - x5)
  let s126 := Real.sqrt u126
  let s135 := Real.sqrt u135
  let p126 := x1 + x2 - x6
  let p135 := x1 + x3 - x5
  let scp1 := Real.sqrt (1833 / 1000 : ℝ)
  let twoSc := 2 * Real.sqrt (833 / 1000 : ℝ)
  let w := twoSc * (y1 * y2)
  let q := scp1 * (p135 * s126)
  (p126 + 2 * w) * u135 - q * s135

def nodesDen2Pre : List (NNode 5) := [
  ⟨1, 0, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨1, 1, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨1, 2, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨1, 3, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨1, 4, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 0, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 1, 1, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 2, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 3, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 4, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨0, 0, 0, ⟨(2 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 6, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 6, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 10, 12, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 13, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 5, 14, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 11, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 15, 16, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 7, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 7, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 10, 19, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 20, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 5, 21, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 18, 18, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 22, 23, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩
]
def mkSqrtDen21 (s0 s1 s2 s3 : QR) : NNode 5 := ⟨6, 17, 0, s0, s1, s2, s3, 0, 0, dZeroJet 5⟩
def mkSqrtDen22 (s4 s5 s6 s7 : QR) : NNode 5 := ⟨6, 24, 0, s4, s5, s6, s7, 0, 0, dZeroJet 5⟩
def nodesDen2Post : List (NNode 5) := [
  ⟨2, 5, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 27, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 5, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 29, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨7, 0, 0, dZero, dZero, dZero, dZero, 0, 0, litSqrtCp1 5⟩,
  ⟨7, 1, 0, dZero, dZero, dZero, dZero, 0, 0, litTwoSqrtC 5⟩,
  ⟨4, 0, 1, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 32, 33, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 30, 25, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 31, 35, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 10, 34, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 28, 37, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 38, 24, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 36, 26, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 39, 40, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩
]
def nodesDen2 (s0 s1 s2 s3 s4 s5 s6 s7 : QR) : List (NNode 5) :=
  nodesDen2Pre ++ [mkSqrtDen21 s0 s1 s2 s3, mkSqrtDen22 s4 s5 s6 s7] ++ nodesDen2Post
private theorem preDen2_ok : nodesDen2Pre.all pre829 = true := by decide +kernel
private theorem postDen2_ok : nodesDen2Post.all pre829 = true := by decide +kernel
private theorem sqrtDen21_ok (s0 s1 s2 s3 : QR) : pre829 (mkSqrtDen21 s0 s1 s2 s3) = true := rfl
private theorem sqrtDen22_ok (s4 s5 s6 s7 : QR) : pre829 (mkSqrtDen22 s4 s5 s6 s7) = true := rfl
theorem nodesDen2_pre829 (s0 s1 s2 s3 s4 s5 s6 s7 : QR) :
    (nodesDen2 s0 s1 s2 s3 s4 s5 s6 s7).all pre829 = true := by
  simp only [nodesDen2, List.all_append, List.all_cons, List.all_nil,
    preDen2_ok, postDen2_ok, sqrtDen21_ok, sqrtDen22_ok, Bool.and_true]
private noncomputable def fDen2_0 : (Fin 5 → ℝ) → ℝ := fun x => x ⟨0, by omega⟩
private noncomputable def fDen2_1 : (Fin 5 → ℝ) → ℝ := fun x => x ⟨1, by omega⟩
private noncomputable def fDen2_2 : (Fin 5 → ℝ) → ℝ := fun x => x ⟨2, by omega⟩
private noncomputable def fDen2_3 : (Fin 5 → ℝ) → ℝ := fun x => x ⟨3, by omega⟩
private noncomputable def fDen2_4 : (Fin 5 → ℝ) → ℝ := fun x => x ⟨4, by omega⟩
private noncomputable def fDen2_5 : (Fin 5 → ℝ) → ℝ := fun x => fDen2_0 x * fDen2_0 x
private noncomputable def fDen2_6 : (Fin 5 → ℝ) → ℝ := fun x => fDen2_1 x * fDen2_1 x
private noncomputable def fDen2_7 : (Fin 5 → ℝ) → ℝ := fun x => fDen2_2 x * fDen2_2 x
private noncomputable def fDen2_8 : (Fin 5 → ℝ) → ℝ := fun x => fDen2_3 x * fDen2_3 x
private noncomputable def fDen2_9 : (Fin 5 → ℝ) → ℝ := fun x => fDen2_4 x * fDen2_4 x
private noncomputable def fDen2_10 : (Fin 5 → ℝ) → ℝ := fun _ => (((((⟨(2 : Int), 0⟩ : QR).n : ℚ) / ((((⟨(2 : Int), 0⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def fDen2_11 : (Fin 5 → ℝ) → ℝ := fun x => fDen2_6 x - fDen2_9 x
private noncomputable def fDen2_12 : (Fin 5 → ℝ) → ℝ := fun x => fDen2_6 x + fDen2_9 x
private noncomputable def fDen2_13 : (Fin 5 → ℝ) → ℝ := fun x => fDen2_10 x * fDen2_12 x
private noncomputable def fDen2_14 : (Fin 5 → ℝ) → ℝ := fun x => fDen2_13 x - fDen2_5 x
private noncomputable def fDen2_15 : (Fin 5 → ℝ) → ℝ := fun x => fDen2_5 x * fDen2_14 x
private noncomputable def fDen2_16 : (Fin 5 → ℝ) → ℝ := fun x => fDen2_11 x * fDen2_11 x
private noncomputable def fDen2_17 : (Fin 5 → ℝ) → ℝ := fun x => fDen2_15 x - fDen2_16 x
private noncomputable def fDen2_18 : (Fin 5 → ℝ) → ℝ := fun x => fDen2_7 x - fDen2_8 x
private noncomputable def fDen2_19 : (Fin 5 → ℝ) → ℝ := fun x => fDen2_7 x + fDen2_8 x
private noncomputable def fDen2_20 : (Fin 5 → ℝ) → ℝ := fun x => fDen2_10 x * fDen2_19 x
private noncomputable def fDen2_21 : (Fin 5 → ℝ) → ℝ := fun x => fDen2_20 x - fDen2_5 x
private noncomputable def fDen2_22 : (Fin 5 → ℝ) → ℝ := fun x => fDen2_5 x * fDen2_21 x
private noncomputable def fDen2_23 : (Fin 5 → ℝ) → ℝ := fun x => fDen2_18 x * fDen2_18 x
private noncomputable def fDen2_24 : (Fin 5 → ℝ) → ℝ := fun x => fDen2_22 x - fDen2_23 x
private noncomputable def fDen2_25 : (Fin 5 → ℝ) → ℝ := fun x => Real.sqrt (fDen2_17 x)
private noncomputable def fDen2_26 : (Fin 5 → ℝ) → ℝ := fun x => Real.sqrt (fDen2_24 x)
private noncomputable def fDen2_27 : (Fin 5 → ℝ) → ℝ := fun x => fDen2_5 x + fDen2_6 x
private noncomputable def fDen2_28 : (Fin 5 → ℝ) → ℝ := fun x => fDen2_27 x - fDen2_9 x
private noncomputable def fDen2_29 : (Fin 5 → ℝ) → ℝ := fun x => fDen2_5 x + fDen2_7 x
private noncomputable def fDen2_30 : (Fin 5 → ℝ) → ℝ := fun x => fDen2_29 x - fDen2_8 x
private noncomputable def fDen2_31 : (Fin 5 → ℝ) → ℝ := fun _ => val829 0
private noncomputable def fDen2_32 : (Fin 5 → ℝ) → ℝ := fun _ => val829 1
private noncomputable def fDen2_33 : (Fin 5 → ℝ) → ℝ := fun x => fDen2_0 x * fDen2_1 x
private noncomputable def fDen2_34 : (Fin 5 → ℝ) → ℝ := fun x => fDen2_32 x * fDen2_33 x
private noncomputable def fDen2_35 : (Fin 5 → ℝ) → ℝ := fun x => fDen2_30 x * fDen2_25 x
private noncomputable def fDen2_36 : (Fin 5 → ℝ) → ℝ := fun x => fDen2_31 x * fDen2_35 x
private noncomputable def fDen2_37 : (Fin 5 → ℝ) → ℝ := fun x => fDen2_10 x * fDen2_34 x
private noncomputable def fDen2_38 : (Fin 5 → ℝ) → ℝ := fun x => fDen2_28 x + fDen2_37 x
private noncomputable def fDen2_39 : (Fin 5 → ℝ) → ℝ := fun x => fDen2_38 x * fDen2_24 x
private noncomputable def fDen2_40 : (Fin 5 → ℝ) → ℝ := fun x => fDen2_36 x * fDen2_26 x
private noncomputable def fDen2_41 : (Fin 5 → ℝ) → ℝ := fun x => fDen2_39 x - fDen2_40 x
private theorem fold_nodesDen2_raw (s0 s1 s2 s3 s4 s5 s6 s7 : QR) :
    Fold evalFun829 (nodesDen2 s0 s1 s2 s3 s4 s5 s6 s7) [] = some (fDen2_41 :: [fDen2_40, fDen2_39, fDen2_38, fDen2_37, fDen2_36, fDen2_35, fDen2_34, fDen2_33, fDen2_32, fDen2_31, fDen2_30, fDen2_29, fDen2_28, fDen2_27, fDen2_26, fDen2_25, fDen2_24, fDen2_23, fDen2_22, fDen2_21, fDen2_20, fDen2_19, fDen2_18, fDen2_17, fDen2_16, fDen2_15, fDen2_14, fDen2_13, fDen2_12, fDen2_11, fDen2_10, fDen2_9, fDen2_8, fDen2_7, fDen2_6, fDen2_5, fDen2_4, fDen2_3, fDen2_2, fDen2_1, fDen2_0]) := by
  dsimp only [nodesDen2, nodesDen2Pre, nodesDen2Post, mkSqrtDen21, mkSqrtDen22, List.cons_append, List.nil_append]
  refine fold_step (f := fDen2_0) rfl ?_; refine fold_step (f := fDen2_1) rfl ?_; refine fold_step (f := fDen2_2) rfl ?_; refine fold_step (f := fDen2_3) rfl ?_; refine fold_step (f := fDen2_4) rfl ?_
  refine fold_step (f := fDen2_5) rfl ?_; refine fold_step (f := fDen2_6) rfl ?_; refine fold_step (f := fDen2_7) rfl ?_; refine fold_step (f := fDen2_8) rfl ?_; refine fold_step (f := fDen2_9) rfl ?_
  refine fold_step (f := fDen2_10) rfl ?_; refine fold_step (f := fDen2_11) rfl ?_; refine fold_step (f := fDen2_12) rfl ?_; refine fold_step (f := fDen2_13) rfl ?_; refine fold_step (f := fDen2_14) rfl ?_
  refine fold_step (f := fDen2_15) rfl ?_; refine fold_step (f := fDen2_16) rfl ?_; refine fold_step (f := fDen2_17) rfl ?_; refine fold_step (f := fDen2_18) rfl ?_; refine fold_step (f := fDen2_19) rfl ?_
  refine fold_step (f := fDen2_20) rfl ?_; refine fold_step (f := fDen2_21) rfl ?_; refine fold_step (f := fDen2_22) rfl ?_; refine fold_step (f := fDen2_23) rfl ?_; refine fold_step (f := fDen2_24) rfl ?_
  refine fold_step (f := fDen2_25) rfl ?_; refine fold_step (f := fDen2_26) rfl ?_; refine fold_step (f := fDen2_27) rfl ?_; refine fold_step (f := fDen2_28) rfl ?_; refine fold_step (f := fDen2_29) rfl ?_
  refine fold_step (f := fDen2_30) rfl ?_; refine fold_step (f := fDen2_31) rfl ?_; refine fold_step (f := fDen2_32) rfl ?_; refine fold_step (f := fDen2_33) rfl ?_; refine fold_step (f := fDen2_34) rfl ?_
  refine fold_step (f := fDen2_35) rfl ?_; refine fold_step (f := fDen2_36) rfl ?_; refine fold_step (f := fDen2_37) rfl ?_; refine fold_step (f := fDen2_38) rfl ?_; refine fold_step (f := fDen2_39) rfl ?_
  refine fold_step (f := fDen2_40) rfl ?_; refine fold_step (f := fDen2_41) rfl ?_
  rfl
private theorem fDen2_root_eq : fDen2_41 = targetDen2 := by
  funext x
  simp only [fDen2_41, fDen2_40, fDen2_39, fDen2_38, fDen2_37, fDen2_36, fDen2_35, fDen2_34, fDen2_33, fDen2_32, fDen2_31, fDen2_30, fDen2_29, fDen2_28, fDen2_27, fDen2_26, fDen2_25, fDen2_24, fDen2_23, fDen2_22, fDen2_21, fDen2_20, fDen2_19, fDen2_18, fDen2_17, fDen2_16, fDen2_15, fDen2_14, fDen2_13, fDen2_12, fDen2_11, fDen2_10, fDen2_9, fDen2_8, fDen2_7, fDen2_6, fDen2_5, fDen2_4, fDen2_3, fDen2_2, fDen2_1, fDen2_0, targetDen2, val829,
    show (⟨0, by omega⟩ : Fin 5) = 0 from rfl, show (⟨1, by omega⟩ : Fin 5) = 1 from rfl,
    show (⟨2, by omega⟩ : Fin 5) = 2 from rfl, show (⟨3, by omega⟩ : Fin 5) = 3 from rfl,
    show (⟨4, by omega⟩ : Fin 5) = 4 from rfl]
  norm_num
theorem fold_nodesDen2 (s0 s1 s2 s3 s4 s5 s6 s7 : QR) :
    ∃ fs, Fold evalFun829 (nodesDen2 s0 s1 s2 s3 s4 s5 s6 s7) [] = some (targetDen2 :: fs) := by
  rw [← fDen2_root_eq]; exact ⟨_, fold_nodesDen2_raw s0 s1 s2 s3 s4 s5 s6 s7⟩

theorem leafDen2 (lo hi cq wq : Fin 5 → QR) (s0 s1 s2 s3 s4 s5 s6 s7 : QR)
    (hok : boxOkBN lo hi cq wq = true)
    (hpack : pCheckFuseSymK2 lit7P829
      (wp829 ⟨lo, hi, cq, wq, nodesDen2 s0 s1 s2 s3 s4 s5 s6 s7⟩)
      ⟨lo, hi, cq, wq, nodesDen2 s0 s1 s2 s3 s4 s5 s6 s7⟩ = true) :
    ∀ x, (BoxN.mk lo hi).mem x → 0 < targetDen2 x :=
  leaf829_of_packed lo hi cq wq (nodesDen2 s0 s1 s2 s3 s4 s5 s6 s7)
    (nodesDen2_pre829 s0 s1 s2 s3 s4 s5 s6 s7) (fold_nodesDen2 s0 s1 s2 s3 s4 s5 s6 s7) hok hpack

/-! ## Prereq `den3` (42 nodes, 5D, 2 sqrt) -/

noncomputable def targetDen3 (x : Fin 5 → ℝ) : ℝ :=
  let y1 := x 0; let y2 := x 1; let y3 := x 2; let y5 := x 3; let y6 := x 4
  let x1 := y1 * y1; let x2 := y2 * y2; let x3 := y3 * y3; let x5 := y5 * y5; let x6 := y6 * y6
  let u126 := x1 * (2 * (x2 + x6) - x1) - (x2 - x6) * (x2 - x6)
  let u135 := x1 * (2 * (x3 + x5) - x1) - (x3 - x5) * (x3 - x5)
  let s126 := Real.sqrt u126
  let s135 := Real.sqrt u135
  let p126 := x1 + x2 - x6
  let p135 := x1 + x3 - x5
  let scp1 := Real.sqrt (1833 / 1000 : ℝ)
  let twoSc := 2 * Real.sqrt (833 / 1000 : ℝ)
  let w := twoSc * (y1 * y3)
  let q := scp1 * (p126 * s135)
  (2 * w - p135) * u126 + q * s126

def nodesDen3Pre : List (NNode 5) := [
  ⟨1, 0, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨1, 1, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨1, 2, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨1, 3, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨1, 4, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 0, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 1, 1, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 2, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 3, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 4, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨0, 0, 0, ⟨(2 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 6, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 6, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 10, 12, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 13, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 5, 14, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 11, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 15, 16, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 7, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 7, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 10, 19, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 20, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 5, 21, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 18, 18, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 22, 23, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩
]
def mkSqrtDen31 (s0 s1 s2 s3 : QR) : NNode 5 := ⟨6, 17, 0, s0, s1, s2, s3, 0, 0, dZeroJet 5⟩
def mkSqrtDen32 (s4 s5 s6 s7 : QR) : NNode 5 := ⟨6, 24, 0, s4, s5, s6, s7, 0, 0, dZeroJet 5⟩
def nodesDen3Post : List (NNode 5) := [
  ⟨2, 5, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 27, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 5, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 29, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨7, 0, 0, dZero, dZero, dZero, dZero, 0, 0, litSqrtCp1 5⟩,
  ⟨7, 1, 0, dZero, dZero, dZero, dZero, 0, 0, litTwoSqrtC 5⟩,
  ⟨4, 0, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 32, 33, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 28, 26, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 31, 35, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 10, 34, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 37, 30, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 38, 17, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 36, 25, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 39, 40, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩
]
def nodesDen3 (s0 s1 s2 s3 s4 s5 s6 s7 : QR) : List (NNode 5) :=
  nodesDen3Pre ++ [mkSqrtDen31 s0 s1 s2 s3, mkSqrtDen32 s4 s5 s6 s7] ++ nodesDen3Post
private theorem preDen3_ok : nodesDen3Pre.all pre829 = true := by decide +kernel
private theorem postDen3_ok : nodesDen3Post.all pre829 = true := by decide +kernel
private theorem sqrtDen31_ok (s0 s1 s2 s3 : QR) : pre829 (mkSqrtDen31 s0 s1 s2 s3) = true := rfl
private theorem sqrtDen32_ok (s4 s5 s6 s7 : QR) : pre829 (mkSqrtDen32 s4 s5 s6 s7) = true := rfl
theorem nodesDen3_pre829 (s0 s1 s2 s3 s4 s5 s6 s7 : QR) :
    (nodesDen3 s0 s1 s2 s3 s4 s5 s6 s7).all pre829 = true := by
  simp only [nodesDen3, List.all_append, List.all_cons, List.all_nil,
    preDen3_ok, postDen3_ok, sqrtDen31_ok, sqrtDen32_ok, Bool.and_true]
private noncomputable def fDen3_0 : (Fin 5 → ℝ) → ℝ := fun x => x ⟨0, by omega⟩
private noncomputable def fDen3_1 : (Fin 5 → ℝ) → ℝ := fun x => x ⟨1, by omega⟩
private noncomputable def fDen3_2 : (Fin 5 → ℝ) → ℝ := fun x => x ⟨2, by omega⟩
private noncomputable def fDen3_3 : (Fin 5 → ℝ) → ℝ := fun x => x ⟨3, by omega⟩
private noncomputable def fDen3_4 : (Fin 5 → ℝ) → ℝ := fun x => x ⟨4, by omega⟩
private noncomputable def fDen3_5 : (Fin 5 → ℝ) → ℝ := fun x => fDen3_0 x * fDen3_0 x
private noncomputable def fDen3_6 : (Fin 5 → ℝ) → ℝ := fun x => fDen3_1 x * fDen3_1 x
private noncomputable def fDen3_7 : (Fin 5 → ℝ) → ℝ := fun x => fDen3_2 x * fDen3_2 x
private noncomputable def fDen3_8 : (Fin 5 → ℝ) → ℝ := fun x => fDen3_3 x * fDen3_3 x
private noncomputable def fDen3_9 : (Fin 5 → ℝ) → ℝ := fun x => fDen3_4 x * fDen3_4 x
private noncomputable def fDen3_10 : (Fin 5 → ℝ) → ℝ := fun _ => (((((⟨(2 : Int), 0⟩ : QR).n : ℚ) / ((((⟨(2 : Int), 0⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def fDen3_11 : (Fin 5 → ℝ) → ℝ := fun x => fDen3_6 x - fDen3_9 x
private noncomputable def fDen3_12 : (Fin 5 → ℝ) → ℝ := fun x => fDen3_6 x + fDen3_9 x
private noncomputable def fDen3_13 : (Fin 5 → ℝ) → ℝ := fun x => fDen3_10 x * fDen3_12 x
private noncomputable def fDen3_14 : (Fin 5 → ℝ) → ℝ := fun x => fDen3_13 x - fDen3_5 x
private noncomputable def fDen3_15 : (Fin 5 → ℝ) → ℝ := fun x => fDen3_5 x * fDen3_14 x
private noncomputable def fDen3_16 : (Fin 5 → ℝ) → ℝ := fun x => fDen3_11 x * fDen3_11 x
private noncomputable def fDen3_17 : (Fin 5 → ℝ) → ℝ := fun x => fDen3_15 x - fDen3_16 x
private noncomputable def fDen3_18 : (Fin 5 → ℝ) → ℝ := fun x => fDen3_7 x - fDen3_8 x
private noncomputable def fDen3_19 : (Fin 5 → ℝ) → ℝ := fun x => fDen3_7 x + fDen3_8 x
private noncomputable def fDen3_20 : (Fin 5 → ℝ) → ℝ := fun x => fDen3_10 x * fDen3_19 x
private noncomputable def fDen3_21 : (Fin 5 → ℝ) → ℝ := fun x => fDen3_20 x - fDen3_5 x
private noncomputable def fDen3_22 : (Fin 5 → ℝ) → ℝ := fun x => fDen3_5 x * fDen3_21 x
private noncomputable def fDen3_23 : (Fin 5 → ℝ) → ℝ := fun x => fDen3_18 x * fDen3_18 x
private noncomputable def fDen3_24 : (Fin 5 → ℝ) → ℝ := fun x => fDen3_22 x - fDen3_23 x
private noncomputable def fDen3_25 : (Fin 5 → ℝ) → ℝ := fun x => Real.sqrt (fDen3_17 x)
private noncomputable def fDen3_26 : (Fin 5 → ℝ) → ℝ := fun x => Real.sqrt (fDen3_24 x)
private noncomputable def fDen3_27 : (Fin 5 → ℝ) → ℝ := fun x => fDen3_5 x + fDen3_6 x
private noncomputable def fDen3_28 : (Fin 5 → ℝ) → ℝ := fun x => fDen3_27 x - fDen3_9 x
private noncomputable def fDen3_29 : (Fin 5 → ℝ) → ℝ := fun x => fDen3_5 x + fDen3_7 x
private noncomputable def fDen3_30 : (Fin 5 → ℝ) → ℝ := fun x => fDen3_29 x - fDen3_8 x
private noncomputable def fDen3_31 : (Fin 5 → ℝ) → ℝ := fun _ => val829 0
private noncomputable def fDen3_32 : (Fin 5 → ℝ) → ℝ := fun _ => val829 1
private noncomputable def fDen3_33 : (Fin 5 → ℝ) → ℝ := fun x => fDen3_0 x * fDen3_2 x
private noncomputable def fDen3_34 : (Fin 5 → ℝ) → ℝ := fun x => fDen3_32 x * fDen3_33 x
private noncomputable def fDen3_35 : (Fin 5 → ℝ) → ℝ := fun x => fDen3_28 x * fDen3_26 x
private noncomputable def fDen3_36 : (Fin 5 → ℝ) → ℝ := fun x => fDen3_31 x * fDen3_35 x
private noncomputable def fDen3_37 : (Fin 5 → ℝ) → ℝ := fun x => fDen3_10 x * fDen3_34 x
private noncomputable def fDen3_38 : (Fin 5 → ℝ) → ℝ := fun x => fDen3_37 x - fDen3_30 x
private noncomputable def fDen3_39 : (Fin 5 → ℝ) → ℝ := fun x => fDen3_38 x * fDen3_17 x
private noncomputable def fDen3_40 : (Fin 5 → ℝ) → ℝ := fun x => fDen3_36 x * fDen3_25 x
private noncomputable def fDen3_41 : (Fin 5 → ℝ) → ℝ := fun x => fDen3_39 x + fDen3_40 x
private theorem fold_nodesDen3_raw (s0 s1 s2 s3 s4 s5 s6 s7 : QR) :
    Fold evalFun829 (nodesDen3 s0 s1 s2 s3 s4 s5 s6 s7) [] = some (fDen3_41 :: [fDen3_40, fDen3_39, fDen3_38, fDen3_37, fDen3_36, fDen3_35, fDen3_34, fDen3_33, fDen3_32, fDen3_31, fDen3_30, fDen3_29, fDen3_28, fDen3_27, fDen3_26, fDen3_25, fDen3_24, fDen3_23, fDen3_22, fDen3_21, fDen3_20, fDen3_19, fDen3_18, fDen3_17, fDen3_16, fDen3_15, fDen3_14, fDen3_13, fDen3_12, fDen3_11, fDen3_10, fDen3_9, fDen3_8, fDen3_7, fDen3_6, fDen3_5, fDen3_4, fDen3_3, fDen3_2, fDen3_1, fDen3_0]) := by
  dsimp only [nodesDen3, nodesDen3Pre, nodesDen3Post, mkSqrtDen31, mkSqrtDen32, List.cons_append, List.nil_append]
  refine fold_step (f := fDen3_0) rfl ?_; refine fold_step (f := fDen3_1) rfl ?_; refine fold_step (f := fDen3_2) rfl ?_; refine fold_step (f := fDen3_3) rfl ?_; refine fold_step (f := fDen3_4) rfl ?_
  refine fold_step (f := fDen3_5) rfl ?_; refine fold_step (f := fDen3_6) rfl ?_; refine fold_step (f := fDen3_7) rfl ?_; refine fold_step (f := fDen3_8) rfl ?_; refine fold_step (f := fDen3_9) rfl ?_
  refine fold_step (f := fDen3_10) rfl ?_; refine fold_step (f := fDen3_11) rfl ?_; refine fold_step (f := fDen3_12) rfl ?_; refine fold_step (f := fDen3_13) rfl ?_; refine fold_step (f := fDen3_14) rfl ?_
  refine fold_step (f := fDen3_15) rfl ?_; refine fold_step (f := fDen3_16) rfl ?_; refine fold_step (f := fDen3_17) rfl ?_; refine fold_step (f := fDen3_18) rfl ?_; refine fold_step (f := fDen3_19) rfl ?_
  refine fold_step (f := fDen3_20) rfl ?_; refine fold_step (f := fDen3_21) rfl ?_; refine fold_step (f := fDen3_22) rfl ?_; refine fold_step (f := fDen3_23) rfl ?_; refine fold_step (f := fDen3_24) rfl ?_
  refine fold_step (f := fDen3_25) rfl ?_; refine fold_step (f := fDen3_26) rfl ?_; refine fold_step (f := fDen3_27) rfl ?_; refine fold_step (f := fDen3_28) rfl ?_; refine fold_step (f := fDen3_29) rfl ?_
  refine fold_step (f := fDen3_30) rfl ?_; refine fold_step (f := fDen3_31) rfl ?_; refine fold_step (f := fDen3_32) rfl ?_; refine fold_step (f := fDen3_33) rfl ?_; refine fold_step (f := fDen3_34) rfl ?_
  refine fold_step (f := fDen3_35) rfl ?_; refine fold_step (f := fDen3_36) rfl ?_; refine fold_step (f := fDen3_37) rfl ?_; refine fold_step (f := fDen3_38) rfl ?_; refine fold_step (f := fDen3_39) rfl ?_
  refine fold_step (f := fDen3_40) rfl ?_; refine fold_step (f := fDen3_41) rfl ?_
  rfl
private theorem fDen3_root_eq : fDen3_41 = targetDen3 := by
  funext x
  simp only [fDen3_41, fDen3_40, fDen3_39, fDen3_38, fDen3_37, fDen3_36, fDen3_35, fDen3_34, fDen3_33, fDen3_32, fDen3_31, fDen3_30, fDen3_29, fDen3_28, fDen3_27, fDen3_26, fDen3_25, fDen3_24, fDen3_23, fDen3_22, fDen3_21, fDen3_20, fDen3_19, fDen3_18, fDen3_17, fDen3_16, fDen3_15, fDen3_14, fDen3_13, fDen3_12, fDen3_11, fDen3_10, fDen3_9, fDen3_8, fDen3_7, fDen3_6, fDen3_5, fDen3_4, fDen3_3, fDen3_2, fDen3_1, fDen3_0, targetDen3, val829,
    show (⟨0, by omega⟩ : Fin 5) = 0 from rfl, show (⟨1, by omega⟩ : Fin 5) = 1 from rfl,
    show (⟨2, by omega⟩ : Fin 5) = 2 from rfl, show (⟨3, by omega⟩ : Fin 5) = 3 from rfl,
    show (⟨4, by omega⟩ : Fin 5) = 4 from rfl]
  norm_num
theorem fold_nodesDen3 (s0 s1 s2 s3 s4 s5 s6 s7 : QR) :
    ∃ fs, Fold evalFun829 (nodesDen3 s0 s1 s2 s3 s4 s5 s6 s7) [] = some (targetDen3 :: fs) := by
  rw [← fDen3_root_eq]; exact ⟨_, fold_nodesDen3_raw s0 s1 s2 s3 s4 s5 s6 s7⟩

theorem leafDen3 (lo hi cq wq : Fin 5 → QR) (s0 s1 s2 s3 s4 s5 s6 s7 : QR)
    (hok : boxOkBN lo hi cq wq = true)
    (hpack : pCheckFuseSymK2 lit7P829
      (wp829 ⟨lo, hi, cq, wq, nodesDen3 s0 s1 s2 s3 s4 s5 s6 s7⟩)
      ⟨lo, hi, cq, wq, nodesDen3 s0 s1 s2 s3 s4 s5 s6 s7⟩ = true) :
    ∀ x, (BoxN.mk lo hi).mem x → 0 < targetDen3 x :=
  leaf829_of_packed lo hi cq wq (nodesDen3 s0 s1 s2 s3 s4 s5 s6 s7)
    (nodesDen3_pre829 s0 s1 s2 s3 s4 s5 s6 s7) (fold_nodesDen3 s0 s1 s2 s3 s4 s5 s6 s7) hok hpack

/-! ## 4. Prereq `P3d` (58 nodes, 3D pure poly + C_LY, parameterized by `x4q x5q x6q : QR`) -/

noncomputable def targetP3d (x4 x5 x6 : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  let y1 := x 0; let y2 := x 1; let y3 := x 2
  let x1 := y1 * y1; let x2 := y2 * y2; let x3 := y3 * y3
  let cLy := const1 * (25 / 13 : ℝ)
  let rho1 := 1 + cLy * (y1 - 2)
  let rho2 := 1 + cLy * (y2 - 2)
  let rho3 := 1 + cLy * (y3 - 2)
  let u234 := x2 * (2 * (x3 + x4) - x2) - (x3 - x4) * (x3 - x4)
  let d5 := (x1 - x6) * (x4 - x3) + x2 * (((x1 + x3) + (x4 + x6)) - (x2 + 2 * x5))
  let d6 := (x1 - x5) * (x4 - x2) + x3 * (((x1 + x2) + (x4 + x5)) - (x3 + 2 * x6))
  ((rho1 * y1) * u234 - (rho2 * y2) * d6) - (rho3 * y3) * d5

def nodesPPre : List (NNode 3) := [
  ⟨1, 0, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨1, 1, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨1, 2, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 0, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 1, 1, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 2, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩
]
def mkPConst (q : QR) : NNode 3 := ⟨0, 0, 0, q, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩
def nodesPPost : List (NNode 3) := [
  ⟨0, 0, 0, ⟨(1 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨0, 0, 0, ⟨(2 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨7, 5, 0, dZero, dZero, dZero, dZero, 0, 0, litCLy 3⟩,
  ⟨3, 0, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 11, 12, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨2, 9, 13, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨3, 1, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 11, 15, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨2, 9, 16, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨3, 2, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 11, 18, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨2, 9, 19, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨3, 5, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨2, 5, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 10, 22, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨3, 23, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 4, 24, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 21, 21, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨3, 25, 26, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨3, 3, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨3, 6, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 28, 29, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨2, 3, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨2, 6, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨2, 31, 32, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 10, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨2, 4, 34, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨3, 33, 35, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 4, 36, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨2, 30, 37, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨3, 3, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨3, 6, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 39, 40, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨2, 3, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨2, 6, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨2, 42, 43, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 10, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨2, 5, 45, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨3, 44, 46, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 5, 47, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨2, 41, 48, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 14, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 50, 27, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 17, 1, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 52, 49, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨3, 51, 53, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 20, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 55, 38, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨3, 54, 56, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩
]
def nodesP3d (x4q x5q x6q : QR) : List (NNode 3) :=
  nodesPPre ++ [mkPConst x4q, mkPConst x5q, mkPConst x6q] ++ nodesPPost
private theorem preP_ok : nodesPPre.all pre829 = true := by decide +kernel
private theorem postP_ok : nodesPPost.all pre829 = true := by decide +kernel
private theorem mkPConst_ok (q : QR) : pre829 (mkPConst q) = true := rfl
theorem nodesP3d_pre829 (x4q x5q x6q : QR) : (nodesP3d x4q x5q x6q).all pre829 = true := by
  simp only [nodesP3d, List.all_append, List.all_cons, List.all_nil,
    preP_ok, postP_ok, mkPConst_ok, Bool.and_true]
private noncomputable def fP_0 (x4q x5q x6q : QR) : (Fin 3 → ℝ) → ℝ := fun x => x ⟨0, by omega⟩
private noncomputable def fP_1 (x4q x5q x6q : QR) : (Fin 3 → ℝ) → ℝ := fun x => x ⟨1, by omega⟩
private noncomputable def fP_2 (x4q x5q x6q : QR) : (Fin 3 → ℝ) → ℝ := fun x => x ⟨2, by omega⟩
private noncomputable def fP_3 (x4q x5q x6q : QR) : (Fin 3 → ℝ) → ℝ := fun x => fP_0 x4q x5q x6q x * fP_0 x4q x5q x6q x
private noncomputable def fP_4 (x4q x5q x6q : QR) : (Fin 3 → ℝ) → ℝ := fun x => fP_1 x4q x5q x6q x * fP_1 x4q x5q x6q x
private noncomputable def fP_5 (x4q x5q x6q : QR) : (Fin 3 → ℝ) → ℝ := fun x => fP_2 x4q x5q x6q x * fP_2 x4q x5q x6q x
private noncomputable def fP_6 (x4q x5q x6q : QR) : (Fin 3 → ℝ) → ℝ := fun _ => (((((x4q : QR).n : ℚ) / ((((x4q : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def fP_7 (x4q x5q x6q : QR) : (Fin 3 → ℝ) → ℝ := fun _ => (((((x5q : QR).n : ℚ) / ((((x5q : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def fP_8 (x4q x5q x6q : QR) : (Fin 3 → ℝ) → ℝ := fun _ => (((((x6q : QR).n : ℚ) / ((((x6q : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def fP_9 (x4q x5q x6q : QR) : (Fin 3 → ℝ) → ℝ := fun _ => (((((⟨(1 : Int), 0⟩ : QR).n : ℚ) / ((((⟨(1 : Int), 0⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def fP_10 (x4q x5q x6q : QR) : (Fin 3 → ℝ) → ℝ := fun _ => (((((⟨(2 : Int), 0⟩ : QR).n : ℚ) / ((((⟨(2 : Int), 0⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def fP_11 (x4q x5q x6q : QR) : (Fin 3 → ℝ) → ℝ := fun _ => val829 5
private noncomputable def fP_12 (x4q x5q x6q : QR) : (Fin 3 → ℝ) → ℝ := fun x => fP_0 x4q x5q x6q x - fP_10 x4q x5q x6q x
private noncomputable def fP_13 (x4q x5q x6q : QR) : (Fin 3 → ℝ) → ℝ := fun x => fP_11 x4q x5q x6q x * fP_12 x4q x5q x6q x
private noncomputable def fP_14 (x4q x5q x6q : QR) : (Fin 3 → ℝ) → ℝ := fun x => fP_9 x4q x5q x6q x + fP_13 x4q x5q x6q x
private noncomputable def fP_15 (x4q x5q x6q : QR) : (Fin 3 → ℝ) → ℝ := fun x => fP_1 x4q x5q x6q x - fP_10 x4q x5q x6q x
private noncomputable def fP_16 (x4q x5q x6q : QR) : (Fin 3 → ℝ) → ℝ := fun x => fP_11 x4q x5q x6q x * fP_15 x4q x5q x6q x
private noncomputable def fP_17 (x4q x5q x6q : QR) : (Fin 3 → ℝ) → ℝ := fun x => fP_9 x4q x5q x6q x + fP_16 x4q x5q x6q x
private noncomputable def fP_18 (x4q x5q x6q : QR) : (Fin 3 → ℝ) → ℝ := fun x => fP_2 x4q x5q x6q x - fP_10 x4q x5q x6q x
private noncomputable def fP_19 (x4q x5q x6q : QR) : (Fin 3 → ℝ) → ℝ := fun x => fP_11 x4q x5q x6q x * fP_18 x4q x5q x6q x
private noncomputable def fP_20 (x4q x5q x6q : QR) : (Fin 3 → ℝ) → ℝ := fun x => fP_9 x4q x5q x6q x + fP_19 x4q x5q x6q x
private noncomputable def fP_21 (x4q x5q x6q : QR) : (Fin 3 → ℝ) → ℝ := fun x => fP_5 x4q x5q x6q x - fP_6 x4q x5q x6q x
private noncomputable def fP_22 (x4q x5q x6q : QR) : (Fin 3 → ℝ) → ℝ := fun x => fP_5 x4q x5q x6q x + fP_6 x4q x5q x6q x
private noncomputable def fP_23 (x4q x5q x6q : QR) : (Fin 3 → ℝ) → ℝ := fun x => fP_10 x4q x5q x6q x * fP_22 x4q x5q x6q x
private noncomputable def fP_24 (x4q x5q x6q : QR) : (Fin 3 → ℝ) → ℝ := fun x => fP_23 x4q x5q x6q x - fP_4 x4q x5q x6q x
private noncomputable def fP_25 (x4q x5q x6q : QR) : (Fin 3 → ℝ) → ℝ := fun x => fP_4 x4q x5q x6q x * fP_24 x4q x5q x6q x
private noncomputable def fP_26 (x4q x5q x6q : QR) : (Fin 3 → ℝ) → ℝ := fun x => fP_21 x4q x5q x6q x * fP_21 x4q x5q x6q x
private noncomputable def fP_27 (x4q x5q x6q : QR) : (Fin 3 → ℝ) → ℝ := fun x => fP_25 x4q x5q x6q x - fP_26 x4q x5q x6q x
private noncomputable def fP_28 (x4q x5q x6q : QR) : (Fin 3 → ℝ) → ℝ := fun x => fP_3 x4q x5q x6q x - fP_8 x4q x5q x6q x
private noncomputable def fP_29 (x4q x5q x6q : QR) : (Fin 3 → ℝ) → ℝ := fun x => fP_6 x4q x5q x6q x - fP_5 x4q x5q x6q x
private noncomputable def fP_30 (x4q x5q x6q : QR) : (Fin 3 → ℝ) → ℝ := fun x => fP_28 x4q x5q x6q x * fP_29 x4q x5q x6q x
private noncomputable def fP_31 (x4q x5q x6q : QR) : (Fin 3 → ℝ) → ℝ := fun x => fP_3 x4q x5q x6q x + fP_5 x4q x5q x6q x
private noncomputable def fP_32 (x4q x5q x6q : QR) : (Fin 3 → ℝ) → ℝ := fun x => fP_6 x4q x5q x6q x + fP_8 x4q x5q x6q x
private noncomputable def fP_33 (x4q x5q x6q : QR) : (Fin 3 → ℝ) → ℝ := fun x => fP_31 x4q x5q x6q x + fP_32 x4q x5q x6q x
private noncomputable def fP_34 (x4q x5q x6q : QR) : (Fin 3 → ℝ) → ℝ := fun x => fP_10 x4q x5q x6q x * fP_7 x4q x5q x6q x
private noncomputable def fP_35 (x4q x5q x6q : QR) : (Fin 3 → ℝ) → ℝ := fun x => fP_4 x4q x5q x6q x + fP_34 x4q x5q x6q x
private noncomputable def fP_36 (x4q x5q x6q : QR) : (Fin 3 → ℝ) → ℝ := fun x => fP_33 x4q x5q x6q x - fP_35 x4q x5q x6q x
private noncomputable def fP_37 (x4q x5q x6q : QR) : (Fin 3 → ℝ) → ℝ := fun x => fP_4 x4q x5q x6q x * fP_36 x4q x5q x6q x
private noncomputable def fP_38 (x4q x5q x6q : QR) : (Fin 3 → ℝ) → ℝ := fun x => fP_30 x4q x5q x6q x + fP_37 x4q x5q x6q x
private noncomputable def fP_39 (x4q x5q x6q : QR) : (Fin 3 → ℝ) → ℝ := fun x => fP_3 x4q x5q x6q x - fP_7 x4q x5q x6q x
private noncomputable def fP_40 (x4q x5q x6q : QR) : (Fin 3 → ℝ) → ℝ := fun x => fP_6 x4q x5q x6q x - fP_4 x4q x5q x6q x
private noncomputable def fP_41 (x4q x5q x6q : QR) : (Fin 3 → ℝ) → ℝ := fun x => fP_39 x4q x5q x6q x * fP_40 x4q x5q x6q x
private noncomputable def fP_42 (x4q x5q x6q : QR) : (Fin 3 → ℝ) → ℝ := fun x => fP_3 x4q x5q x6q x + fP_4 x4q x5q x6q x
private noncomputable def fP_43 (x4q x5q x6q : QR) : (Fin 3 → ℝ) → ℝ := fun x => fP_6 x4q x5q x6q x + fP_7 x4q x5q x6q x
private noncomputable def fP_44 (x4q x5q x6q : QR) : (Fin 3 → ℝ) → ℝ := fun x => fP_42 x4q x5q x6q x + fP_43 x4q x5q x6q x
private noncomputable def fP_45 (x4q x5q x6q : QR) : (Fin 3 → ℝ) → ℝ := fun x => fP_10 x4q x5q x6q x * fP_8 x4q x5q x6q x
private noncomputable def fP_46 (x4q x5q x6q : QR) : (Fin 3 → ℝ) → ℝ := fun x => fP_5 x4q x5q x6q x + fP_45 x4q x5q x6q x
private noncomputable def fP_47 (x4q x5q x6q : QR) : (Fin 3 → ℝ) → ℝ := fun x => fP_44 x4q x5q x6q x - fP_46 x4q x5q x6q x
private noncomputable def fP_48 (x4q x5q x6q : QR) : (Fin 3 → ℝ) → ℝ := fun x => fP_5 x4q x5q x6q x * fP_47 x4q x5q x6q x
private noncomputable def fP_49 (x4q x5q x6q : QR) : (Fin 3 → ℝ) → ℝ := fun x => fP_41 x4q x5q x6q x + fP_48 x4q x5q x6q x
private noncomputable def fP_50 (x4q x5q x6q : QR) : (Fin 3 → ℝ) → ℝ := fun x => fP_14 x4q x5q x6q x * fP_0 x4q x5q x6q x
private noncomputable def fP_51 (x4q x5q x6q : QR) : (Fin 3 → ℝ) → ℝ := fun x => fP_50 x4q x5q x6q x * fP_27 x4q x5q x6q x
private noncomputable def fP_52 (x4q x5q x6q : QR) : (Fin 3 → ℝ) → ℝ := fun x => fP_17 x4q x5q x6q x * fP_1 x4q x5q x6q x
private noncomputable def fP_53 (x4q x5q x6q : QR) : (Fin 3 → ℝ) → ℝ := fun x => fP_52 x4q x5q x6q x * fP_49 x4q x5q x6q x
private noncomputable def fP_54 (x4q x5q x6q : QR) : (Fin 3 → ℝ) → ℝ := fun x => fP_51 x4q x5q x6q x - fP_53 x4q x5q x6q x
private noncomputable def fP_55 (x4q x5q x6q : QR) : (Fin 3 → ℝ) → ℝ := fun x => fP_20 x4q x5q x6q x * fP_2 x4q x5q x6q x
private noncomputable def fP_56 (x4q x5q x6q : QR) : (Fin 3 → ℝ) → ℝ := fun x => fP_55 x4q x5q x6q x * fP_38 x4q x5q x6q x
private noncomputable def fP_57 (x4q x5q x6q : QR) : (Fin 3 → ℝ) → ℝ := fun x => fP_54 x4q x5q x6q x - fP_56 x4q x5q x6q x
private theorem fold_nodesP3d_raw (x4q x5q x6q : QR) :
    Fold evalFun829 (nodesP3d x4q x5q x6q) [] = some (fP_57 x4q x5q x6q :: [fP_56 x4q x5q x6q, fP_55 x4q x5q x6q, fP_54 x4q x5q x6q, fP_53 x4q x5q x6q, fP_52 x4q x5q x6q, fP_51 x4q x5q x6q, fP_50 x4q x5q x6q, fP_49 x4q x5q x6q, fP_48 x4q x5q x6q, fP_47 x4q x5q x6q, fP_46 x4q x5q x6q, fP_45 x4q x5q x6q, fP_44 x4q x5q x6q, fP_43 x4q x5q x6q, fP_42 x4q x5q x6q, fP_41 x4q x5q x6q, fP_40 x4q x5q x6q, fP_39 x4q x5q x6q, fP_38 x4q x5q x6q, fP_37 x4q x5q x6q, fP_36 x4q x5q x6q, fP_35 x4q x5q x6q, fP_34 x4q x5q x6q, fP_33 x4q x5q x6q, fP_32 x4q x5q x6q, fP_31 x4q x5q x6q, fP_30 x4q x5q x6q, fP_29 x4q x5q x6q, fP_28 x4q x5q x6q, fP_27 x4q x5q x6q, fP_26 x4q x5q x6q, fP_25 x4q x5q x6q, fP_24 x4q x5q x6q, fP_23 x4q x5q x6q, fP_22 x4q x5q x6q, fP_21 x4q x5q x6q, fP_20 x4q x5q x6q, fP_19 x4q x5q x6q, fP_18 x4q x5q x6q, fP_17 x4q x5q x6q, fP_16 x4q x5q x6q, fP_15 x4q x5q x6q, fP_14 x4q x5q x6q, fP_13 x4q x5q x6q, fP_12 x4q x5q x6q, fP_11 x4q x5q x6q, fP_10 x4q x5q x6q, fP_9 x4q x5q x6q, fP_8 x4q x5q x6q, fP_7 x4q x5q x6q, fP_6 x4q x5q x6q, fP_5 x4q x5q x6q, fP_4 x4q x5q x6q, fP_3 x4q x5q x6q, fP_2 x4q x5q x6q, fP_1 x4q x5q x6q, fP_0 x4q x5q x6q]) := by
  dsimp only [nodesP3d, nodesPPre, nodesPPost, mkPConst, List.cons_append, List.nil_append]
  refine fold_step (f := fP_0 x4q x5q x6q) rfl ?_; refine fold_step (f := fP_1 x4q x5q x6q) rfl ?_; refine fold_step (f := fP_2 x4q x5q x6q) rfl ?_; refine fold_step (f := fP_3 x4q x5q x6q) rfl ?_; refine fold_step (f := fP_4 x4q x5q x6q) rfl ?_
  refine fold_step (f := fP_5 x4q x5q x6q) rfl ?_; refine fold_step (f := fP_6 x4q x5q x6q) rfl ?_; refine fold_step (f := fP_7 x4q x5q x6q) rfl ?_; refine fold_step (f := fP_8 x4q x5q x6q) rfl ?_; refine fold_step (f := fP_9 x4q x5q x6q) rfl ?_
  refine fold_step (f := fP_10 x4q x5q x6q) rfl ?_; refine fold_step (f := fP_11 x4q x5q x6q) rfl ?_; refine fold_step (f := fP_12 x4q x5q x6q) rfl ?_; refine fold_step (f := fP_13 x4q x5q x6q) rfl ?_; refine fold_step (f := fP_14 x4q x5q x6q) rfl ?_
  refine fold_step (f := fP_15 x4q x5q x6q) rfl ?_; refine fold_step (f := fP_16 x4q x5q x6q) rfl ?_; refine fold_step (f := fP_17 x4q x5q x6q) rfl ?_; refine fold_step (f := fP_18 x4q x5q x6q) rfl ?_; refine fold_step (f := fP_19 x4q x5q x6q) rfl ?_
  refine fold_step (f := fP_20 x4q x5q x6q) rfl ?_; refine fold_step (f := fP_21 x4q x5q x6q) rfl ?_; refine fold_step (f := fP_22 x4q x5q x6q) rfl ?_; refine fold_step (f := fP_23 x4q x5q x6q) rfl ?_; refine fold_step (f := fP_24 x4q x5q x6q) rfl ?_
  refine fold_step (f := fP_25 x4q x5q x6q) rfl ?_; refine fold_step (f := fP_26 x4q x5q x6q) rfl ?_; refine fold_step (f := fP_27 x4q x5q x6q) rfl ?_; refine fold_step (f := fP_28 x4q x5q x6q) rfl ?_; refine fold_step (f := fP_29 x4q x5q x6q) rfl ?_
  refine fold_step (f := fP_30 x4q x5q x6q) rfl ?_; refine fold_step (f := fP_31 x4q x5q x6q) rfl ?_; refine fold_step (f := fP_32 x4q x5q x6q) rfl ?_; refine fold_step (f := fP_33 x4q x5q x6q) rfl ?_; refine fold_step (f := fP_34 x4q x5q x6q) rfl ?_
  refine fold_step (f := fP_35 x4q x5q x6q) rfl ?_; refine fold_step (f := fP_36 x4q x5q x6q) rfl ?_; refine fold_step (f := fP_37 x4q x5q x6q) rfl ?_; refine fold_step (f := fP_38 x4q x5q x6q) rfl ?_; refine fold_step (f := fP_39 x4q x5q x6q) rfl ?_
  refine fold_step (f := fP_40 x4q x5q x6q) rfl ?_; refine fold_step (f := fP_41 x4q x5q x6q) rfl ?_; refine fold_step (f := fP_42 x4q x5q x6q) rfl ?_; refine fold_step (f := fP_43 x4q x5q x6q) rfl ?_; refine fold_step (f := fP_44 x4q x5q x6q) rfl ?_
  refine fold_step (f := fP_45 x4q x5q x6q) rfl ?_; refine fold_step (f := fP_46 x4q x5q x6q) rfl ?_; refine fold_step (f := fP_47 x4q x5q x6q) rfl ?_; refine fold_step (f := fP_48 x4q x5q x6q) rfl ?_; refine fold_step (f := fP_49 x4q x5q x6q) rfl ?_
  refine fold_step (f := fP_50 x4q x5q x6q) rfl ?_; refine fold_step (f := fP_51 x4q x5q x6q) rfl ?_; refine fold_step (f := fP_52 x4q x5q x6q) rfl ?_; refine fold_step (f := fP_53 x4q x5q x6q) rfl ?_; refine fold_step (f := fP_54 x4q x5q x6q) rfl ?_
  refine fold_step (f := fP_55 x4q x5q x6q) rfl ?_; refine fold_step (f := fP_56 x4q x5q x6q) rfl ?_; refine fold_step (f := fP_57 x4q x5q x6q) rfl ?_
  rfl
private theorem fP_root_eq (x4q x5q x6q : QR) :
    fP_57 x4q x5q x6q = targetP3d ((x4q.toQ : ℚ) : ℝ) ((x5q.toQ : ℚ) : ℝ) ((x6q.toQ : ℚ) : ℝ) := by
  funext x
  simp only [fP_57, fP_56, fP_55, fP_54, fP_53, fP_52, fP_51, fP_50, fP_49, fP_48, fP_47, fP_46, fP_45, fP_44, fP_43, fP_42, fP_41, fP_40, fP_39, fP_38, fP_37, fP_36, fP_35, fP_34, fP_33, fP_32, fP_31, fP_30, fP_29, fP_28, fP_27, fP_26, fP_25, fP_24, fP_23, fP_22, fP_21, fP_20, fP_19, fP_18, fP_17, fP_16, fP_15, fP_14, fP_13, fP_12, fP_11, fP_10, fP_9, fP_8, fP_7, fP_6, fP_5, fP_4, fP_3, fP_2, fP_1, fP_0, targetP3d, val829, QR.toQ,
    show (⟨0, by omega⟩ : Fin 3) = 0 from rfl, show (⟨1, by omega⟩ : Fin 3) = 1 from rfl,
    show (⟨2, by omega⟩ : Fin 3) = 2 from rfl]
  norm_num
theorem fold_nodesP3d (x4q x5q x6q : QR) :
    ∃ fs, Fold evalFun829 (nodesP3d x4q x5q x6q) [] =
      some (targetP3d ((x4q.toQ : ℚ) : ℝ) ((x5q.toQ : ℚ) : ℝ) ((x6q.toQ : ℚ) : ℝ) :: fs) := by
  rw [← fP_root_eq x4q x5q x6q]; exact ⟨_, fold_nodesP3d_raw x4q x5q x6q⟩

theorem leafP3d (x4q x5q x6q : QR) (lo hi cq wq : Fin 3 → QR)
    (hok : boxOkBN lo hi cq wq = true)
    (hpack : pCheckFuseSymK2 lit7P829
      (wp829 ⟨lo, hi, cq, wq, nodesP3d x4q x5q x6q⟩)
      ⟨lo, hi, cq, wq, nodesP3d x4q x5q x6q⟩ = true) :
    ∀ x, (BoxN.mk lo hi).mem x →
      0 < targetP3d ((x4q.toQ : ℚ) : ℝ) ((x5q.toQ : ℚ) : ℝ) ((x6q.toQ : ℚ) : ℝ) x :=
  leaf829_of_packed lo hi cq wq (nodesP3d x4q x5q x6q)
    (nodesP3d_pre829 x4q x5q x6q) (fold_nodesP3d x4q x5q x6q) hok hpack

#print axioms leafMain11
#print axioms leafMain12
#print axioms leafX4lb
#print axioms leafDen2
#print axioms leafDen3
#print axioms leafP3d

end LP829Family
end NLI6
end Kepler.Text.TaylorSecond
