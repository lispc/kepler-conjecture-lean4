/-
Kepler.Text.TaylorSecond.NLI6.LP829Family.AlignSib — lane `lp-829-wave23-close-w1`
(2026-12-09).

Parameterized DAG templates, leaf-independent `preSib` & `evalFunSib` fold alignments,
target real functions, and one-shot leaf terminals for all 4 Wave 2+3 siblings:
  1. `targetMainSib id` (88-node Branch-S, 2 sqrt, pure tag-11 atans, parameterized by `SibId`);
  2. `targetF640` (116-node Branch-F floor face `x4 = 4` for `6404645741`, 1 sqrt, 3 tag-11 atans);
  3. `ok640` combined predicate + `leaf640S` / `leaf640F` terminals.

Generated whole-file by `emit_wave23.py`. Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.LP829Family.KitSib
import Kepler.Text.TaylorSecond.NLI6.LP829Family.Align829

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace LP829Family

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero QR.toQ)
open Kepler.Text.TaylorCert.Packed

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-! ## 0. Sibling parameter lookup and fold helpers -/

noncomputable def sibC : SibId → ℝ
  | .s640 => (957 / 500 : ℝ)
  | .s196 => (29 / 10 : ℝ)
  | .s672 => (81 / 20 : ℝ)
  | .s251 => (34079 / 5000 : ℝ)

noncomputable def sibT : SibId → ℝ
  | .s640 => (31 / 200 : ℝ)
  | .s196 => (21 / 100 : ℝ)
  | .s672 => (501 / 2000 : ℝ)
  | .s251 => (79 / 250 : ℝ)

def sibIdxScp1 : SibId → Nat | .s640 => 3 | .s196 => 7 | .s672 => 11 | .s251 => 15
def sibIdxTwoSc : SibId → Nat | .s640 => 4 | .s196 => 8 | .s672 => 12 | .s251 => 16
def sibIdxDih1 : SibId → Nat | .s640 => 5 | .s196 => 9 | .s672 => 13 | .s251 => 17
def sibIdxConstSub : SibId → Nat | .s640 => 6 | .s196 => 10 | .s672 => 14 | .s251 => 18

def sibLitScp1 : SibId → Jet 5
  | .s640 => litSqrtCp1_640 5 | .s196 => litSqrtCp1_196 5 | .s672 => litSqrtCp1_672 5 | .s251 => litSqrtCp1_251 5
def sibLitTwoSc : SibId → Jet 5
  | .s640 => litTwoSqrtC_640 5 | .s196 => litTwoSqrtC_196 5 | .s672 => litTwoSqrtC_672 5 | .s251 => litTwoSqrtC_251 5
def sibLitDih1 : SibId → Jet 5
  | .s640 => litDih1_640 5 | .s196 => litDih1_196 5 | .s672 => litDih1_672 5 | .s251 => litDih1_251 5
def sibLitConstSub : SibId → Jet 5
  | .s640 => litConstSub_640 5 | .s196 => litConstSub_196 5 | .s672 => litConstSub_672 5 | .s251 => litConstSub_251 5

private theorem sibIdxScp1_lt (id : SibId) : sibIdxScp1 id < 19 := by cases id <;> decide
private theorem sibIdxTwoSc_lt (id : SibId) : sibIdxTwoSc id < 19 := by cases id <;> decide
private theorem sibIdxDih1_lt (id : SibId) : sibIdxDih1 id < 19 := by cases id <;> decide
private theorem sibIdxConstSub_lt (id : SibId) : sibIdxConstSub id < 19 := by cases id <;> decide

private theorem fold_step_sib {n : Nat} {acc : List ((Fin n → ℝ) → ℝ)} {nd : NNode n}
    {rest : List (NNode n)} {f : (Fin n → ℝ) → ℝ} {out : Option (List ((Fin n → ℝ) → ℝ))}
    (h1 : evalFunSib acc nd = some f) (h2 : Fold evalFunSib rest (f :: acc) = out) :
    Fold evalFunSib (nd :: rest) acc = out := by simp only [Fold, h1, h2]

private theorem evalFunSib_lit7 {n : Nat} (acc : List ((Fin n → ℝ) → ℝ)) (k : Nat) (hk : k < 19) (j : Jet n) :
    evalFunSib acc ⟨7, k, 0, dZero, dZero, dZero, dZero, 0, 0, j⟩ = some (fun _ => valSib k) := by
  simp [evalFunSib, hk]

/-! ## 1. Parameterized Branch-S (88 nodes, 5D, 2 sqrt, pure tag-11 atans) -/

noncomputable def targetMainSib (id : SibId) (x : Fin 5 → ℝ) : ℝ :=
  let y1 := x 0; let y2 := x 1; let y3 := x 2; let y5 := x 3; let y6 := x 4
  let x1 := y1 * y1; let x2 := y2 * y2; let x3 := y3 * y3; let x5 := y5 * y5; let x6 := y6 * y6
  let u126 := x1 * (2 * (x2 + x6) - x1) - (x2 - x6) * (x2 - x6)
  let u135 := x1 * (2 * (x3 + x5) - x1) - (x3 - x5) * (x3 - x5)
  let s126 := Real.sqrt u126
  let s135 := Real.sqrt u135
  let p126 := x1 + x2 - x6
  let p135 := x1 + x3 - x5
  let scp1 := Real.sqrt (sibC id + 1)
  let twoSc := 2 * Real.sqrt (sibC id)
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
  (rho1 * Real.arctan (Real.sqrt (sibC id)) + (rho2 * d2 + rho3 * d3)) -
    ((1 + const1) * Real.pi + sibT id)

def nodesSibPre : List (NNode 5) := [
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
def nodesSibRest (id : SibId) : List (NNode 5) := [
  ⟨2, 5, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 28, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 5, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 30, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨7, sibIdxScp1 id, 0, dZero, dZero, dZero, dZero, 0, 0, sibLitScp1 id⟩,
  ⟨7, sibIdxTwoSc id, 0, dZero, dZero, dZero, dZero, 0, 0, sibLitTwoSc id⟩,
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
  ⟨7, 0, 0, dZero, dZero, dZero, dZero, 0, 0, litPi2PlusAh 5⟩,
  ⟨11, 52, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 64, 65, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨7, 1, 0, dZero, dZero, dZero, dZero, 0, 0, litPi2MinusAh 5⟩,
  ⟨11, 63, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 67, 68, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨7, 2, 0, dZero, dZero, dZero, dZero, 0, 0, litCLy 5⟩,
  ⟨3, 0, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 70, 71, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 10, 72, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 1, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 70, 74, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 10, 75, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 2, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 70, 77, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 10, 78, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨7, sibIdxDih1 id, 0, dZero, dZero, dZero, dZero, 0, 0, sibLitDih1 id⟩,
  ⟨4, 73, 80, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 76, 66, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 79, 69, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 82, 83, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 81, 84, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨7, sibIdxConstSub id, 0, dZero, dZero, dZero, dZero, 0, 0, sibLitConstSub id⟩,
  ⟨3, 85, 86, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩
]
def nodesSibS (id : SibId) (s0 s1 s2 s3 s4 s5 s6 s7 : QR) : List (NNode 5) :=
  nodesSibPre ++ [mkSqrtS1 s0 s1 s2 s3, mkSqrtS2 s4 s5 s6 s7] ++ nodesSibRest id
private theorem preSibS_ok : nodesSibPre.all preSib = true := by decide +kernel
private theorem restSibS_ok (id : SibId) : (nodesSibRest id).all preSib = true := by cases id <;> decide +kernel
private theorem sqrtSib1_ok (s0 s1 s2 s3 : QR) : preSib (mkSqrtS1 s0 s1 s2 s3) = true := rfl
private theorem sqrtSib2_ok (s4 s5 s6 s7 : QR) : preSib (mkSqrtS2 s4 s5 s6 s7) = true := rfl
theorem nodesSibS_preSib (id : SibId) (s0 s1 s2 s3 s4 s5 s6 s7 : QR) :
    (nodesSibS id s0 s1 s2 s3 s4 s5 s6 s7).all preSib = true := by
  simp only [nodesSibS, List.all_append, List.all_cons, List.all_nil,
    preSibS_ok, restSibS_ok, sqrtSib1_ok, sqrtSib2_ok, Bool.and_true]

private noncomputable def fSibS_0 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun x => x ⟨0, by omega⟩
private noncomputable def fSibS_1 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun x => x ⟨1, by omega⟩
private noncomputable def fSibS_2 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun x => x ⟨2, by omega⟩
private noncomputable def fSibS_3 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun x => x ⟨3, by omega⟩
private noncomputable def fSibS_4 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun x => x ⟨4, by omega⟩
private noncomputable def fSibS_5 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun x => fSibS_0 id x * fSibS_0 id x
private noncomputable def fSibS_6 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun x => fSibS_1 id x * fSibS_1 id x
private noncomputable def fSibS_7 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun x => fSibS_2 id x * fSibS_2 id x
private noncomputable def fSibS_8 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun x => fSibS_3 id x * fSibS_3 id x
private noncomputable def fSibS_9 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun x => fSibS_4 id x * fSibS_4 id x
private noncomputable def fSibS_10 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun _ => (((((⟨(1 : Int), 0⟩ : QR).n : ℚ) / ((((⟨(1 : Int), 0⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def fSibS_11 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun _ => (((((⟨(2 : Int), 0⟩ : QR).n : ℚ) / ((((⟨(2 : Int), 0⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def fSibS_12 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun x => fSibS_6 id x - fSibS_9 id x
private noncomputable def fSibS_13 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun x => fSibS_6 id x + fSibS_9 id x
private noncomputable def fSibS_14 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun x => fSibS_11 id x * fSibS_13 id x
private noncomputable def fSibS_15 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun x => fSibS_14 id x - fSibS_5 id x
private noncomputable def fSibS_16 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun x => fSibS_5 id x * fSibS_15 id x
private noncomputable def fSibS_17 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun x => fSibS_12 id x * fSibS_12 id x
private noncomputable def fSibS_18 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun x => fSibS_16 id x - fSibS_17 id x
private noncomputable def fSibS_19 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun x => fSibS_7 id x - fSibS_8 id x
private noncomputable def fSibS_20 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun x => fSibS_7 id x + fSibS_8 id x
private noncomputable def fSibS_21 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun x => fSibS_11 id x * fSibS_20 id x
private noncomputable def fSibS_22 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun x => fSibS_21 id x - fSibS_5 id x
private noncomputable def fSibS_23 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun x => fSibS_5 id x * fSibS_22 id x
private noncomputable def fSibS_24 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun x => fSibS_19 id x * fSibS_19 id x
private noncomputable def fSibS_25 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun x => fSibS_23 id x - fSibS_24 id x
private noncomputable def fSibS_26 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun x => Real.sqrt (fSibS_18 id x)
private noncomputable def fSibS_27 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun x => Real.sqrt (fSibS_25 id x)
private noncomputable def fSibS_28 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun x => fSibS_5 id x + fSibS_6 id x
private noncomputable def fSibS_29 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun x => fSibS_28 id x - fSibS_9 id x
private noncomputable def fSibS_30 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun x => fSibS_5 id x + fSibS_7 id x
private noncomputable def fSibS_31 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun x => fSibS_30 id x - fSibS_8 id x
private noncomputable def fSibS_32 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun _ => valSib (sibIdxScp1 id)
private noncomputable def fSibS_33 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun _ => valSib (sibIdxTwoSc id)
private noncomputable def fSibS_34 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun x => fSibS_31 id x * fSibS_26 id x
private noncomputable def fSibS_35 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun x => fSibS_32 id x * fSibS_34 id x
private noncomputable def fSibS_36 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun x => fSibS_29 id x * fSibS_27 id x
private noncomputable def fSibS_37 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun x => fSibS_32 id x * fSibS_36 id x
private noncomputable def fSibS_38 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun x => fSibS_0 id x * fSibS_1 id x
private noncomputable def fSibS_39 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun x => fSibS_33 id x * fSibS_38 id x
private noncomputable def fSibS_40 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun x => fSibS_0 id x * fSibS_2 id x
private noncomputable def fSibS_41 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun x => fSibS_33 id x * fSibS_40 id x
private noncomputable def fSibS_42 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun x => fSibS_11 id x * fSibS_29 id x
private noncomputable def fSibS_43 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun x => fSibS_42 id x - fSibS_39 id x
private noncomputable def fSibS_44 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun x => fSibS_43 id x * fSibS_27 id x
private noncomputable def fSibS_45 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun x => fSibS_11 id x * fSibS_35 id x
private noncomputable def fSibS_46 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun x => fSibS_44 id x - fSibS_45 id x
private noncomputable def fSibS_47 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun x => fSibS_11 id x * fSibS_39 id x
private noncomputable def fSibS_48 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun x => fSibS_29 id x + fSibS_47 id x
private noncomputable def fSibS_49 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun x => fSibS_48 id x * fSibS_27 id x
private noncomputable def fSibS_50 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun x => fSibS_49 id x - fSibS_35 id x
private noncomputable def fSibS_51 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun x => (fSibS_50 id x)⁻¹
private noncomputable def fSibS_52 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun x => fSibS_46 id x * fSibS_51 id x
private noncomputable def fSibS_53 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun x => fSibS_11 id x * fSibS_31 id x
private noncomputable def fSibS_54 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun x => fSibS_53 id x + fSibS_41 id x
private noncomputable def fSibS_55 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun x => fSibS_54 id x * fSibS_26 id x
private noncomputable def fSibS_56 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun x => fSibS_11 id x * fSibS_37 id x
private noncomputable def fSibS_57 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun x => fSibS_55 id x - fSibS_56 id x
private noncomputable def fSibS_58 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun x => fSibS_11 id x * fSibS_41 id x
private noncomputable def fSibS_59 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun x => fSibS_58 id x - fSibS_31 id x
private noncomputable def fSibS_60 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun x => fSibS_59 id x * fSibS_26 id x
private noncomputable def fSibS_61 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun x => fSibS_60 id x + fSibS_37 id x
private noncomputable def fSibS_62 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun x => (fSibS_61 id x)⁻¹
private noncomputable def fSibS_63 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun x => fSibS_57 id x * fSibS_62 id x
private noncomputable def fSibS_64 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun _ => valSib 0
private noncomputable def fSibS_65 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun x => Real.arctan (fSibS_52 id x)
private noncomputable def fSibS_66 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun x => fSibS_64 id x + fSibS_65 id x
private noncomputable def fSibS_67 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun _ => valSib 1
private noncomputable def fSibS_68 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun x => Real.arctan (fSibS_63 id x)
private noncomputable def fSibS_69 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun x => fSibS_67 id x + fSibS_68 id x
private noncomputable def fSibS_70 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun _ => valSib 2
private noncomputable def fSibS_71 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun x => fSibS_0 id x - fSibS_11 id x
private noncomputable def fSibS_72 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun x => fSibS_70 id x * fSibS_71 id x
private noncomputable def fSibS_73 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun x => fSibS_10 id x + fSibS_72 id x
private noncomputable def fSibS_74 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun x => fSibS_1 id x - fSibS_11 id x
private noncomputable def fSibS_75 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun x => fSibS_70 id x * fSibS_74 id x
private noncomputable def fSibS_76 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun x => fSibS_10 id x + fSibS_75 id x
private noncomputable def fSibS_77 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun x => fSibS_2 id x - fSibS_11 id x
private noncomputable def fSibS_78 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun x => fSibS_70 id x * fSibS_77 id x
private noncomputable def fSibS_79 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun x => fSibS_10 id x + fSibS_78 id x
private noncomputable def fSibS_80 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun _ => valSib (sibIdxDih1 id)
private noncomputable def fSibS_81 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun x => fSibS_73 id x * fSibS_80 id x
private noncomputable def fSibS_82 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun x => fSibS_76 id x * fSibS_66 id x
private noncomputable def fSibS_83 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun x => fSibS_79 id x * fSibS_69 id x
private noncomputable def fSibS_84 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun x => fSibS_82 id x + fSibS_83 id x
private noncomputable def fSibS_85 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun x => fSibS_81 id x + fSibS_84 id x
private noncomputable def fSibS_86 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun _ => valSib (sibIdxConstSub id)
private noncomputable def fSibS_87 (id : SibId) : (Fin 5 → ℝ) → ℝ := fun x => fSibS_85 id x - fSibS_86 id x
private theorem fold_nodesSibS_raw (id : SibId) (s0 s1 s2 s3 s4 s5 s6 s7 : QR) :
    Fold evalFunSib (nodesSibS id s0 s1 s2 s3 s4 s5 s6 s7) [] = some (fSibS_87 id :: [fSibS_86 id, fSibS_85 id, fSibS_84 id, fSibS_83 id, fSibS_82 id, fSibS_81 id, fSibS_80 id, fSibS_79 id, fSibS_78 id, fSibS_77 id, fSibS_76 id, fSibS_75 id, fSibS_74 id, fSibS_73 id, fSibS_72 id, fSibS_71 id, fSibS_70 id, fSibS_69 id, fSibS_68 id, fSibS_67 id, fSibS_66 id, fSibS_65 id, fSibS_64 id, fSibS_63 id, fSibS_62 id, fSibS_61 id, fSibS_60 id, fSibS_59 id, fSibS_58 id, fSibS_57 id, fSibS_56 id, fSibS_55 id, fSibS_54 id, fSibS_53 id, fSibS_52 id, fSibS_51 id, fSibS_50 id, fSibS_49 id, fSibS_48 id, fSibS_47 id, fSibS_46 id, fSibS_45 id, fSibS_44 id, fSibS_43 id, fSibS_42 id, fSibS_41 id, fSibS_40 id, fSibS_39 id, fSibS_38 id, fSibS_37 id, fSibS_36 id, fSibS_35 id, fSibS_34 id, fSibS_33 id, fSibS_32 id, fSibS_31 id, fSibS_30 id, fSibS_29 id, fSibS_28 id, fSibS_27 id, fSibS_26 id, fSibS_25 id, fSibS_24 id, fSibS_23 id, fSibS_22 id, fSibS_21 id, fSibS_20 id, fSibS_19 id, fSibS_18 id, fSibS_17 id, fSibS_16 id, fSibS_15 id, fSibS_14 id, fSibS_13 id, fSibS_12 id, fSibS_11 id, fSibS_10 id, fSibS_9 id, fSibS_8 id, fSibS_7 id, fSibS_6 id, fSibS_5 id, fSibS_4 id, fSibS_3 id, fSibS_2 id, fSibS_1 id, fSibS_0 id]) := by
  dsimp only [nodesSibS, nodesSibPre, nodesSibRest, mkSqrtS1, mkSqrtS2, List.cons_append, List.nil_append]
  refine fold_step_sib (f := fSibS_0 id) rfl ?_; refine fold_step_sib (f := fSibS_1 id) rfl ?_; refine fold_step_sib (f := fSibS_2 id) rfl ?_; refine fold_step_sib (f := fSibS_3 id) rfl ?_
  refine fold_step_sib (f := fSibS_4 id) rfl ?_; refine fold_step_sib (f := fSibS_5 id) rfl ?_; refine fold_step_sib (f := fSibS_6 id) rfl ?_; refine fold_step_sib (f := fSibS_7 id) rfl ?_
  refine fold_step_sib (f := fSibS_8 id) rfl ?_; refine fold_step_sib (f := fSibS_9 id) rfl ?_; refine fold_step_sib (f := fSibS_10 id) rfl ?_; refine fold_step_sib (f := fSibS_11 id) rfl ?_
  refine fold_step_sib (f := fSibS_12 id) rfl ?_; refine fold_step_sib (f := fSibS_13 id) rfl ?_; refine fold_step_sib (f := fSibS_14 id) rfl ?_; refine fold_step_sib (f := fSibS_15 id) rfl ?_
  refine fold_step_sib (f := fSibS_16 id) rfl ?_; refine fold_step_sib (f := fSibS_17 id) rfl ?_; refine fold_step_sib (f := fSibS_18 id) rfl ?_; refine fold_step_sib (f := fSibS_19 id) rfl ?_
  refine fold_step_sib (f := fSibS_20 id) rfl ?_; refine fold_step_sib (f := fSibS_21 id) rfl ?_; refine fold_step_sib (f := fSibS_22 id) rfl ?_; refine fold_step_sib (f := fSibS_23 id) rfl ?_
  refine fold_step_sib (f := fSibS_24 id) rfl ?_; refine fold_step_sib (f := fSibS_25 id) rfl ?_; refine fold_step_sib (f := fSibS_26 id) rfl ?_; refine fold_step_sib (f := fSibS_27 id) rfl ?_
  refine fold_step_sib (f := fSibS_28 id) rfl ?_; refine fold_step_sib (f := fSibS_29 id) rfl ?_; refine fold_step_sib (f := fSibS_30 id) rfl ?_; refine fold_step_sib (f := fSibS_31 id) rfl ?_
  refine fold_step_sib (f := fSibS_32 id) (evalFunSib_lit7 _ _ (sibIdxScp1_lt id) _) ?_; refine fold_step_sib (f := fSibS_33 id) (evalFunSib_lit7 _ _ (sibIdxTwoSc_lt id) _) ?_; refine fold_step_sib (f := fSibS_34 id) rfl ?_; refine fold_step_sib (f := fSibS_35 id) rfl ?_
  refine fold_step_sib (f := fSibS_36 id) rfl ?_; refine fold_step_sib (f := fSibS_37 id) rfl ?_; refine fold_step_sib (f := fSibS_38 id) rfl ?_; refine fold_step_sib (f := fSibS_39 id) rfl ?_
  refine fold_step_sib (f := fSibS_40 id) rfl ?_; refine fold_step_sib (f := fSibS_41 id) rfl ?_; refine fold_step_sib (f := fSibS_42 id) rfl ?_; refine fold_step_sib (f := fSibS_43 id) rfl ?_
  refine fold_step_sib (f := fSibS_44 id) rfl ?_; refine fold_step_sib (f := fSibS_45 id) rfl ?_; refine fold_step_sib (f := fSibS_46 id) rfl ?_; refine fold_step_sib (f := fSibS_47 id) rfl ?_
  refine fold_step_sib (f := fSibS_48 id) rfl ?_; refine fold_step_sib (f := fSibS_49 id) rfl ?_; refine fold_step_sib (f := fSibS_50 id) rfl ?_; refine fold_step_sib (f := fSibS_51 id) rfl ?_
  refine fold_step_sib (f := fSibS_52 id) rfl ?_; refine fold_step_sib (f := fSibS_53 id) rfl ?_; refine fold_step_sib (f := fSibS_54 id) rfl ?_; refine fold_step_sib (f := fSibS_55 id) rfl ?_
  refine fold_step_sib (f := fSibS_56 id) rfl ?_; refine fold_step_sib (f := fSibS_57 id) rfl ?_; refine fold_step_sib (f := fSibS_58 id) rfl ?_; refine fold_step_sib (f := fSibS_59 id) rfl ?_
  refine fold_step_sib (f := fSibS_60 id) rfl ?_; refine fold_step_sib (f := fSibS_61 id) rfl ?_; refine fold_step_sib (f := fSibS_62 id) rfl ?_; refine fold_step_sib (f := fSibS_63 id) rfl ?_
  refine fold_step_sib (f := fSibS_64 id) rfl ?_; refine fold_step_sib (f := fSibS_65 id) rfl ?_; refine fold_step_sib (f := fSibS_66 id) rfl ?_; refine fold_step_sib (f := fSibS_67 id) rfl ?_
  refine fold_step_sib (f := fSibS_68 id) rfl ?_; refine fold_step_sib (f := fSibS_69 id) rfl ?_; refine fold_step_sib (f := fSibS_70 id) rfl ?_; refine fold_step_sib (f := fSibS_71 id) rfl ?_
  refine fold_step_sib (f := fSibS_72 id) rfl ?_; refine fold_step_sib (f := fSibS_73 id) rfl ?_; refine fold_step_sib (f := fSibS_74 id) rfl ?_; refine fold_step_sib (f := fSibS_75 id) rfl ?_
  refine fold_step_sib (f := fSibS_76 id) rfl ?_; refine fold_step_sib (f := fSibS_77 id) rfl ?_; refine fold_step_sib (f := fSibS_78 id) rfl ?_; refine fold_step_sib (f := fSibS_79 id) rfl ?_
  refine fold_step_sib (f := fSibS_80 id) (evalFunSib_lit7 _ _ (sibIdxDih1_lt id) _) ?_; refine fold_step_sib (f := fSibS_81 id) rfl ?_; refine fold_step_sib (f := fSibS_82 id) rfl ?_; refine fold_step_sib (f := fSibS_83 id) rfl ?_
  refine fold_step_sib (f := fSibS_84 id) rfl ?_; refine fold_step_sib (f := fSibS_85 id) rfl ?_; refine fold_step_sib (f := fSibS_86 id) (evalFunSib_lit7 _ _ (sibIdxConstSub_lt id) _) ?_; refine fold_step_sib (f := fSibS_87 id) rfl ?_
  rfl
private theorem fSibS_87_eq (id : SibId) : fSibS_87 id = targetMainSib id := by
  cases id <;> (
    funext x
    simp only [fSibS_87, fSibS_86, fSibS_85, fSibS_84, fSibS_83, fSibS_82, fSibS_81, fSibS_80, fSibS_79, fSibS_78, fSibS_77, fSibS_76, fSibS_75, fSibS_74, fSibS_73, fSibS_72, fSibS_71, fSibS_70, fSibS_69, fSibS_68, fSibS_67, fSibS_66, fSibS_65, fSibS_64, fSibS_63, fSibS_62, fSibS_61, fSibS_60, fSibS_59, fSibS_58, fSibS_57, fSibS_56, fSibS_55, fSibS_54, fSibS_53, fSibS_52, fSibS_51, fSibS_50, fSibS_49, fSibS_48, fSibS_47, fSibS_46, fSibS_45, fSibS_44, fSibS_43, fSibS_42, fSibS_41, fSibS_40, fSibS_39, fSibS_38, fSibS_37, fSibS_36, fSibS_35, fSibS_34, fSibS_33, fSibS_32, fSibS_31, fSibS_30, fSibS_29, fSibS_28, fSibS_27, fSibS_26, fSibS_25, fSibS_24, fSibS_23, fSibS_22, fSibS_21, fSibS_20, fSibS_19, fSibS_18, fSibS_17, fSibS_16, fSibS_15, fSibS_14, fSibS_13, fSibS_12, fSibS_11, fSibS_10, fSibS_9, fSibS_8, fSibS_7, fSibS_6, fSibS_5, fSibS_4, fSibS_3, fSibS_2, fSibS_1, fSibS_0, targetMainSib, sibC, sibT, sibIdxScp1, sibIdxTwoSc, sibIdxDih1, sibIdxConstSub, valSib,
      show (⟨0, by omega⟩ : Fin 5) = 0 from rfl, show (⟨1, by omega⟩ : Fin 5) = 1 from rfl,
      show (⟨2, by omega⟩ : Fin 5) = 2 from rfl, show (⟨3, by omega⟩ : Fin 5) = 3 from rfl,
      show (⟨4, by omega⟩ : Fin 5) = 4 from rfl]
    norm_num)
theorem fold_nodesSibS (id : SibId) (s0 s1 s2 s3 s4 s5 s6 s7 : QR) :
    ∃ fs, Fold evalFunSib (nodesSibS id s0 s1 s2 s3 s4 s5 s6 s7) [] = some (targetMainSib id :: fs) := by
  rw [← fSibS_87_eq id]; exact ⟨_, fold_nodesSibS_raw id s0 s1 s2 s3 s4 s5 s6 s7⟩

theorem leafMainSib (id : SibId) (lo hi cq wq : Fin 5 → QR) (s0 s1 s2 s3 s4 s5 s6 s7 : QR)
    (hok : boxOkBN lo hi cq wq = true)
    (hpack : pCheckFuseSymK2 lit7P829
      (wp829 ⟨lo, hi, cq, wq, nodesSibS id s0 s1 s2 s3 s4 s5 s6 s7⟩)
      ⟨lo, hi, cq, wq, nodesSibS id s0 s1 s2 s3 s4 s5 s6 s7⟩ = true) :
    ∀ x, (BoxN.mk lo hi).mem x → 0 < targetMainSib id x :=
  leafSib_of_packed lo hi cq wq (nodesSibS id s0 s1 s2 s3 s4 s5 s6 s7)
    (nodesSibS_preSib id s0 s1 s2 s3 s4 s5 s6 s7) (fold_nodesSibS id s0 s1 s2 s3 s4 s5 s6 s7) hok hpack

/-! ## 2. Branch-F floor face `x4 = 4` for `6404645741` (116 nodes, 1 sqrt, 3 tag-11 atans) -/

def boxF640 : BoxN 5 := (BoxN.mk ![⟨(1873 : Int), 799⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(813 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(981 : Int), 319⟩, ⟨(413 : Int), 199⟩] : BoxN 5)

noncomputable def targetF640 (x : Fin 5 → ℝ) : ℝ :=
  let y1 := x 0; let y2 := x 1; let y3 := x 2; let y5 := x 3; let y6 := x 4
  let x1 := y1 * y1; let x2 := y2 * y2; let x3 := y3 * y3; let x5 := y5 * y5; let x6 := y6 * y6
  let s2356 := (x2 + x3) + (x5 + x6)
  let d4 := (x2 - x6) * (x5 - x3) + x1 * ((s2356 - x1) - 8)
  let u126 := x1 * (2 * (x2 + x6) - x1) - (x2 - x6) * (x2 - x6)
  let u135 := x1 * (2 * (x3 + x5) - x1) - (x3 - x5) * (x3 - x5)
  let S1 := Real.sqrt (u126 * u135 - d4 * d4)
  let d5 := (x1 - x6) * (4 - x3) + x2 * (((x1 + x3) + (4 + x6)) - (x2 + 2 * x5))
  let d6 := (x1 - x5) * (4 - x2) + x3 * (((x1 + x2) + (4 + x5)) - (x3 + 2 * x6))
  let den1 := 2 * S1 + d4
  let u1 := (S1 - 2 * d4) * den1⁻¹
  let N2 := 0 - y1 * d5
  let D2 := y2 * S1
  let den2 := 2 * D2 + N2
  let u2 := (2 * N2 - D2) * den2⁻¹
  let N3 := 0 - y1 * d6
  let D3 := y3 * S1
  let den3 := 2 * D3 - N3
  let u3 := (2 * N3 + D3) * den3⁻¹
  let dih1 := (Real.pi / 2 - Real.arctan (1 / 2 : ℝ)) + Real.arctan u1
  let dih2 := (Real.pi / 2 + Real.arctan (1 / 2 : ℝ)) + Real.arctan u2
  let dih3 := (Real.pi / 2 - Real.arctan (1 / 2 : ℝ)) + Real.arctan u3
  let cLy := const1 * (25 / 13 : ℝ)
  let rho1 := 1 + cLy * (y1 - 2)
  let rho2 := 1 + cLy * (y2 - 2)
  let rho3 := 1 + cLy * (y3 - 2)
  (rho1 * dih1 + (rho2 * dih2 + rho3 * dih3)) - ((1 + const1) * Real.pi + (31 / 200 : ℝ))

def nodesF640Pre : List (NNode 5) := [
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
  ⟨0, 0, 0, ⟨(4 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨0, 0, 0, ⟨(8 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨0, 0, 0, ⟨(2 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨0, 0, 0, ⟨(1 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 6, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 8, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 14, 15, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 6, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 8, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 17, 18, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 16, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 20, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 5, 21, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 19, 22, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 6, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 6, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 12, 25, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 26, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 5, 27, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 24, 24, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 28, 29, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 7, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 7, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 12, 32, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 33, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 5, 34, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 31, 31, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 35, 36, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 30, 37, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 23, 23, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 38, 39, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩
]
def mkSqrtF640 (s0 s1 s2 s3 : QR) : NNode 5 := ⟨6, 40, 0, s0, s1, s2, s3, 0, 0, dZeroJet 5⟩
def nodesF640Post : List (NNode 5) := [
  ⟨3, 5, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 10, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 42, 43, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 5, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 10, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 45, 46, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 12, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 6, 48, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 47, 49, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 6, 50, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 44, 51, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 5, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 10, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 53, 54, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 5, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 10, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 56, 57, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 12, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 7, 59, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 58, 60, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 7, 61, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 55, 62, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 12, 41, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 64, 23, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 12, 23, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 41, 66, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨5, 65, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 67, 68, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨0, 0, 0, ⟨(0 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 0, 52, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 70, 71, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 1, 41, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 12, 73, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 74, 72, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 12, 72, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 76, 73, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨5, 75, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 77, 78, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨0, 0, 0, ⟨(0 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 0, 63, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 80, 81, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 2, 41, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 12, 83, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 84, 82, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 12, 82, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 86, 83, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨5, 85, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 87, 88, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨7, 1, 0, dZero, dZero, dZero, dZero, 0, 0, litPi2MinusAh 5⟩,
  ⟨11, 69, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 90, 91, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨7, 0, 0, dZero, dZero, dZero, dZero, 0, 0, litPi2PlusAh 5⟩,
  ⟨11, 79, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 93, 94, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨7, 1, 0, dZero, dZero, dZero, dZero, 0, 0, litPi2MinusAh 5⟩,
  ⟨11, 89, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 96, 97, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨7, 2, 0, dZero, dZero, dZero, dZero, 0, 0, litCLy 5⟩,
  ⟨3, 0, 12, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 99, 100, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 13, 101, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 1, 12, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 99, 103, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 13, 104, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 2, 12, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 99, 106, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 13, 107, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 102, 92, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 105, 95, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 108, 98, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 110, 111, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 109, 112, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨7, 6, 0, dZero, dZero, dZero, dZero, 0, 0, litConstSub_640 5⟩,
  ⟨3, 113, 114, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩
]
def nodesF640 (s0 s1 s2 s3 : QR) : List (NNode 5) :=
  nodesF640Pre ++ [mkSqrtF640 s0 s1 s2 s3] ++ nodesF640Post
private theorem preF640_ok : nodesF640Pre.all preSib = true := by decide +kernel
private theorem postF640_ok : nodesF640Post.all preSib = true := by decide +kernel
private theorem sqrtF640_ok (s0 s1 s2 s3 : QR) : preSib (mkSqrtF640 s0 s1 s2 s3) = true := rfl
theorem nodesF640_preSib (s0 s1 s2 s3 : QR) : (nodesF640 s0 s1 s2 s3).all preSib = true := by
  simp only [nodesF640, List.all_append, List.all_cons, List.all_nil,
    preF640_ok, postF640_ok, sqrtF640_ok, Bool.and_true]

private noncomputable def fF640_0 : (Fin 5 → ℝ) → ℝ := fun x => x ⟨0, by omega⟩
private noncomputable def fF640_1 : (Fin 5 → ℝ) → ℝ := fun x => x ⟨1, by omega⟩
private noncomputable def fF640_2 : (Fin 5 → ℝ) → ℝ := fun x => x ⟨2, by omega⟩
private noncomputable def fF640_3 : (Fin 5 → ℝ) → ℝ := fun x => x ⟨3, by omega⟩
private noncomputable def fF640_4 : (Fin 5 → ℝ) → ℝ := fun x => x ⟨4, by omega⟩
private noncomputable def fF640_5 : (Fin 5 → ℝ) → ℝ := fun x => fF640_0 x * fF640_0 x
private noncomputable def fF640_6 : (Fin 5 → ℝ) → ℝ := fun x => fF640_1 x * fF640_1 x
private noncomputable def fF640_7 : (Fin 5 → ℝ) → ℝ := fun x => fF640_2 x * fF640_2 x
private noncomputable def fF640_8 : (Fin 5 → ℝ) → ℝ := fun x => fF640_3 x * fF640_3 x
private noncomputable def fF640_9 : (Fin 5 → ℝ) → ℝ := fun x => fF640_4 x * fF640_4 x
private noncomputable def fF640_10 : (Fin 5 → ℝ) → ℝ := fun _ => (((((⟨(4 : Int), 0⟩ : QR).n : ℚ) / ((((⟨(4 : Int), 0⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def fF640_11 : (Fin 5 → ℝ) → ℝ := fun _ => (((((⟨(8 : Int), 0⟩ : QR).n : ℚ) / ((((⟨(8 : Int), 0⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def fF640_12 : (Fin 5 → ℝ) → ℝ := fun _ => (((((⟨(2 : Int), 0⟩ : QR).n : ℚ) / ((((⟨(2 : Int), 0⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def fF640_13 : (Fin 5 → ℝ) → ℝ := fun _ => (((((⟨(1 : Int), 0⟩ : QR).n : ℚ) / ((((⟨(1 : Int), 0⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def fF640_14 : (Fin 5 → ℝ) → ℝ := fun x => fF640_6 x + fF640_7 x
private noncomputable def fF640_15 : (Fin 5 → ℝ) → ℝ := fun x => fF640_8 x + fF640_9 x
private noncomputable def fF640_16 : (Fin 5 → ℝ) → ℝ := fun x => fF640_14 x + fF640_15 x
private noncomputable def fF640_17 : (Fin 5 → ℝ) → ℝ := fun x => fF640_6 x - fF640_9 x
private noncomputable def fF640_18 : (Fin 5 → ℝ) → ℝ := fun x => fF640_8 x - fF640_7 x
private noncomputable def fF640_19 : (Fin 5 → ℝ) → ℝ := fun x => fF640_17 x * fF640_18 x
private noncomputable def fF640_20 : (Fin 5 → ℝ) → ℝ := fun x => fF640_16 x - fF640_5 x
private noncomputable def fF640_21 : (Fin 5 → ℝ) → ℝ := fun x => fF640_20 x - fF640_11 x
private noncomputable def fF640_22 : (Fin 5 → ℝ) → ℝ := fun x => fF640_5 x * fF640_21 x
private noncomputable def fF640_23 : (Fin 5 → ℝ) → ℝ := fun x => fF640_19 x + fF640_22 x
private noncomputable def fF640_24 : (Fin 5 → ℝ) → ℝ := fun x => fF640_6 x - fF640_9 x
private noncomputable def fF640_25 : (Fin 5 → ℝ) → ℝ := fun x => fF640_6 x + fF640_9 x
private noncomputable def fF640_26 : (Fin 5 → ℝ) → ℝ := fun x => fF640_12 x * fF640_25 x
private noncomputable def fF640_27 : (Fin 5 → ℝ) → ℝ := fun x => fF640_26 x - fF640_5 x
private noncomputable def fF640_28 : (Fin 5 → ℝ) → ℝ := fun x => fF640_5 x * fF640_27 x
private noncomputable def fF640_29 : (Fin 5 → ℝ) → ℝ := fun x => fF640_24 x * fF640_24 x
private noncomputable def fF640_30 : (Fin 5 → ℝ) → ℝ := fun x => fF640_28 x - fF640_29 x
private noncomputable def fF640_31 : (Fin 5 → ℝ) → ℝ := fun x => fF640_7 x - fF640_8 x
private noncomputable def fF640_32 : (Fin 5 → ℝ) → ℝ := fun x => fF640_7 x + fF640_8 x
private noncomputable def fF640_33 : (Fin 5 → ℝ) → ℝ := fun x => fF640_12 x * fF640_32 x
private noncomputable def fF640_34 : (Fin 5 → ℝ) → ℝ := fun x => fF640_33 x - fF640_5 x
private noncomputable def fF640_35 : (Fin 5 → ℝ) → ℝ := fun x => fF640_5 x * fF640_34 x
private noncomputable def fF640_36 : (Fin 5 → ℝ) → ℝ := fun x => fF640_31 x * fF640_31 x
private noncomputable def fF640_37 : (Fin 5 → ℝ) → ℝ := fun x => fF640_35 x - fF640_36 x
private noncomputable def fF640_38 : (Fin 5 → ℝ) → ℝ := fun x => fF640_30 x * fF640_37 x
private noncomputable def fF640_39 : (Fin 5 → ℝ) → ℝ := fun x => fF640_23 x * fF640_23 x
private noncomputable def fF640_40 : (Fin 5 → ℝ) → ℝ := fun x => fF640_38 x - fF640_39 x
private noncomputable def fF640_41 : (Fin 5 → ℝ) → ℝ := fun x => Real.sqrt (fF640_40 x)
private noncomputable def fF640_42 : (Fin 5 → ℝ) → ℝ := fun x => fF640_5 x - fF640_9 x
private noncomputable def fF640_43 : (Fin 5 → ℝ) → ℝ := fun x => fF640_10 x - fF640_7 x
private noncomputable def fF640_44 : (Fin 5 → ℝ) → ℝ := fun x => fF640_42 x * fF640_43 x
private noncomputable def fF640_45 : (Fin 5 → ℝ) → ℝ := fun x => fF640_5 x + fF640_7 x
private noncomputable def fF640_46 : (Fin 5 → ℝ) → ℝ := fun x => fF640_10 x + fF640_9 x
private noncomputable def fF640_47 : (Fin 5 → ℝ) → ℝ := fun x => fF640_45 x + fF640_46 x
private noncomputable def fF640_48 : (Fin 5 → ℝ) → ℝ := fun x => fF640_12 x * fF640_8 x
private noncomputable def fF640_49 : (Fin 5 → ℝ) → ℝ := fun x => fF640_6 x + fF640_48 x
private noncomputable def fF640_50 : (Fin 5 → ℝ) → ℝ := fun x => fF640_47 x - fF640_49 x
private noncomputable def fF640_51 : (Fin 5 → ℝ) → ℝ := fun x => fF640_6 x * fF640_50 x
private noncomputable def fF640_52 : (Fin 5 → ℝ) → ℝ := fun x => fF640_44 x + fF640_51 x
private noncomputable def fF640_53 : (Fin 5 → ℝ) → ℝ := fun x => fF640_5 x - fF640_8 x
private noncomputable def fF640_54 : (Fin 5 → ℝ) → ℝ := fun x => fF640_10 x - fF640_6 x
private noncomputable def fF640_55 : (Fin 5 → ℝ) → ℝ := fun x => fF640_53 x * fF640_54 x
private noncomputable def fF640_56 : (Fin 5 → ℝ) → ℝ := fun x => fF640_5 x + fF640_6 x
private noncomputable def fF640_57 : (Fin 5 → ℝ) → ℝ := fun x => fF640_10 x + fF640_8 x
private noncomputable def fF640_58 : (Fin 5 → ℝ) → ℝ := fun x => fF640_56 x + fF640_57 x
private noncomputable def fF640_59 : (Fin 5 → ℝ) → ℝ := fun x => fF640_12 x * fF640_9 x
private noncomputable def fF640_60 : (Fin 5 → ℝ) → ℝ := fun x => fF640_7 x + fF640_59 x
private noncomputable def fF640_61 : (Fin 5 → ℝ) → ℝ := fun x => fF640_58 x - fF640_60 x
private noncomputable def fF640_62 : (Fin 5 → ℝ) → ℝ := fun x => fF640_7 x * fF640_61 x
private noncomputable def fF640_63 : (Fin 5 → ℝ) → ℝ := fun x => fF640_55 x + fF640_62 x
private noncomputable def fF640_64 : (Fin 5 → ℝ) → ℝ := fun x => fF640_12 x * fF640_41 x
private noncomputable def fF640_65 : (Fin 5 → ℝ) → ℝ := fun x => fF640_64 x + fF640_23 x
private noncomputable def fF640_66 : (Fin 5 → ℝ) → ℝ := fun x => fF640_12 x * fF640_23 x
private noncomputable def fF640_67 : (Fin 5 → ℝ) → ℝ := fun x => fF640_41 x - fF640_66 x
private noncomputable def fF640_68 : (Fin 5 → ℝ) → ℝ := fun x => (fF640_65 x)⁻¹
private noncomputable def fF640_69 : (Fin 5 → ℝ) → ℝ := fun x => fF640_67 x * fF640_68 x
private noncomputable def fF640_70 : (Fin 5 → ℝ) → ℝ := fun _ => (((((⟨(0 : Int), 0⟩ : QR).n : ℚ) / ((((⟨(0 : Int), 0⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def fF640_71 : (Fin 5 → ℝ) → ℝ := fun x => fF640_0 x * fF640_52 x
private noncomputable def fF640_72 : (Fin 5 → ℝ) → ℝ := fun x => fF640_70 x - fF640_71 x
private noncomputable def fF640_73 : (Fin 5 → ℝ) → ℝ := fun x => fF640_1 x * fF640_41 x
private noncomputable def fF640_74 : (Fin 5 → ℝ) → ℝ := fun x => fF640_12 x * fF640_73 x
private noncomputable def fF640_75 : (Fin 5 → ℝ) → ℝ := fun x => fF640_74 x + fF640_72 x
private noncomputable def fF640_76 : (Fin 5 → ℝ) → ℝ := fun x => fF640_12 x * fF640_72 x
private noncomputable def fF640_77 : (Fin 5 → ℝ) → ℝ := fun x => fF640_76 x - fF640_73 x
private noncomputable def fF640_78 : (Fin 5 → ℝ) → ℝ := fun x => (fF640_75 x)⁻¹
private noncomputable def fF640_79 : (Fin 5 → ℝ) → ℝ := fun x => fF640_77 x * fF640_78 x
private noncomputable def fF640_80 : (Fin 5 → ℝ) → ℝ := fun _ => (((((⟨(0 : Int), 0⟩ : QR).n : ℚ) / ((((⟨(0 : Int), 0⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def fF640_81 : (Fin 5 → ℝ) → ℝ := fun x => fF640_0 x * fF640_63 x
private noncomputable def fF640_82 : (Fin 5 → ℝ) → ℝ := fun x => fF640_80 x - fF640_81 x
private noncomputable def fF640_83 : (Fin 5 → ℝ) → ℝ := fun x => fF640_2 x * fF640_41 x
private noncomputable def fF640_84 : (Fin 5 → ℝ) → ℝ := fun x => fF640_12 x * fF640_83 x
private noncomputable def fF640_85 : (Fin 5 → ℝ) → ℝ := fun x => fF640_84 x - fF640_82 x
private noncomputable def fF640_86 : (Fin 5 → ℝ) → ℝ := fun x => fF640_12 x * fF640_82 x
private noncomputable def fF640_87 : (Fin 5 → ℝ) → ℝ := fun x => fF640_86 x + fF640_83 x
private noncomputable def fF640_88 : (Fin 5 → ℝ) → ℝ := fun x => (fF640_85 x)⁻¹
private noncomputable def fF640_89 : (Fin 5 → ℝ) → ℝ := fun x => fF640_87 x * fF640_88 x
private noncomputable def fF640_90 : (Fin 5 → ℝ) → ℝ := fun _ => valSib 1
private noncomputable def fF640_91 : (Fin 5 → ℝ) → ℝ := fun x => Real.arctan (fF640_69 x)
private noncomputable def fF640_92 : (Fin 5 → ℝ) → ℝ := fun x => fF640_90 x + fF640_91 x
private noncomputable def fF640_93 : (Fin 5 → ℝ) → ℝ := fun _ => valSib 0
private noncomputable def fF640_94 : (Fin 5 → ℝ) → ℝ := fun x => Real.arctan (fF640_79 x)
private noncomputable def fF640_95 : (Fin 5 → ℝ) → ℝ := fun x => fF640_93 x + fF640_94 x
private noncomputable def fF640_96 : (Fin 5 → ℝ) → ℝ := fun _ => valSib 1
private noncomputable def fF640_97 : (Fin 5 → ℝ) → ℝ := fun x => Real.arctan (fF640_89 x)
private noncomputable def fF640_98 : (Fin 5 → ℝ) → ℝ := fun x => fF640_96 x + fF640_97 x
private noncomputable def fF640_99 : (Fin 5 → ℝ) → ℝ := fun _ => valSib 2
private noncomputable def fF640_100 : (Fin 5 → ℝ) → ℝ := fun x => fF640_0 x - fF640_12 x
private noncomputable def fF640_101 : (Fin 5 → ℝ) → ℝ := fun x => fF640_99 x * fF640_100 x
private noncomputable def fF640_102 : (Fin 5 → ℝ) → ℝ := fun x => fF640_13 x + fF640_101 x
private noncomputable def fF640_103 : (Fin 5 → ℝ) → ℝ := fun x => fF640_1 x - fF640_12 x
private noncomputable def fF640_104 : (Fin 5 → ℝ) → ℝ := fun x => fF640_99 x * fF640_103 x
private noncomputable def fF640_105 : (Fin 5 → ℝ) → ℝ := fun x => fF640_13 x + fF640_104 x
private noncomputable def fF640_106 : (Fin 5 → ℝ) → ℝ := fun x => fF640_2 x - fF640_12 x
private noncomputable def fF640_107 : (Fin 5 → ℝ) → ℝ := fun x => fF640_99 x * fF640_106 x
private noncomputable def fF640_108 : (Fin 5 → ℝ) → ℝ := fun x => fF640_13 x + fF640_107 x
private noncomputable def fF640_109 : (Fin 5 → ℝ) → ℝ := fun x => fF640_102 x * fF640_92 x
private noncomputable def fF640_110 : (Fin 5 → ℝ) → ℝ := fun x => fF640_105 x * fF640_95 x
private noncomputable def fF640_111 : (Fin 5 → ℝ) → ℝ := fun x => fF640_108 x * fF640_98 x
private noncomputable def fF640_112 : (Fin 5 → ℝ) → ℝ := fun x => fF640_110 x + fF640_111 x
private noncomputable def fF640_113 : (Fin 5 → ℝ) → ℝ := fun x => fF640_109 x + fF640_112 x
private noncomputable def fF640_114 : (Fin 5 → ℝ) → ℝ := fun _ => valSib 6
private noncomputable def fF640_115 : (Fin 5 → ℝ) → ℝ := fun x => fF640_113 x - fF640_114 x
private theorem fold_nodesF640_raw (s0 s1 s2 s3 : QR) :
    Fold evalFunSib (nodesF640 s0 s1 s2 s3) [] = some (fF640_115 :: [fF640_114, fF640_113, fF640_112, fF640_111, fF640_110, fF640_109, fF640_108, fF640_107, fF640_106, fF640_105, fF640_104, fF640_103, fF640_102, fF640_101, fF640_100, fF640_99, fF640_98, fF640_97, fF640_96, fF640_95, fF640_94, fF640_93, fF640_92, fF640_91, fF640_90, fF640_89, fF640_88, fF640_87, fF640_86, fF640_85, fF640_84, fF640_83, fF640_82, fF640_81, fF640_80, fF640_79, fF640_78, fF640_77, fF640_76, fF640_75, fF640_74, fF640_73, fF640_72, fF640_71, fF640_70, fF640_69, fF640_68, fF640_67, fF640_66, fF640_65, fF640_64, fF640_63, fF640_62, fF640_61, fF640_60, fF640_59, fF640_58, fF640_57, fF640_56, fF640_55, fF640_54, fF640_53, fF640_52, fF640_51, fF640_50, fF640_49, fF640_48, fF640_47, fF640_46, fF640_45, fF640_44, fF640_43, fF640_42, fF640_41, fF640_40, fF640_39, fF640_38, fF640_37, fF640_36, fF640_35, fF640_34, fF640_33, fF640_32, fF640_31, fF640_30, fF640_29, fF640_28, fF640_27, fF640_26, fF640_25, fF640_24, fF640_23, fF640_22, fF640_21, fF640_20, fF640_19, fF640_18, fF640_17, fF640_16, fF640_15, fF640_14, fF640_13, fF640_12, fF640_11, fF640_10, fF640_9, fF640_8, fF640_7, fF640_6, fF640_5, fF640_4, fF640_3, fF640_2, fF640_1, fF640_0]) := by
  dsimp only [nodesF640, nodesF640Pre, nodesF640Post, mkSqrtF640, List.cons_append, List.nil_append]
  refine fold_step_sib (f := fF640_0) rfl ?_; refine fold_step_sib (f := fF640_1) rfl ?_; refine fold_step_sib (f := fF640_2) rfl ?_; refine fold_step_sib (f := fF640_3) rfl ?_; refine fold_step_sib (f := fF640_4) rfl ?_
  refine fold_step_sib (f := fF640_5) rfl ?_; refine fold_step_sib (f := fF640_6) rfl ?_; refine fold_step_sib (f := fF640_7) rfl ?_; refine fold_step_sib (f := fF640_8) rfl ?_; refine fold_step_sib (f := fF640_9) rfl ?_
  refine fold_step_sib (f := fF640_10) rfl ?_; refine fold_step_sib (f := fF640_11) rfl ?_; refine fold_step_sib (f := fF640_12) rfl ?_; refine fold_step_sib (f := fF640_13) rfl ?_; refine fold_step_sib (f := fF640_14) rfl ?_
  refine fold_step_sib (f := fF640_15) rfl ?_; refine fold_step_sib (f := fF640_16) rfl ?_; refine fold_step_sib (f := fF640_17) rfl ?_; refine fold_step_sib (f := fF640_18) rfl ?_; refine fold_step_sib (f := fF640_19) rfl ?_
  refine fold_step_sib (f := fF640_20) rfl ?_; refine fold_step_sib (f := fF640_21) rfl ?_; refine fold_step_sib (f := fF640_22) rfl ?_; refine fold_step_sib (f := fF640_23) rfl ?_; refine fold_step_sib (f := fF640_24) rfl ?_
  refine fold_step_sib (f := fF640_25) rfl ?_; refine fold_step_sib (f := fF640_26) rfl ?_; refine fold_step_sib (f := fF640_27) rfl ?_; refine fold_step_sib (f := fF640_28) rfl ?_; refine fold_step_sib (f := fF640_29) rfl ?_
  refine fold_step_sib (f := fF640_30) rfl ?_; refine fold_step_sib (f := fF640_31) rfl ?_; refine fold_step_sib (f := fF640_32) rfl ?_; refine fold_step_sib (f := fF640_33) rfl ?_; refine fold_step_sib (f := fF640_34) rfl ?_
  refine fold_step_sib (f := fF640_35) rfl ?_; refine fold_step_sib (f := fF640_36) rfl ?_; refine fold_step_sib (f := fF640_37) rfl ?_; refine fold_step_sib (f := fF640_38) rfl ?_; refine fold_step_sib (f := fF640_39) rfl ?_
  refine fold_step_sib (f := fF640_40) rfl ?_; refine fold_step_sib (f := fF640_41) rfl ?_; refine fold_step_sib (f := fF640_42) rfl ?_; refine fold_step_sib (f := fF640_43) rfl ?_; refine fold_step_sib (f := fF640_44) rfl ?_
  refine fold_step_sib (f := fF640_45) rfl ?_; refine fold_step_sib (f := fF640_46) rfl ?_; refine fold_step_sib (f := fF640_47) rfl ?_; refine fold_step_sib (f := fF640_48) rfl ?_; refine fold_step_sib (f := fF640_49) rfl ?_
  refine fold_step_sib (f := fF640_50) rfl ?_; refine fold_step_sib (f := fF640_51) rfl ?_; refine fold_step_sib (f := fF640_52) rfl ?_; refine fold_step_sib (f := fF640_53) rfl ?_; refine fold_step_sib (f := fF640_54) rfl ?_
  refine fold_step_sib (f := fF640_55) rfl ?_; refine fold_step_sib (f := fF640_56) rfl ?_; refine fold_step_sib (f := fF640_57) rfl ?_; refine fold_step_sib (f := fF640_58) rfl ?_; refine fold_step_sib (f := fF640_59) rfl ?_
  refine fold_step_sib (f := fF640_60) rfl ?_; refine fold_step_sib (f := fF640_61) rfl ?_; refine fold_step_sib (f := fF640_62) rfl ?_; refine fold_step_sib (f := fF640_63) rfl ?_; refine fold_step_sib (f := fF640_64) rfl ?_
  refine fold_step_sib (f := fF640_65) rfl ?_; refine fold_step_sib (f := fF640_66) rfl ?_; refine fold_step_sib (f := fF640_67) rfl ?_; refine fold_step_sib (f := fF640_68) rfl ?_; refine fold_step_sib (f := fF640_69) rfl ?_
  refine fold_step_sib (f := fF640_70) rfl ?_; refine fold_step_sib (f := fF640_71) rfl ?_; refine fold_step_sib (f := fF640_72) rfl ?_; refine fold_step_sib (f := fF640_73) rfl ?_; refine fold_step_sib (f := fF640_74) rfl ?_
  refine fold_step_sib (f := fF640_75) rfl ?_; refine fold_step_sib (f := fF640_76) rfl ?_; refine fold_step_sib (f := fF640_77) rfl ?_; refine fold_step_sib (f := fF640_78) rfl ?_; refine fold_step_sib (f := fF640_79) rfl ?_
  refine fold_step_sib (f := fF640_80) rfl ?_; refine fold_step_sib (f := fF640_81) rfl ?_; refine fold_step_sib (f := fF640_82) rfl ?_; refine fold_step_sib (f := fF640_83) rfl ?_; refine fold_step_sib (f := fF640_84) rfl ?_
  refine fold_step_sib (f := fF640_85) rfl ?_; refine fold_step_sib (f := fF640_86) rfl ?_; refine fold_step_sib (f := fF640_87) rfl ?_; refine fold_step_sib (f := fF640_88) rfl ?_; refine fold_step_sib (f := fF640_89) rfl ?_
  refine fold_step_sib (f := fF640_90) rfl ?_; refine fold_step_sib (f := fF640_91) rfl ?_; refine fold_step_sib (f := fF640_92) rfl ?_; refine fold_step_sib (f := fF640_93) rfl ?_; refine fold_step_sib (f := fF640_94) rfl ?_
  refine fold_step_sib (f := fF640_95) rfl ?_; refine fold_step_sib (f := fF640_96) rfl ?_; refine fold_step_sib (f := fF640_97) rfl ?_; refine fold_step_sib (f := fF640_98) rfl ?_; refine fold_step_sib (f := fF640_99) rfl ?_
  refine fold_step_sib (f := fF640_100) rfl ?_; refine fold_step_sib (f := fF640_101) rfl ?_; refine fold_step_sib (f := fF640_102) rfl ?_; refine fold_step_sib (f := fF640_103) rfl ?_; refine fold_step_sib (f := fF640_104) rfl ?_
  refine fold_step_sib (f := fF640_105) rfl ?_; refine fold_step_sib (f := fF640_106) rfl ?_; refine fold_step_sib (f := fF640_107) rfl ?_; refine fold_step_sib (f := fF640_108) rfl ?_; refine fold_step_sib (f := fF640_109) rfl ?_
  refine fold_step_sib (f := fF640_110) rfl ?_; refine fold_step_sib (f := fF640_111) rfl ?_; refine fold_step_sib (f := fF640_112) rfl ?_; refine fold_step_sib (f := fF640_113) rfl ?_; refine fold_step_sib (f := fF640_114) rfl ?_
  refine fold_step_sib (f := fF640_115) rfl ?_
  rfl
private theorem fF640_115_eq : fF640_115 = targetF640 := by
  funext x
  simp only [fF640_115, fF640_114, fF640_113, fF640_112, fF640_111, fF640_110, fF640_109, fF640_108, fF640_107, fF640_106, fF640_105, fF640_104, fF640_103, fF640_102, fF640_101, fF640_100, fF640_99, fF640_98, fF640_97, fF640_96, fF640_95, fF640_94, fF640_93, fF640_92, fF640_91, fF640_90, fF640_89, fF640_88, fF640_87, fF640_86, fF640_85, fF640_84, fF640_83, fF640_82, fF640_81, fF640_80, fF640_79, fF640_78, fF640_77, fF640_76, fF640_75, fF640_74, fF640_73, fF640_72, fF640_71, fF640_70, fF640_69, fF640_68, fF640_67, fF640_66, fF640_65, fF640_64, fF640_63, fF640_62, fF640_61, fF640_60, fF640_59, fF640_58, fF640_57, fF640_56, fF640_55, fF640_54, fF640_53, fF640_52, fF640_51, fF640_50, fF640_49, fF640_48, fF640_47, fF640_46, fF640_45, fF640_44, fF640_43, fF640_42, fF640_41, fF640_40, fF640_39, fF640_38, fF640_37, fF640_36, fF640_35, fF640_34, fF640_33, fF640_32, fF640_31, fF640_30, fF640_29, fF640_28, fF640_27, fF640_26, fF640_25, fF640_24, fF640_23, fF640_22, fF640_21, fF640_20, fF640_19, fF640_18, fF640_17, fF640_16, fF640_15, fF640_14, fF640_13, fF640_12, fF640_11, fF640_10, fF640_9, fF640_8, fF640_7, fF640_6, fF640_5, fF640_4, fF640_3, fF640_2, fF640_1, fF640_0, targetF640, valSib,
    show (⟨0, by omega⟩ : Fin 5) = 0 from rfl, show (⟨1, by omega⟩ : Fin 5) = 1 from rfl,
    show (⟨2, by omega⟩ : Fin 5) = 2 from rfl, show (⟨3, by omega⟩ : Fin 5) = 3 from rfl,
    show (⟨4, by omega⟩ : Fin 5) = 4 from rfl]
  norm_num
theorem fold_nodesF640 (s0 s1 s2 s3 : QR) :
    ∃ fs, Fold evalFunSib (nodesF640 s0 s1 s2 s3) [] = some (targetF640 :: fs) := by
  rw [← fF640_115_eq]; exact ⟨_, fold_nodesF640_raw s0 s1 s2 s3⟩

theorem leafF640 (lo hi cq wq : Fin 5 → QR) (s0 s1 s2 s3 : QR)
    (hok : boxOkBN lo hi cq wq = true)
    (hpack : pCheckFuseSymK2 lit7P829
      (wp829 ⟨lo, hi, cq, wq, nodesF640 s0 s1 s2 s3⟩)
      ⟨lo, hi, cq, wq, nodesF640 s0 s1 s2 s3⟩ = true) :
    ∀ x, (BoxN.mk lo hi).mem x → 0 < targetF640 x :=
  leafSib_of_packed lo hi cq wq (nodesF640 s0 s1 s2 s3)
    (nodesF640_preSib s0 s1 s2 s3) (fold_nodesF640 s0 s1 s2 s3) hok hpack

/-! ## 3. Combined `6404645741` tree predicate `ok640` (Branch S ∨ Branch F inside `boxF640`) -/

def ok640 (x : Fin 5 → ℝ) : Prop :=
  0 < targetMainSib .s640 x ∨ (boxF640.mem x ∧ 0 < targetF640 x)

theorem leaf640S (lo hi cq wq : Fin 5 → QR) (s0 s1 s2 s3 s4 s5 s6 s7 : QR)
    (hok : boxOkBN lo hi cq wq = true)
    (hpack : pCheckFuseSymK2 lit7P829
      (wp829 ⟨lo, hi, cq, wq, nodesSibS .s640 s0 s1 s2 s3 s4 s5 s6 s7⟩)
      ⟨lo, hi, cq, wq, nodesSibS .s640 s0 s1 s2 s3 s4 s5 s6 s7⟩ = true) :
    ∀ x, (BoxN.mk lo hi).mem x → ok640 x :=
  fun x hx => Or.inl (leafMainSib .s640 lo hi cq wq s0 s1 s2 s3 s4 s5 s6 s7 hok hpack x hx)

theorem leaf640F (lo hi cq wq : Fin 5 → QR) (s0 s1 s2 s3 : QR)
    (hsub : boxSubB (BoxN.mk lo hi) boxF640 = true)
    (hok : boxOkBN lo hi cq wq = true)
    (hpack : pCheckFuseSymK2 lit7P829
      (wp829 ⟨lo, hi, cq, wq, nodesF640 s0 s1 s2 s3⟩)
      ⟨lo, hi, cq, wq, nodesF640 s0 s1 s2 s3⟩ = true) :
    ∀ x, (BoxN.mk lo hi).mem x → ok640 x :=
  fun x hx => Or.inr ⟨boxSubB_sound hsub x hx, leafF640 lo hi cq wq s0 s1 s2 s3 hok hpack x hx⟩

#print axioms nodesSibS_preSib
#print axioms fold_nodesSibS
#print axioms leafMainSib
#print axioms nodesF640_preSib
#print axioms fold_nodesF640
#print axioms leafF640
#print axioms leaf640S
#print axioms leaf640F

end LP829Family
end NLI6
end Kepler.Text.TaylorSecond
