/-
Kepler.Text.TaylorSecond.NLI6.IxpotpaE1.G3AlignM1 — lane `ixpotpa-e1-close-w1` (2026-12-08).
Shared 106+2-node Mobius-shifted 3D CSE DAG template for `g3Fun 1 y1 a b - cTgt`,
leaf-independent `preG3` proof, and exact `evalFunG3` alignment.
Generated whole-file by `emit_align.py`. Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.IxpotpaE1.G3Lit7

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace IxpotpaE1

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero QR.toQ)

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def nodesPreM1 : List (NNode 3) := [
  ⟨1, 0, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨1, 1, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨1, 2, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 0, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 1, 1, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 2, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 3, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 3, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 4, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 3, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 4, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 5, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨0, 0, 0, ⟨(2 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨2, 6, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨2, 13, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 12, 14, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨2, 9, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨2, 16, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨3, 15, 17, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 12, 18, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 6, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨3, 19, 20, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩
]
def mkSqrtNodeM1 (s0 s1 s2 s3 : QR) : NNode 3 := ⟨6, 21, 0, s0, s1, s2, s3, 0, 0, dZeroJet 3⟩
def nodesPostM1 : List (NNode 3) := [
  ⟨5, 22, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 12, 22, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨2, 4, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨3, 25, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨2, 5, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨3, 27, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨2, 3, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨3, 29, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 0, 26, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 1, 28, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 2, 30, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨3, 24, 31, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨2, 24, 31, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨5, 35, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 34, 36, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨11, 37, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨3, 24, 32, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨2, 24, 32, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨5, 40, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 39, 41, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨11, 42, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨3, 24, 33, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨2, 24, 33, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨5, 45, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 44, 46, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨11, 47, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨0, 0, 0, ⟨(4 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨7, 5, 0, dZero, dZero, dZero, dZero, 0, 0, litSqrt8⟩,
  ⟨4, 50, 22, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 49, 26, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨3, 8, 52, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨3, 53, 51, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨2, 53, 51, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨5, 55, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 54, 56, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨11, 57, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨7, 0, 0, dZero, dZero, dZero, dZero, 0, 0, litInvSqrt8⟩,
  ⟨4, 59, 23, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 49, 28, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨3, 7, 61, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 62, 60, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨11, 63, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 49, 30, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨3, 6, 65, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 66, 60, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨11, 67, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨0, 0, 0, ⟨(1 : Int), 11⟩, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 69, 22, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨2, 38, 43, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨2, 71, 48, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨2, 58, 64, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨2, 73, 68, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨7, 3, 0, dZero, dZero, dZero, dZero, 0, 0, litShiftC⟩,
  ⟨7, 1, 0, dZero, dZero, dZero, dZero, 0, 0, litC1⟩,
  ⟨4, 12, 72, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨2, 77, 74, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 76, 78, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨3, 75, 79, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨0, 0, 0, ⟨(63 : Int), 12⟩, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨0, 0, 0, ⟨(25 : Int), 12⟩, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 82, 1, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨3, 81, 83, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 82, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨3, 81, 85, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 84, 43, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 86, 48, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨2, 87, 88, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨2, 84, 86, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 82, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨3, 81, 91, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 92, 38, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨2, 93, 89, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨2, 92, 90, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨7, 2, 0, dZero, dZero, dZero, dZero, 0, 0, litC2⟩,
  ⟨4, 96, 94, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨7, 4, 0, dZero, dZero, dZero, dZero, 0, 0, litTwoMm2⟩,
  ⟨4, 98, 95, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨2, 97, 99, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨0, 0, 0, ⟨(1 : Int), 124⟩, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 101, 38, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨2, 70, 80, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨2, 103, 100, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨3, 104, 102, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩
]
def nodesM1 (s0 s1 s2 s3 cTgt : QR) : List (NNode 3) :=
  nodesPreM1 ++ [mkSqrtNodeM1 s0 s1 s2 s3] ++ nodesPostM1 ++
    [⟨0, 0, 0, cTgt, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
     ⟨3, 105, 106, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩]
private theorem preM1_preG3 : nodesPreM1.all preG3 = true := by decide +kernel
private theorem postM1_preG3 : nodesPostM1.all preG3 = true := by decide +kernel
private theorem sqrtM1_preG3 (s0 s1 s2 s3 : QR) : preG3 (mkSqrtNodeM1 s0 s1 s2 s3) = true := rfl
private theorem tgtM1_preG3 (cTgt : QR) : preG3 ⟨0, 0, 0, cTgt, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩ = true := rfl
private theorem subM1_preG3 : preG3 ⟨3, 105, 106, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩ = true := rfl
theorem nodesM1_preG3 (s0 s1 s2 s3 cTgt : QR) : (nodesM1 s0 s1 s2 s3 cTgt).all preG3 = true := by
  simp only [nodesM1, List.all_append, List.all_cons, List.all_nil,
    preM1_preG3, postM1_preG3, sqrtM1_preG3, tgtM1_preG3, subM1_preG3, Bool.and_true]

private noncomputable def fM1_0 : (Fin 3 → ℝ) → ℝ := fun x => x ⟨0, by omega⟩
private noncomputable def fM1_1 : (Fin 3 → ℝ) → ℝ := fun x => x ⟨1, by omega⟩
private noncomputable def fM1_2 : (Fin 3 → ℝ) → ℝ := fun x => x ⟨2, by omega⟩
private noncomputable def fM1_3 : (Fin 3 → ℝ) → ℝ := fun x => fM1_0 x * fM1_0 x
private noncomputable def fM1_4 : (Fin 3 → ℝ) → ℝ := fun x => fM1_1 x * fM1_1 x
private noncomputable def fM1_5 : (Fin 3 → ℝ) → ℝ := fun x => fM1_2 x * fM1_2 x
private noncomputable def fM1_6 : (Fin 3 → ℝ) → ℝ := fun x => fM1_3 x * fM1_4 x
private noncomputable def fM1_7 : (Fin 3 → ℝ) → ℝ := fun x => fM1_3 x * fM1_5 x
private noncomputable def fM1_8 : (Fin 3 → ℝ) → ℝ := fun x => fM1_4 x * fM1_5 x
private noncomputable def fM1_9 : (Fin 3 → ℝ) → ℝ := fun x => fM1_3 x * fM1_3 x
private noncomputable def fM1_10 : (Fin 3 → ℝ) → ℝ := fun x => fM1_4 x * fM1_4 x
private noncomputable def fM1_11 : (Fin 3 → ℝ) → ℝ := fun x => fM1_5 x * fM1_5 x
private noncomputable def fM1_12 : (Fin 3 → ℝ) → ℝ := fun _ => (((((⟨(2 : Int), 0⟩ : QR).n : ℚ) / ((((⟨(2 : Int), 0⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def fM1_13 : (Fin 3 → ℝ) → ℝ := fun x => fM1_6 x + fM1_7 x
private noncomputable def fM1_14 : (Fin 3 → ℝ) → ℝ := fun x => fM1_13 x + fM1_8 x
private noncomputable def fM1_15 : (Fin 3 → ℝ) → ℝ := fun x => fM1_12 x * fM1_14 x
private noncomputable def fM1_16 : (Fin 3 → ℝ) → ℝ := fun x => fM1_9 x + fM1_10 x
private noncomputable def fM1_17 : (Fin 3 → ℝ) → ℝ := fun x => fM1_16 x + fM1_11 x
private noncomputable def fM1_18 : (Fin 3 → ℝ) → ℝ := fun x => fM1_15 x - fM1_17 x
private noncomputable def fM1_19 : (Fin 3 → ℝ) → ℝ := fun x => fM1_12 x * fM1_18 x
private noncomputable def fM1_20 : (Fin 3 → ℝ) → ℝ := fun x => fM1_6 x * fM1_5 x
private noncomputable def fM1_21 : (Fin 3 → ℝ) → ℝ := fun x => fM1_19 x - fM1_20 x
private noncomputable def fM1_22 : (Fin 3 → ℝ) → ℝ := fun x => Real.sqrt (fM1_21 x)
private noncomputable def fM1_23 : (Fin 3 → ℝ) → ℝ := fun x => (fM1_22 x)⁻¹
private noncomputable def fM1_24 : (Fin 3 → ℝ) → ℝ := fun x => fM1_12 x * fM1_22 x
private noncomputable def fM1_25 : (Fin 3 → ℝ) → ℝ := fun x => fM1_4 x + fM1_5 x
private noncomputable def fM1_26 : (Fin 3 → ℝ) → ℝ := fun x => fM1_25 x - fM1_3 x
private noncomputable def fM1_27 : (Fin 3 → ℝ) → ℝ := fun x => fM1_5 x + fM1_3 x
private noncomputable def fM1_28 : (Fin 3 → ℝ) → ℝ := fun x => fM1_27 x - fM1_4 x
private noncomputable def fM1_29 : (Fin 3 → ℝ) → ℝ := fun x => fM1_3 x + fM1_4 x
private noncomputable def fM1_30 : (Fin 3 → ℝ) → ℝ := fun x => fM1_29 x - fM1_5 x
private noncomputable def fM1_31 : (Fin 3 → ℝ) → ℝ := fun x => fM1_0 x * fM1_26 x
private noncomputable def fM1_32 : (Fin 3 → ℝ) → ℝ := fun x => fM1_1 x * fM1_28 x
private noncomputable def fM1_33 : (Fin 3 → ℝ) → ℝ := fun x => fM1_2 x * fM1_30 x
private noncomputable def fM1_34 : (Fin 3 → ℝ) → ℝ := fun x => fM1_24 x - fM1_31 x
private noncomputable def fM1_35 : (Fin 3 → ℝ) → ℝ := fun x => fM1_24 x + fM1_31 x
private noncomputable def fM1_36 : (Fin 3 → ℝ) → ℝ := fun x => (fM1_35 x)⁻¹
private noncomputable def fM1_37 : (Fin 3 → ℝ) → ℝ := fun x => fM1_34 x * fM1_36 x
private noncomputable def fM1_38 : (Fin 3 → ℝ) → ℝ := fun x => Real.arctan (fM1_37 x)
private noncomputable def fM1_39 : (Fin 3 → ℝ) → ℝ := fun x => fM1_24 x - fM1_32 x
private noncomputable def fM1_40 : (Fin 3 → ℝ) → ℝ := fun x => fM1_24 x + fM1_32 x
private noncomputable def fM1_41 : (Fin 3 → ℝ) → ℝ := fun x => (fM1_40 x)⁻¹
private noncomputable def fM1_42 : (Fin 3 → ℝ) → ℝ := fun x => fM1_39 x * fM1_41 x
private noncomputable def fM1_43 : (Fin 3 → ℝ) → ℝ := fun x => Real.arctan (fM1_42 x)
private noncomputable def fM1_44 : (Fin 3 → ℝ) → ℝ := fun x => fM1_24 x - fM1_33 x
private noncomputable def fM1_45 : (Fin 3 → ℝ) → ℝ := fun x => fM1_24 x + fM1_33 x
private noncomputable def fM1_46 : (Fin 3 → ℝ) → ℝ := fun x => (fM1_45 x)⁻¹
private noncomputable def fM1_47 : (Fin 3 → ℝ) → ℝ := fun x => fM1_44 x * fM1_46 x
private noncomputable def fM1_48 : (Fin 3 → ℝ) → ℝ := fun x => Real.arctan (fM1_47 x)
private noncomputable def fM1_49 : (Fin 3 → ℝ) → ℝ := fun _ => (((((⟨(4 : Int), 0⟩ : QR).n : ℚ) / ((((⟨(4 : Int), 0⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def fM1_50 : (Fin 3 → ℝ) → ℝ := fun _ => g3LitVal 5
private noncomputable def fM1_51 : (Fin 3 → ℝ) → ℝ := fun x => fM1_50 x * fM1_22 x
private noncomputable def fM1_52 : (Fin 3 → ℝ) → ℝ := fun x => fM1_49 x * fM1_26 x
private noncomputable def fM1_53 : (Fin 3 → ℝ) → ℝ := fun x => fM1_8 x - fM1_52 x
private noncomputable def fM1_54 : (Fin 3 → ℝ) → ℝ := fun x => fM1_53 x - fM1_51 x
private noncomputable def fM1_55 : (Fin 3 → ℝ) → ℝ := fun x => fM1_53 x + fM1_51 x
private noncomputable def fM1_56 : (Fin 3 → ℝ) → ℝ := fun x => (fM1_55 x)⁻¹
private noncomputable def fM1_57 : (Fin 3 → ℝ) → ℝ := fun x => fM1_54 x * fM1_56 x
private noncomputable def fM1_58 : (Fin 3 → ℝ) → ℝ := fun x => Real.arctan (fM1_57 x)
private noncomputable def fM1_59 : (Fin 3 → ℝ) → ℝ := fun _ => g3LitVal 0
private noncomputable def fM1_60 : (Fin 3 → ℝ) → ℝ := fun x => fM1_59 x * fM1_23 x
private noncomputable def fM1_61 : (Fin 3 → ℝ) → ℝ := fun x => fM1_49 x * fM1_28 x
private noncomputable def fM1_62 : (Fin 3 → ℝ) → ℝ := fun x => fM1_7 x - fM1_61 x
private noncomputable def fM1_63 : (Fin 3 → ℝ) → ℝ := fun x => fM1_62 x * fM1_60 x
private noncomputable def fM1_64 : (Fin 3 → ℝ) → ℝ := fun x => Real.arctan (fM1_63 x)
private noncomputable def fM1_65 : (Fin 3 → ℝ) → ℝ := fun x => fM1_49 x * fM1_30 x
private noncomputable def fM1_66 : (Fin 3 → ℝ) → ℝ := fun x => fM1_6 x - fM1_65 x
private noncomputable def fM1_67 : (Fin 3 → ℝ) → ℝ := fun x => fM1_66 x * fM1_60 x
private noncomputable def fM1_68 : (Fin 3 → ℝ) → ℝ := fun x => Real.arctan (fM1_67 x)
private noncomputable def fM1_69 : (Fin 3 → ℝ) → ℝ := fun _ => (((((⟨(1 : Int), 11⟩ : QR).n : ℚ) / ((((⟨(1 : Int), 11⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def fM1_70 : (Fin 3 → ℝ) → ℝ := fun x => fM1_69 x * fM1_22 x
private noncomputable def fM1_71 : (Fin 3 → ℝ) → ℝ := fun x => fM1_38 x + fM1_43 x
private noncomputable def fM1_72 : (Fin 3 → ℝ) → ℝ := fun x => fM1_71 x + fM1_48 x
private noncomputable def fM1_73 : (Fin 3 → ℝ) → ℝ := fun x => fM1_58 x + fM1_64 x
private noncomputable def fM1_74 : (Fin 3 → ℝ) → ℝ := fun x => fM1_73 x + fM1_68 x
private noncomputable def fM1_75 : (Fin 3 → ℝ) → ℝ := fun _ => g3LitVal 3
private noncomputable def fM1_76 : (Fin 3 → ℝ) → ℝ := fun _ => g3LitVal 1
private noncomputable def fM1_77 : (Fin 3 → ℝ) → ℝ := fun x => fM1_12 x * fM1_72 x
private noncomputable def fM1_78 : (Fin 3 → ℝ) → ℝ := fun x => fM1_77 x + fM1_74 x
private noncomputable def fM1_79 : (Fin 3 → ℝ) → ℝ := fun x => fM1_76 x * fM1_78 x
private noncomputable def fM1_80 : (Fin 3 → ℝ) → ℝ := fun x => fM1_75 x - fM1_79 x
private noncomputable def fM1_81 : (Fin 3 → ℝ) → ℝ := fun _ => (((((⟨(63 : Int), 12⟩ : QR).n : ℚ) / ((((⟨(63 : Int), 12⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def fM1_82 : (Fin 3 → ℝ) → ℝ := fun _ => (((((⟨(25 : Int), 12⟩ : QR).n : ℚ) / ((((⟨(25 : Int), 12⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def fM1_83 : (Fin 3 → ℝ) → ℝ := fun x => fM1_82 x * fM1_1 x
private noncomputable def fM1_84 : (Fin 3 → ℝ) → ℝ := fun x => fM1_81 x - fM1_83 x
private noncomputable def fM1_85 : (Fin 3 → ℝ) → ℝ := fun x => fM1_82 x * fM1_2 x
private noncomputable def fM1_86 : (Fin 3 → ℝ) → ℝ := fun x => fM1_81 x - fM1_85 x
private noncomputable def fM1_87 : (Fin 3 → ℝ) → ℝ := fun x => fM1_84 x * fM1_43 x
private noncomputable def fM1_88 : (Fin 3 → ℝ) → ℝ := fun x => fM1_86 x * fM1_48 x
private noncomputable def fM1_89 : (Fin 3 → ℝ) → ℝ := fun x => fM1_87 x + fM1_88 x
private noncomputable def fM1_90 : (Fin 3 → ℝ) → ℝ := fun x => fM1_84 x + fM1_86 x
private noncomputable def fM1_91 : (Fin 3 → ℝ) → ℝ := fun x => fM1_82 x * fM1_0 x
private noncomputable def fM1_92 : (Fin 3 → ℝ) → ℝ := fun x => fM1_81 x - fM1_91 x
private noncomputable def fM1_93 : (Fin 3 → ℝ) → ℝ := fun x => fM1_92 x * fM1_38 x
private noncomputable def fM1_94 : (Fin 3 → ℝ) → ℝ := fun x => fM1_93 x + fM1_89 x
private noncomputable def fM1_95 : (Fin 3 → ℝ) → ℝ := fun x => fM1_92 x + fM1_90 x
private noncomputable def fM1_96 : (Fin 3 → ℝ) → ℝ := fun _ => g3LitVal 2
private noncomputable def fM1_97 : (Fin 3 → ℝ) → ℝ := fun x => fM1_96 x * fM1_94 x
private noncomputable def fM1_98 : (Fin 3 → ℝ) → ℝ := fun _ => g3LitVal 4
private noncomputable def fM1_99 : (Fin 3 → ℝ) → ℝ := fun x => fM1_98 x * fM1_95 x
private noncomputable def fM1_100 : (Fin 3 → ℝ) → ℝ := fun x => fM1_97 x + fM1_99 x
private noncomputable def fM1_101 : (Fin 3 → ℝ) → ℝ := fun _ => (((((⟨(1 : Int), 124⟩ : QR).n : ℚ) / ((((⟨(1 : Int), 124⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def fM1_102 : (Fin 3 → ℝ) → ℝ := fun x => fM1_101 x * fM1_38 x
private noncomputable def fM1_103 : (Fin 3 → ℝ) → ℝ := fun x => fM1_70 x + fM1_80 x
private noncomputable def fM1_104 : (Fin 3 → ℝ) → ℝ := fun x => fM1_103 x + fM1_100 x
private noncomputable def fM1_105 : (Fin 3 → ℝ) → ℝ := fun x => fM1_104 x - fM1_102 x
private noncomputable def fM1_tgt (cTgt : QR) : (Fin 3 → ℝ) → ℝ := fun _ => (((cTgt.n : ℚ) / (((cTgt.d + 1 : Nat)) : ℚ)) : ℝ)
private noncomputable def fM1_root (cTgt : QR) : (Fin 3 → ℝ) → ℝ := fun x => fM1_105 x - fM1_tgt cTgt x
private theorem fold_step {acc : List ((Fin 3 → ℝ) → ℝ)} {nd : NNode 3} {rest : List (NNode 3)} {f : (Fin 3 → ℝ) → ℝ} {out : Option (List ((Fin 3 → ℝ) → ℝ))} (h1 : evalFunG3 acc nd = some f) (h2 : Fold evalFunG3 rest (f :: acc) = out) : Fold evalFunG3 (nd :: rest) acc = out := by simp only [Fold, h1, h2]
private theorem fold_nodesM1_raw (s0 s1 s2 s3 cTgt : QR) : Fold evalFunG3 (nodesM1 s0 s1 s2 s3 cTgt) [] = some (fM1_root cTgt :: fM1_tgt cTgt :: [fM1_105, fM1_104, fM1_103, fM1_102, fM1_101, fM1_100, fM1_99, fM1_98, fM1_97, fM1_96, fM1_95, fM1_94, fM1_93, fM1_92, fM1_91, fM1_90, fM1_89, fM1_88, fM1_87, fM1_86, fM1_85, fM1_84, fM1_83, fM1_82, fM1_81, fM1_80, fM1_79, fM1_78, fM1_77, fM1_76, fM1_75, fM1_74, fM1_73, fM1_72, fM1_71, fM1_70, fM1_69, fM1_68, fM1_67, fM1_66, fM1_65, fM1_64, fM1_63, fM1_62, fM1_61, fM1_60, fM1_59, fM1_58, fM1_57, fM1_56, fM1_55, fM1_54, fM1_53, fM1_52, fM1_51, fM1_50, fM1_49, fM1_48, fM1_47, fM1_46, fM1_45, fM1_44, fM1_43, fM1_42, fM1_41, fM1_40, fM1_39, fM1_38, fM1_37, fM1_36, fM1_35, fM1_34, fM1_33, fM1_32, fM1_31, fM1_30, fM1_29, fM1_28, fM1_27, fM1_26, fM1_25, fM1_24, fM1_23, fM1_22, fM1_21, fM1_20, fM1_19, fM1_18, fM1_17, fM1_16, fM1_15, fM1_14, fM1_13, fM1_12, fM1_11, fM1_10, fM1_9, fM1_8, fM1_7, fM1_6, fM1_5, fM1_4, fM1_3, fM1_2, fM1_1, fM1_0]) := by
  dsimp only [nodesM1, nodesPreM1, nodesPostM1, mkSqrtNodeM1, List.cons_append, List.nil_append]
  refine fold_step (f := fM1_0) rfl ?_; refine fold_step (f := fM1_1) rfl ?_; refine fold_step (f := fM1_2) rfl ?_; refine fold_step (f := fM1_3) rfl ?_; refine fold_step (f := fM1_4) rfl ?_
  refine fold_step (f := fM1_5) rfl ?_; refine fold_step (f := fM1_6) rfl ?_; refine fold_step (f := fM1_7) rfl ?_; refine fold_step (f := fM1_8) rfl ?_; refine fold_step (f := fM1_9) rfl ?_
  refine fold_step (f := fM1_10) rfl ?_; refine fold_step (f := fM1_11) rfl ?_; refine fold_step (f := fM1_12) rfl ?_; refine fold_step (f := fM1_13) rfl ?_; refine fold_step (f := fM1_14) rfl ?_
  refine fold_step (f := fM1_15) rfl ?_; refine fold_step (f := fM1_16) rfl ?_; refine fold_step (f := fM1_17) rfl ?_; refine fold_step (f := fM1_18) rfl ?_; refine fold_step (f := fM1_19) rfl ?_
  refine fold_step (f := fM1_20) rfl ?_; refine fold_step (f := fM1_21) rfl ?_; refine fold_step (f := fM1_22) rfl ?_; refine fold_step (f := fM1_23) rfl ?_; refine fold_step (f := fM1_24) rfl ?_
  refine fold_step (f := fM1_25) rfl ?_; refine fold_step (f := fM1_26) rfl ?_; refine fold_step (f := fM1_27) rfl ?_; refine fold_step (f := fM1_28) rfl ?_; refine fold_step (f := fM1_29) rfl ?_
  refine fold_step (f := fM1_30) rfl ?_; refine fold_step (f := fM1_31) rfl ?_; refine fold_step (f := fM1_32) rfl ?_; refine fold_step (f := fM1_33) rfl ?_; refine fold_step (f := fM1_34) rfl ?_
  refine fold_step (f := fM1_35) rfl ?_; refine fold_step (f := fM1_36) rfl ?_; refine fold_step (f := fM1_37) rfl ?_; refine fold_step (f := fM1_38) rfl ?_; refine fold_step (f := fM1_39) rfl ?_
  refine fold_step (f := fM1_40) rfl ?_; refine fold_step (f := fM1_41) rfl ?_; refine fold_step (f := fM1_42) rfl ?_; refine fold_step (f := fM1_43) rfl ?_; refine fold_step (f := fM1_44) rfl ?_
  refine fold_step (f := fM1_45) rfl ?_; refine fold_step (f := fM1_46) rfl ?_; refine fold_step (f := fM1_47) rfl ?_; refine fold_step (f := fM1_48) rfl ?_; refine fold_step (f := fM1_49) rfl ?_
  refine fold_step (f := fM1_50) rfl ?_; refine fold_step (f := fM1_51) rfl ?_; refine fold_step (f := fM1_52) rfl ?_; refine fold_step (f := fM1_53) rfl ?_; refine fold_step (f := fM1_54) rfl ?_
  refine fold_step (f := fM1_55) rfl ?_; refine fold_step (f := fM1_56) rfl ?_; refine fold_step (f := fM1_57) rfl ?_; refine fold_step (f := fM1_58) rfl ?_; refine fold_step (f := fM1_59) rfl ?_
  refine fold_step (f := fM1_60) rfl ?_; refine fold_step (f := fM1_61) rfl ?_; refine fold_step (f := fM1_62) rfl ?_; refine fold_step (f := fM1_63) rfl ?_; refine fold_step (f := fM1_64) rfl ?_
  refine fold_step (f := fM1_65) rfl ?_; refine fold_step (f := fM1_66) rfl ?_; refine fold_step (f := fM1_67) rfl ?_; refine fold_step (f := fM1_68) rfl ?_; refine fold_step (f := fM1_69) rfl ?_
  refine fold_step (f := fM1_70) rfl ?_; refine fold_step (f := fM1_71) rfl ?_; refine fold_step (f := fM1_72) rfl ?_; refine fold_step (f := fM1_73) rfl ?_; refine fold_step (f := fM1_74) rfl ?_
  refine fold_step (f := fM1_75) rfl ?_; refine fold_step (f := fM1_76) rfl ?_; refine fold_step (f := fM1_77) rfl ?_; refine fold_step (f := fM1_78) rfl ?_; refine fold_step (f := fM1_79) rfl ?_
  refine fold_step (f := fM1_80) rfl ?_; refine fold_step (f := fM1_81) rfl ?_; refine fold_step (f := fM1_82) rfl ?_; refine fold_step (f := fM1_83) rfl ?_; refine fold_step (f := fM1_84) rfl ?_
  refine fold_step (f := fM1_85) rfl ?_; refine fold_step (f := fM1_86) rfl ?_; refine fold_step (f := fM1_87) rfl ?_; refine fold_step (f := fM1_88) rfl ?_; refine fold_step (f := fM1_89) rfl ?_
  refine fold_step (f := fM1_90) rfl ?_; refine fold_step (f := fM1_91) rfl ?_; refine fold_step (f := fM1_92) rfl ?_; refine fold_step (f := fM1_93) rfl ?_; refine fold_step (f := fM1_94) rfl ?_
  refine fold_step (f := fM1_95) rfl ?_; refine fold_step (f := fM1_96) rfl ?_; refine fold_step (f := fM1_97) rfl ?_; refine fold_step (f := fM1_98) rfl ?_; refine fold_step (f := fM1_99) rfl ?_
  refine fold_step (f := fM1_100) rfl ?_; refine fold_step (f := fM1_101) rfl ?_; refine fold_step (f := fM1_102) rfl ?_; refine fold_step (f := fM1_103) rfl ?_; refine fold_step (f := fM1_104) rfl ?_
  refine fold_step (f := fM1_105) rfl ?_; refine fold_step (f := fM1_tgt cTgt) rfl ?_; refine fold_step (f := fM1_root cTgt) rfl ?_
  rfl
private theorem fM1_root_eq (cTgt : QR) : fM1_root cTgt = fun x => g3Fun 1 (x 0) (x 1) (x 2) - ((cTgt.toQ : ℚ) : ℝ) := by
  funext x
  simp only [fM1_root, fM1_tgt, fM1_105, fM1_104, fM1_103, fM1_102, fM1_101, fM1_100, fM1_99, fM1_98, fM1_97, fM1_96, fM1_95, fM1_94, fM1_93, fM1_92, fM1_91, fM1_90, fM1_89, fM1_88, fM1_87, fM1_86, fM1_85, fM1_84, fM1_83, fM1_82, fM1_81, fM1_80, fM1_79, fM1_78, fM1_77, fM1_76, fM1_75, fM1_74, fM1_73, fM1_72, fM1_71, fM1_70, fM1_69, fM1_68, fM1_67, fM1_66, fM1_65, fM1_64, fM1_63, fM1_62, fM1_61, fM1_60, fM1_59, fM1_58, fM1_57, fM1_56, fM1_55, fM1_54, fM1_53, fM1_52, fM1_51, fM1_50, fM1_49, fM1_48, fM1_47, fM1_46, fM1_45, fM1_44, fM1_43, fM1_42, fM1_41, fM1_40, fM1_39, fM1_38, fM1_37, fM1_36, fM1_35, fM1_34, fM1_33, fM1_32, fM1_31, fM1_30, fM1_29, fM1_28, fM1_27, fM1_26, fM1_25, fM1_24, fM1_23, fM1_22, fM1_21, fM1_20, fM1_19, fM1_18, fM1_17, fM1_16, fM1_15, fM1_14, fM1_13, fM1_12, fM1_11, fM1_10, fM1_9, fM1_8, fM1_7, fM1_6, fM1_5, fM1_4, fM1_3, fM1_2, fM1_1, fM1_0, g3Fun, g3LitVal, QR.toQ,
    show (⟨0, by omega⟩ : Fin 3) = 0 from rfl, show (⟨1, by omega⟩ : Fin 3) = 1 from rfl, show (⟨2, by omega⟩ : Fin 3) = 2 from rfl]
  norm_num
theorem fold_nodesM1 (s0 s1 s2 s3 cTgt : QR) : ∃ fs, Fold evalFunG3 (nodesM1 s0 s1 s2 s3 cTgt) [] = some ((fun x => g3Fun 1 (x 0) (x 1) (x 2) - ((cTgt.toQ : ℚ) : ℝ)) :: fs) := by
  rw [← fM1_root_eq cTgt]; exact ⟨_, fold_nodesM1_raw s0 s1 s2 s3 cTgt⟩
#print axioms nodesM1_preG3
#print axioms fold_nodesM1
end IxpotpaE1
end NLI6
end Kepler.Text.TaylorSecond
