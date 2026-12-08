/-
Kepler.Text.TaylorSecond.NLI6.IxpotpaE1.G3AlignM0 — lane `ixpotpa-e1-close-w1` (2026-12-08).
Shared 101+2-node Mobius-shifted 3D CSE DAG template for `g3Fun 0 y1 a b - cTgt`,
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

def nodesPreM0 : List (NNode 3) := [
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
def mkSqrtNodeM0 (s0 s1 s2 s3 : QR) : NNode 3 := ⟨6, 21, 0, s0, s1, s2, s3, 0, 0, dZeroJet 3⟩
def nodesPostM0 : List (NNode 3) := [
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
  ⟨7, 2, 0, dZero, dZero, dZero, dZero, 0, 0, litC2⟩,
  ⟨4, 91, 89, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨7, 4, 0, dZero, dZero, dZero, dZero, 0, 0, litTwoMm2⟩,
  ⟨4, 93, 90, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨2, 92, 94, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨0, 0, 0, ⟨(1 : Int), 124⟩, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 96, 38, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨2, 70, 80, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨2, 98, 95, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨3, 99, 97, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩
]
def nodesM0 (s0 s1 s2 s3 cTgt : QR) : List (NNode 3) :=
  nodesPreM0 ++ [mkSqrtNodeM0 s0 s1 s2 s3] ++ nodesPostM0 ++
    [⟨0, 0, 0, cTgt, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
     ⟨3, 100, 101, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩]
private theorem preM0_preG3 : nodesPreM0.all preG3 = true := by decide +kernel
private theorem postM0_preG3 : nodesPostM0.all preG3 = true := by decide +kernel
private theorem sqrtM0_preG3 (s0 s1 s2 s3 : QR) : preG3 (mkSqrtNodeM0 s0 s1 s2 s3) = true := rfl
private theorem tgtM0_preG3 (cTgt : QR) : preG3 ⟨0, 0, 0, cTgt, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩ = true := rfl
private theorem subM0_preG3 : preG3 ⟨3, 100, 101, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩ = true := rfl
theorem nodesM0_preG3 (s0 s1 s2 s3 cTgt : QR) : (nodesM0 s0 s1 s2 s3 cTgt).all preG3 = true := by
  simp only [nodesM0, List.all_append, List.all_cons, List.all_nil,
    preM0_preG3, postM0_preG3, sqrtM0_preG3, tgtM0_preG3, subM0_preG3, Bool.and_true]

private noncomputable def fM0_0 : (Fin 3 → ℝ) → ℝ := fun x => x ⟨0, by omega⟩
private noncomputable def fM0_1 : (Fin 3 → ℝ) → ℝ := fun x => x ⟨1, by omega⟩
private noncomputable def fM0_2 : (Fin 3 → ℝ) → ℝ := fun x => x ⟨2, by omega⟩
private noncomputable def fM0_3 : (Fin 3 → ℝ) → ℝ := fun x => fM0_0 x * fM0_0 x
private noncomputable def fM0_4 : (Fin 3 → ℝ) → ℝ := fun x => fM0_1 x * fM0_1 x
private noncomputable def fM0_5 : (Fin 3 → ℝ) → ℝ := fun x => fM0_2 x * fM0_2 x
private noncomputable def fM0_6 : (Fin 3 → ℝ) → ℝ := fun x => fM0_3 x * fM0_4 x
private noncomputable def fM0_7 : (Fin 3 → ℝ) → ℝ := fun x => fM0_3 x * fM0_5 x
private noncomputable def fM0_8 : (Fin 3 → ℝ) → ℝ := fun x => fM0_4 x * fM0_5 x
private noncomputable def fM0_9 : (Fin 3 → ℝ) → ℝ := fun x => fM0_3 x * fM0_3 x
private noncomputable def fM0_10 : (Fin 3 → ℝ) → ℝ := fun x => fM0_4 x * fM0_4 x
private noncomputable def fM0_11 : (Fin 3 → ℝ) → ℝ := fun x => fM0_5 x * fM0_5 x
private noncomputable def fM0_12 : (Fin 3 → ℝ) → ℝ := fun _ => (((((⟨(2 : Int), 0⟩ : QR).n : ℚ) / ((((⟨(2 : Int), 0⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def fM0_13 : (Fin 3 → ℝ) → ℝ := fun x => fM0_6 x + fM0_7 x
private noncomputable def fM0_14 : (Fin 3 → ℝ) → ℝ := fun x => fM0_13 x + fM0_8 x
private noncomputable def fM0_15 : (Fin 3 → ℝ) → ℝ := fun x => fM0_12 x * fM0_14 x
private noncomputable def fM0_16 : (Fin 3 → ℝ) → ℝ := fun x => fM0_9 x + fM0_10 x
private noncomputable def fM0_17 : (Fin 3 → ℝ) → ℝ := fun x => fM0_16 x + fM0_11 x
private noncomputable def fM0_18 : (Fin 3 → ℝ) → ℝ := fun x => fM0_15 x - fM0_17 x
private noncomputable def fM0_19 : (Fin 3 → ℝ) → ℝ := fun x => fM0_12 x * fM0_18 x
private noncomputable def fM0_20 : (Fin 3 → ℝ) → ℝ := fun x => fM0_6 x * fM0_5 x
private noncomputable def fM0_21 : (Fin 3 → ℝ) → ℝ := fun x => fM0_19 x - fM0_20 x
private noncomputable def fM0_22 : (Fin 3 → ℝ) → ℝ := fun x => Real.sqrt (fM0_21 x)
private noncomputable def fM0_23 : (Fin 3 → ℝ) → ℝ := fun x => (fM0_22 x)⁻¹
private noncomputable def fM0_24 : (Fin 3 → ℝ) → ℝ := fun x => fM0_12 x * fM0_22 x
private noncomputable def fM0_25 : (Fin 3 → ℝ) → ℝ := fun x => fM0_4 x + fM0_5 x
private noncomputable def fM0_26 : (Fin 3 → ℝ) → ℝ := fun x => fM0_25 x - fM0_3 x
private noncomputable def fM0_27 : (Fin 3 → ℝ) → ℝ := fun x => fM0_5 x + fM0_3 x
private noncomputable def fM0_28 : (Fin 3 → ℝ) → ℝ := fun x => fM0_27 x - fM0_4 x
private noncomputable def fM0_29 : (Fin 3 → ℝ) → ℝ := fun x => fM0_3 x + fM0_4 x
private noncomputable def fM0_30 : (Fin 3 → ℝ) → ℝ := fun x => fM0_29 x - fM0_5 x
private noncomputable def fM0_31 : (Fin 3 → ℝ) → ℝ := fun x => fM0_0 x * fM0_26 x
private noncomputable def fM0_32 : (Fin 3 → ℝ) → ℝ := fun x => fM0_1 x * fM0_28 x
private noncomputable def fM0_33 : (Fin 3 → ℝ) → ℝ := fun x => fM0_2 x * fM0_30 x
private noncomputable def fM0_34 : (Fin 3 → ℝ) → ℝ := fun x => fM0_24 x - fM0_31 x
private noncomputable def fM0_35 : (Fin 3 → ℝ) → ℝ := fun x => fM0_24 x + fM0_31 x
private noncomputable def fM0_36 : (Fin 3 → ℝ) → ℝ := fun x => (fM0_35 x)⁻¹
private noncomputable def fM0_37 : (Fin 3 → ℝ) → ℝ := fun x => fM0_34 x * fM0_36 x
private noncomputable def fM0_38 : (Fin 3 → ℝ) → ℝ := fun x => Real.arctan (fM0_37 x)
private noncomputable def fM0_39 : (Fin 3 → ℝ) → ℝ := fun x => fM0_24 x - fM0_32 x
private noncomputable def fM0_40 : (Fin 3 → ℝ) → ℝ := fun x => fM0_24 x + fM0_32 x
private noncomputable def fM0_41 : (Fin 3 → ℝ) → ℝ := fun x => (fM0_40 x)⁻¹
private noncomputable def fM0_42 : (Fin 3 → ℝ) → ℝ := fun x => fM0_39 x * fM0_41 x
private noncomputable def fM0_43 : (Fin 3 → ℝ) → ℝ := fun x => Real.arctan (fM0_42 x)
private noncomputable def fM0_44 : (Fin 3 → ℝ) → ℝ := fun x => fM0_24 x - fM0_33 x
private noncomputable def fM0_45 : (Fin 3 → ℝ) → ℝ := fun x => fM0_24 x + fM0_33 x
private noncomputable def fM0_46 : (Fin 3 → ℝ) → ℝ := fun x => (fM0_45 x)⁻¹
private noncomputable def fM0_47 : (Fin 3 → ℝ) → ℝ := fun x => fM0_44 x * fM0_46 x
private noncomputable def fM0_48 : (Fin 3 → ℝ) → ℝ := fun x => Real.arctan (fM0_47 x)
private noncomputable def fM0_49 : (Fin 3 → ℝ) → ℝ := fun _ => (((((⟨(4 : Int), 0⟩ : QR).n : ℚ) / ((((⟨(4 : Int), 0⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def fM0_50 : (Fin 3 → ℝ) → ℝ := fun _ => g3LitVal 5
private noncomputable def fM0_51 : (Fin 3 → ℝ) → ℝ := fun x => fM0_50 x * fM0_22 x
private noncomputable def fM0_52 : (Fin 3 → ℝ) → ℝ := fun x => fM0_49 x * fM0_26 x
private noncomputable def fM0_53 : (Fin 3 → ℝ) → ℝ := fun x => fM0_8 x - fM0_52 x
private noncomputable def fM0_54 : (Fin 3 → ℝ) → ℝ := fun x => fM0_53 x - fM0_51 x
private noncomputable def fM0_55 : (Fin 3 → ℝ) → ℝ := fun x => fM0_53 x + fM0_51 x
private noncomputable def fM0_56 : (Fin 3 → ℝ) → ℝ := fun x => (fM0_55 x)⁻¹
private noncomputable def fM0_57 : (Fin 3 → ℝ) → ℝ := fun x => fM0_54 x * fM0_56 x
private noncomputable def fM0_58 : (Fin 3 → ℝ) → ℝ := fun x => Real.arctan (fM0_57 x)
private noncomputable def fM0_59 : (Fin 3 → ℝ) → ℝ := fun _ => g3LitVal 0
private noncomputable def fM0_60 : (Fin 3 → ℝ) → ℝ := fun x => fM0_59 x * fM0_23 x
private noncomputable def fM0_61 : (Fin 3 → ℝ) → ℝ := fun x => fM0_49 x * fM0_28 x
private noncomputable def fM0_62 : (Fin 3 → ℝ) → ℝ := fun x => fM0_7 x - fM0_61 x
private noncomputable def fM0_63 : (Fin 3 → ℝ) → ℝ := fun x => fM0_62 x * fM0_60 x
private noncomputable def fM0_64 : (Fin 3 → ℝ) → ℝ := fun x => Real.arctan (fM0_63 x)
private noncomputable def fM0_65 : (Fin 3 → ℝ) → ℝ := fun x => fM0_49 x * fM0_30 x
private noncomputable def fM0_66 : (Fin 3 → ℝ) → ℝ := fun x => fM0_6 x - fM0_65 x
private noncomputable def fM0_67 : (Fin 3 → ℝ) → ℝ := fun x => fM0_66 x * fM0_60 x
private noncomputable def fM0_68 : (Fin 3 → ℝ) → ℝ := fun x => Real.arctan (fM0_67 x)
private noncomputable def fM0_69 : (Fin 3 → ℝ) → ℝ := fun _ => (((((⟨(1 : Int), 11⟩ : QR).n : ℚ) / ((((⟨(1 : Int), 11⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def fM0_70 : (Fin 3 → ℝ) → ℝ := fun x => fM0_69 x * fM0_22 x
private noncomputable def fM0_71 : (Fin 3 → ℝ) → ℝ := fun x => fM0_38 x + fM0_43 x
private noncomputable def fM0_72 : (Fin 3 → ℝ) → ℝ := fun x => fM0_71 x + fM0_48 x
private noncomputable def fM0_73 : (Fin 3 → ℝ) → ℝ := fun x => fM0_58 x + fM0_64 x
private noncomputable def fM0_74 : (Fin 3 → ℝ) → ℝ := fun x => fM0_73 x + fM0_68 x
private noncomputable def fM0_75 : (Fin 3 → ℝ) → ℝ := fun _ => g3LitVal 3
private noncomputable def fM0_76 : (Fin 3 → ℝ) → ℝ := fun _ => g3LitVal 1
private noncomputable def fM0_77 : (Fin 3 → ℝ) → ℝ := fun x => fM0_12 x * fM0_72 x
private noncomputable def fM0_78 : (Fin 3 → ℝ) → ℝ := fun x => fM0_77 x + fM0_74 x
private noncomputable def fM0_79 : (Fin 3 → ℝ) → ℝ := fun x => fM0_76 x * fM0_78 x
private noncomputable def fM0_80 : (Fin 3 → ℝ) → ℝ := fun x => fM0_75 x - fM0_79 x
private noncomputable def fM0_81 : (Fin 3 → ℝ) → ℝ := fun _ => (((((⟨(63 : Int), 12⟩ : QR).n : ℚ) / ((((⟨(63 : Int), 12⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def fM0_82 : (Fin 3 → ℝ) → ℝ := fun _ => (((((⟨(25 : Int), 12⟩ : QR).n : ℚ) / ((((⟨(25 : Int), 12⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def fM0_83 : (Fin 3 → ℝ) → ℝ := fun x => fM0_82 x * fM0_1 x
private noncomputable def fM0_84 : (Fin 3 → ℝ) → ℝ := fun x => fM0_81 x - fM0_83 x
private noncomputable def fM0_85 : (Fin 3 → ℝ) → ℝ := fun x => fM0_82 x * fM0_2 x
private noncomputable def fM0_86 : (Fin 3 → ℝ) → ℝ := fun x => fM0_81 x - fM0_85 x
private noncomputable def fM0_87 : (Fin 3 → ℝ) → ℝ := fun x => fM0_84 x * fM0_43 x
private noncomputable def fM0_88 : (Fin 3 → ℝ) → ℝ := fun x => fM0_86 x * fM0_48 x
private noncomputable def fM0_89 : (Fin 3 → ℝ) → ℝ := fun x => fM0_87 x + fM0_88 x
private noncomputable def fM0_90 : (Fin 3 → ℝ) → ℝ := fun x => fM0_84 x + fM0_86 x
private noncomputable def fM0_91 : (Fin 3 → ℝ) → ℝ := fun _ => g3LitVal 2
private noncomputable def fM0_92 : (Fin 3 → ℝ) → ℝ := fun x => fM0_91 x * fM0_89 x
private noncomputable def fM0_93 : (Fin 3 → ℝ) → ℝ := fun _ => g3LitVal 4
private noncomputable def fM0_94 : (Fin 3 → ℝ) → ℝ := fun x => fM0_93 x * fM0_90 x
private noncomputable def fM0_95 : (Fin 3 → ℝ) → ℝ := fun x => fM0_92 x + fM0_94 x
private noncomputable def fM0_96 : (Fin 3 → ℝ) → ℝ := fun _ => (((((⟨(1 : Int), 124⟩ : QR).n : ℚ) / ((((⟨(1 : Int), 124⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def fM0_97 : (Fin 3 → ℝ) → ℝ := fun x => fM0_96 x * fM0_38 x
private noncomputable def fM0_98 : (Fin 3 → ℝ) → ℝ := fun x => fM0_70 x + fM0_80 x
private noncomputable def fM0_99 : (Fin 3 → ℝ) → ℝ := fun x => fM0_98 x + fM0_95 x
private noncomputable def fM0_100 : (Fin 3 → ℝ) → ℝ := fun x => fM0_99 x - fM0_97 x
private noncomputable def fM0_tgt (cTgt : QR) : (Fin 3 → ℝ) → ℝ := fun _ => (((cTgt.n : ℚ) / (((cTgt.d + 1 : Nat)) : ℚ)) : ℝ)
private noncomputable def fM0_root (cTgt : QR) : (Fin 3 → ℝ) → ℝ := fun x => fM0_100 x - fM0_tgt cTgt x
private theorem fold_step {acc : List ((Fin 3 → ℝ) → ℝ)} {nd : NNode 3} {rest : List (NNode 3)} {f : (Fin 3 → ℝ) → ℝ} {out : Option (List ((Fin 3 → ℝ) → ℝ))} (h1 : evalFunG3 acc nd = some f) (h2 : Fold evalFunG3 rest (f :: acc) = out) : Fold evalFunG3 (nd :: rest) acc = out := by simp only [Fold, h1, h2]
private theorem fold_nodesM0_raw (s0 s1 s2 s3 cTgt : QR) : Fold evalFunG3 (nodesM0 s0 s1 s2 s3 cTgt) [] = some (fM0_root cTgt :: fM0_tgt cTgt :: [fM0_100, fM0_99, fM0_98, fM0_97, fM0_96, fM0_95, fM0_94, fM0_93, fM0_92, fM0_91, fM0_90, fM0_89, fM0_88, fM0_87, fM0_86, fM0_85, fM0_84, fM0_83, fM0_82, fM0_81, fM0_80, fM0_79, fM0_78, fM0_77, fM0_76, fM0_75, fM0_74, fM0_73, fM0_72, fM0_71, fM0_70, fM0_69, fM0_68, fM0_67, fM0_66, fM0_65, fM0_64, fM0_63, fM0_62, fM0_61, fM0_60, fM0_59, fM0_58, fM0_57, fM0_56, fM0_55, fM0_54, fM0_53, fM0_52, fM0_51, fM0_50, fM0_49, fM0_48, fM0_47, fM0_46, fM0_45, fM0_44, fM0_43, fM0_42, fM0_41, fM0_40, fM0_39, fM0_38, fM0_37, fM0_36, fM0_35, fM0_34, fM0_33, fM0_32, fM0_31, fM0_30, fM0_29, fM0_28, fM0_27, fM0_26, fM0_25, fM0_24, fM0_23, fM0_22, fM0_21, fM0_20, fM0_19, fM0_18, fM0_17, fM0_16, fM0_15, fM0_14, fM0_13, fM0_12, fM0_11, fM0_10, fM0_9, fM0_8, fM0_7, fM0_6, fM0_5, fM0_4, fM0_3, fM0_2, fM0_1, fM0_0]) := by
  dsimp only [nodesM0, nodesPreM0, nodesPostM0, mkSqrtNodeM0, List.cons_append, List.nil_append]
  refine fold_step (f := fM0_0) rfl ?_; refine fold_step (f := fM0_1) rfl ?_; refine fold_step (f := fM0_2) rfl ?_; refine fold_step (f := fM0_3) rfl ?_; refine fold_step (f := fM0_4) rfl ?_
  refine fold_step (f := fM0_5) rfl ?_; refine fold_step (f := fM0_6) rfl ?_; refine fold_step (f := fM0_7) rfl ?_; refine fold_step (f := fM0_8) rfl ?_; refine fold_step (f := fM0_9) rfl ?_
  refine fold_step (f := fM0_10) rfl ?_; refine fold_step (f := fM0_11) rfl ?_; refine fold_step (f := fM0_12) rfl ?_; refine fold_step (f := fM0_13) rfl ?_; refine fold_step (f := fM0_14) rfl ?_
  refine fold_step (f := fM0_15) rfl ?_; refine fold_step (f := fM0_16) rfl ?_; refine fold_step (f := fM0_17) rfl ?_; refine fold_step (f := fM0_18) rfl ?_; refine fold_step (f := fM0_19) rfl ?_
  refine fold_step (f := fM0_20) rfl ?_; refine fold_step (f := fM0_21) rfl ?_; refine fold_step (f := fM0_22) rfl ?_; refine fold_step (f := fM0_23) rfl ?_; refine fold_step (f := fM0_24) rfl ?_
  refine fold_step (f := fM0_25) rfl ?_; refine fold_step (f := fM0_26) rfl ?_; refine fold_step (f := fM0_27) rfl ?_; refine fold_step (f := fM0_28) rfl ?_; refine fold_step (f := fM0_29) rfl ?_
  refine fold_step (f := fM0_30) rfl ?_; refine fold_step (f := fM0_31) rfl ?_; refine fold_step (f := fM0_32) rfl ?_; refine fold_step (f := fM0_33) rfl ?_; refine fold_step (f := fM0_34) rfl ?_
  refine fold_step (f := fM0_35) rfl ?_; refine fold_step (f := fM0_36) rfl ?_; refine fold_step (f := fM0_37) rfl ?_; refine fold_step (f := fM0_38) rfl ?_; refine fold_step (f := fM0_39) rfl ?_
  refine fold_step (f := fM0_40) rfl ?_; refine fold_step (f := fM0_41) rfl ?_; refine fold_step (f := fM0_42) rfl ?_; refine fold_step (f := fM0_43) rfl ?_; refine fold_step (f := fM0_44) rfl ?_
  refine fold_step (f := fM0_45) rfl ?_; refine fold_step (f := fM0_46) rfl ?_; refine fold_step (f := fM0_47) rfl ?_; refine fold_step (f := fM0_48) rfl ?_; refine fold_step (f := fM0_49) rfl ?_
  refine fold_step (f := fM0_50) rfl ?_; refine fold_step (f := fM0_51) rfl ?_; refine fold_step (f := fM0_52) rfl ?_; refine fold_step (f := fM0_53) rfl ?_; refine fold_step (f := fM0_54) rfl ?_
  refine fold_step (f := fM0_55) rfl ?_; refine fold_step (f := fM0_56) rfl ?_; refine fold_step (f := fM0_57) rfl ?_; refine fold_step (f := fM0_58) rfl ?_; refine fold_step (f := fM0_59) rfl ?_
  refine fold_step (f := fM0_60) rfl ?_; refine fold_step (f := fM0_61) rfl ?_; refine fold_step (f := fM0_62) rfl ?_; refine fold_step (f := fM0_63) rfl ?_; refine fold_step (f := fM0_64) rfl ?_
  refine fold_step (f := fM0_65) rfl ?_; refine fold_step (f := fM0_66) rfl ?_; refine fold_step (f := fM0_67) rfl ?_; refine fold_step (f := fM0_68) rfl ?_; refine fold_step (f := fM0_69) rfl ?_
  refine fold_step (f := fM0_70) rfl ?_; refine fold_step (f := fM0_71) rfl ?_; refine fold_step (f := fM0_72) rfl ?_; refine fold_step (f := fM0_73) rfl ?_; refine fold_step (f := fM0_74) rfl ?_
  refine fold_step (f := fM0_75) rfl ?_; refine fold_step (f := fM0_76) rfl ?_; refine fold_step (f := fM0_77) rfl ?_; refine fold_step (f := fM0_78) rfl ?_; refine fold_step (f := fM0_79) rfl ?_
  refine fold_step (f := fM0_80) rfl ?_; refine fold_step (f := fM0_81) rfl ?_; refine fold_step (f := fM0_82) rfl ?_; refine fold_step (f := fM0_83) rfl ?_; refine fold_step (f := fM0_84) rfl ?_
  refine fold_step (f := fM0_85) rfl ?_; refine fold_step (f := fM0_86) rfl ?_; refine fold_step (f := fM0_87) rfl ?_; refine fold_step (f := fM0_88) rfl ?_; refine fold_step (f := fM0_89) rfl ?_
  refine fold_step (f := fM0_90) rfl ?_; refine fold_step (f := fM0_91) rfl ?_; refine fold_step (f := fM0_92) rfl ?_; refine fold_step (f := fM0_93) rfl ?_; refine fold_step (f := fM0_94) rfl ?_
  refine fold_step (f := fM0_95) rfl ?_; refine fold_step (f := fM0_96) rfl ?_; refine fold_step (f := fM0_97) rfl ?_; refine fold_step (f := fM0_98) rfl ?_; refine fold_step (f := fM0_99) rfl ?_
  refine fold_step (f := fM0_100) rfl ?_; refine fold_step (f := fM0_tgt cTgt) rfl ?_; refine fold_step (f := fM0_root cTgt) rfl ?_
  rfl
private theorem fM0_root_eq (cTgt : QR) : fM0_root cTgt = fun x => g3Fun 0 (x 0) (x 1) (x 2) - ((cTgt.toQ : ℚ) : ℝ) := by
  funext x
  simp only [fM0_root, fM0_tgt, fM0_100, fM0_99, fM0_98, fM0_97, fM0_96, fM0_95, fM0_94, fM0_93, fM0_92, fM0_91, fM0_90, fM0_89, fM0_88, fM0_87, fM0_86, fM0_85, fM0_84, fM0_83, fM0_82, fM0_81, fM0_80, fM0_79, fM0_78, fM0_77, fM0_76, fM0_75, fM0_74, fM0_73, fM0_72, fM0_71, fM0_70, fM0_69, fM0_68, fM0_67, fM0_66, fM0_65, fM0_64, fM0_63, fM0_62, fM0_61, fM0_60, fM0_59, fM0_58, fM0_57, fM0_56, fM0_55, fM0_54, fM0_53, fM0_52, fM0_51, fM0_50, fM0_49, fM0_48, fM0_47, fM0_46, fM0_45, fM0_44, fM0_43, fM0_42, fM0_41, fM0_40, fM0_39, fM0_38, fM0_37, fM0_36, fM0_35, fM0_34, fM0_33, fM0_32, fM0_31, fM0_30, fM0_29, fM0_28, fM0_27, fM0_26, fM0_25, fM0_24, fM0_23, fM0_22, fM0_21, fM0_20, fM0_19, fM0_18, fM0_17, fM0_16, fM0_15, fM0_14, fM0_13, fM0_12, fM0_11, fM0_10, fM0_9, fM0_8, fM0_7, fM0_6, fM0_5, fM0_4, fM0_3, fM0_2, fM0_1, fM0_0, g3Fun, g3LitVal, QR.toQ,
    show (⟨0, by omega⟩ : Fin 3) = 0 from rfl, show (⟨1, by omega⟩ : Fin 3) = 1 from rfl, show (⟨2, by omega⟩ : Fin 3) = 2 from rfl]
  norm_num
theorem fold_nodesM0 (s0 s1 s2 s3 cTgt : QR) : ∃ fs, Fold evalFunG3 (nodesM0 s0 s1 s2 s3 cTgt) [] = some ((fun x => g3Fun 0 (x 0) (x 1) (x 2) - ((cTgt.toQ : ℚ) : ℝ)) :: fs) := by
  rw [← fM0_root_eq cTgt]; exact ⟨_, fold_nodesM0_raw s0 s1 s2 s3 cTgt⟩
#print axioms nodesM0_preG3
#print axioms fold_nodesM0
end IxpotpaE1
end NLI6
end Kepler.Text.TaylorSecond
