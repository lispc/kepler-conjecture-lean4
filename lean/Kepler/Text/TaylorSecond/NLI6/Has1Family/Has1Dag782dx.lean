/-
Kepler.Text.TaylorSecond.NLI6.Has1Family.Has1Dag782dx — lane
`t11-has1-wave0-mono-and-111-w1` (2026-12-09).  782 branch A: deltaX(y^2) as a 6D y-space polynomial.
Generated whole-file by `emit_782.py`; every leaf re-verified through the
bit-exact packed K2 mirror (2^-96, allow_tag12=False) before emission.
Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/

import Kepler.Text.TaylorSecond.NLI6.LP829Family.Align829
import Mathlib.Data.Fin.VecNotation

namespace Kepler.Text.TaylorSecond.NLI6.Has1Family

open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero)
open Kepler.Text.TaylorSecond.NLI6.LP829Family
open Kepler.Text.TaylorCert.Packed

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem fold_step {n : Nat} {acc : List ((Fin n → ℝ) → ℝ)} {nd : NNode n} {rest : List (NNode n)} {f : (Fin n → ℝ) → ℝ} {out : Option (List ((Fin n → ℝ) → ℝ))} (h1 : evalFun829 acc nd = some f) (h2 : Fold evalFun829 rest (f :: acc) = out) : Fold evalFun829 (nd :: rest) acc = out := by simp only [Fold, h1, h2]

def nodes782dx : List (NNode 6) := [
  ⟨1, 0, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨1, 1, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨1, 2, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨1, 3, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨1, 4, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨1, 5, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 0, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 1, 1, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 2, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 3, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 4, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 5, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 6, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 12, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 9, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 14, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 13, 15, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨0, 0, 0, ⟨(2 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 6, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 6, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 17, 19, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨3, 16, 20, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 18, 21, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 7, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 7, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 17, 24, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨3, 16, 25, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 23, 26, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 8, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 8, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 17, 29, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨3, 16, 30, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 28, 31, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 7, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 33, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 6, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 35, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 6, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 37, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 9, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 39, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 22, 27, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 41, 32, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 34, 36, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 38, 40, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 43, 44, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨3, 42, 45, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 6, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 47, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 9, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 49, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 48, 50, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 6, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 6, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 17, 53, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨3, 51, 54, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 52, 55, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 7, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 7, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 17, 58, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨3, 51, 59, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 57, 60, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 8, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 8, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 17, 63, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨3, 51, 64, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 62, 65, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 7, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 67, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 6, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 69, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 6, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 71, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 9, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 73, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 56, 61, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 75, 66, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 68, 70, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 72, 74, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 77, 78, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨3, 76, 79, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
]
theorem nodes782dx_pre829 : nodes782dx.all pre829 = true := by decide +kernel

private noncomputable def f_0 : (Fin 6 → ℝ) → ℝ := fun x => x ⟨0, by omega⟩
private noncomputable def f_1 : (Fin 6 → ℝ) → ℝ := fun x => x ⟨1, by omega⟩
private noncomputable def f_2 : (Fin 6 → ℝ) → ℝ := fun x => x ⟨2, by omega⟩
private noncomputable def f_3 : (Fin 6 → ℝ) → ℝ := fun x => x ⟨3, by omega⟩
private noncomputable def f_4 : (Fin 6 → ℝ) → ℝ := fun x => x ⟨4, by omega⟩
private noncomputable def f_5 : (Fin 6 → ℝ) → ℝ := fun x => x ⟨5, by omega⟩
private noncomputable def f_6 : (Fin 6 → ℝ) → ℝ := fun x => f_0 x * f_0 x
private noncomputable def f_7 : (Fin 6 → ℝ) → ℝ := fun x => f_1 x * f_1 x
private noncomputable def f_8 : (Fin 6 → ℝ) → ℝ := fun x => f_2 x * f_2 x
private noncomputable def f_9 : (Fin 6 → ℝ) → ℝ := fun x => f_3 x * f_3 x
private noncomputable def f_10 : (Fin 6 → ℝ) → ℝ := fun x => f_4 x * f_4 x
private noncomputable def f_11 : (Fin 6 → ℝ) → ℝ := fun x => f_5 x * f_5 x
private noncomputable def f_12 : (Fin 6 → ℝ) → ℝ := fun x => f_6 x + f_7 x
private noncomputable def f_13 : (Fin 6 → ℝ) → ℝ := fun x => f_12 x + f_8 x
private noncomputable def f_14 : (Fin 6 → ℝ) → ℝ := fun x => f_9 x + f_10 x
private noncomputable def f_15 : (Fin 6 → ℝ) → ℝ := fun x => f_14 x + f_11 x
private noncomputable def f_16 : (Fin 6 → ℝ) → ℝ := fun x => f_13 x + f_15 x
private noncomputable def f_17 : (Fin 6 → ℝ) → ℝ := fun _ => ((((( ⟨(2 : Int), 0⟩ : QR).n : ℚ) / (((( ⟨(2 : Int), 0⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def f_18 : (Fin 6 → ℝ) → ℝ := fun x => f_6 x * f_9 x
private noncomputable def f_19 : (Fin 6 → ℝ) → ℝ := fun x => f_6 x + f_9 x
private noncomputable def f_20 : (Fin 6 → ℝ) → ℝ := fun x => f_17 x * f_19 x
private noncomputable def f_21 : (Fin 6 → ℝ) → ℝ := fun x => f_16 x - f_20 x
private noncomputable def f_22 : (Fin 6 → ℝ) → ℝ := fun x => f_18 x * f_21 x
private noncomputable def f_23 : (Fin 6 → ℝ) → ℝ := fun x => f_7 x * f_10 x
private noncomputable def f_24 : (Fin 6 → ℝ) → ℝ := fun x => f_7 x + f_10 x
private noncomputable def f_25 : (Fin 6 → ℝ) → ℝ := fun x => f_17 x * f_24 x
private noncomputable def f_26 : (Fin 6 → ℝ) → ℝ := fun x => f_16 x - f_25 x
private noncomputable def f_27 : (Fin 6 → ℝ) → ℝ := fun x => f_23 x * f_26 x
private noncomputable def f_28 : (Fin 6 → ℝ) → ℝ := fun x => f_8 x * f_11 x
private noncomputable def f_29 : (Fin 6 → ℝ) → ℝ := fun x => f_8 x + f_11 x
private noncomputable def f_30 : (Fin 6 → ℝ) → ℝ := fun x => f_17 x * f_29 x
private noncomputable def f_31 : (Fin 6 → ℝ) → ℝ := fun x => f_16 x - f_30 x
private noncomputable def f_32 : (Fin 6 → ℝ) → ℝ := fun x => f_28 x * f_31 x
private noncomputable def f_33 : (Fin 6 → ℝ) → ℝ := fun x => f_7 x * f_8 x
private noncomputable def f_34 : (Fin 6 → ℝ) → ℝ := fun x => f_33 x * f_9 x
private noncomputable def f_35 : (Fin 6 → ℝ) → ℝ := fun x => f_6 x * f_8 x
private noncomputable def f_36 : (Fin 6 → ℝ) → ℝ := fun x => f_35 x * f_10 x
private noncomputable def f_37 : (Fin 6 → ℝ) → ℝ := fun x => f_6 x * f_7 x
private noncomputable def f_38 : (Fin 6 → ℝ) → ℝ := fun x => f_37 x * f_11 x
private noncomputable def f_39 : (Fin 6 → ℝ) → ℝ := fun x => f_9 x * f_10 x
private noncomputable def f_40 : (Fin 6 → ℝ) → ℝ := fun x => f_39 x * f_11 x
private noncomputable def f_41 : (Fin 6 → ℝ) → ℝ := fun x => f_22 x + f_27 x
private noncomputable def f_42 : (Fin 6 → ℝ) → ℝ := fun x => f_41 x + f_32 x
private noncomputable def f_43 : (Fin 6 → ℝ) → ℝ := fun x => f_34 x + f_36 x
private noncomputable def f_44 : (Fin 6 → ℝ) → ℝ := fun x => f_38 x + f_40 x
private noncomputable def f_45 : (Fin 6 → ℝ) → ℝ := fun x => f_43 x + f_44 x
private noncomputable def f_46 : (Fin 6 → ℝ) → ℝ := fun x => f_42 x - f_45 x
private noncomputable def f_47 : (Fin 6 → ℝ) → ℝ := fun x => f_6 x + f_7 x
private noncomputable def f_48 : (Fin 6 → ℝ) → ℝ := fun x => f_47 x + f_8 x
private noncomputable def f_49 : (Fin 6 → ℝ) → ℝ := fun x => f_9 x + f_10 x
private noncomputable def f_50 : (Fin 6 → ℝ) → ℝ := fun x => f_49 x + f_11 x
private noncomputable def f_51 : (Fin 6 → ℝ) → ℝ := fun x => f_48 x + f_50 x
private noncomputable def f_52 : (Fin 6 → ℝ) → ℝ := fun x => f_6 x * f_9 x
private noncomputable def f_53 : (Fin 6 → ℝ) → ℝ := fun x => f_6 x + f_9 x
private noncomputable def f_54 : (Fin 6 → ℝ) → ℝ := fun x => f_17 x * f_53 x
private noncomputable def f_55 : (Fin 6 → ℝ) → ℝ := fun x => f_51 x - f_54 x
private noncomputable def f_56 : (Fin 6 → ℝ) → ℝ := fun x => f_52 x * f_55 x
private noncomputable def f_57 : (Fin 6 → ℝ) → ℝ := fun x => f_7 x * f_10 x
private noncomputable def f_58 : (Fin 6 → ℝ) → ℝ := fun x => f_7 x + f_10 x
private noncomputable def f_59 : (Fin 6 → ℝ) → ℝ := fun x => f_17 x * f_58 x
private noncomputable def f_60 : (Fin 6 → ℝ) → ℝ := fun x => f_51 x - f_59 x
private noncomputable def f_61 : (Fin 6 → ℝ) → ℝ := fun x => f_57 x * f_60 x
private noncomputable def f_62 : (Fin 6 → ℝ) → ℝ := fun x => f_8 x * f_11 x
private noncomputable def f_63 : (Fin 6 → ℝ) → ℝ := fun x => f_8 x + f_11 x
private noncomputable def f_64 : (Fin 6 → ℝ) → ℝ := fun x => f_17 x * f_63 x
private noncomputable def f_65 : (Fin 6 → ℝ) → ℝ := fun x => f_51 x - f_64 x
private noncomputable def f_66 : (Fin 6 → ℝ) → ℝ := fun x => f_62 x * f_65 x
private noncomputable def f_67 : (Fin 6 → ℝ) → ℝ := fun x => f_7 x * f_8 x
private noncomputable def f_68 : (Fin 6 → ℝ) → ℝ := fun x => f_67 x * f_9 x
private noncomputable def f_69 : (Fin 6 → ℝ) → ℝ := fun x => f_6 x * f_8 x
private noncomputable def f_70 : (Fin 6 → ℝ) → ℝ := fun x => f_69 x * f_10 x
private noncomputable def f_71 : (Fin 6 → ℝ) → ℝ := fun x => f_6 x * f_7 x
private noncomputable def f_72 : (Fin 6 → ℝ) → ℝ := fun x => f_71 x * f_11 x
private noncomputable def f_73 : (Fin 6 → ℝ) → ℝ := fun x => f_9 x * f_10 x
private noncomputable def f_74 : (Fin 6 → ℝ) → ℝ := fun x => f_73 x * f_11 x
private noncomputable def f_75 : (Fin 6 → ℝ) → ℝ := fun x => f_56 x + f_61 x
private noncomputable def f_76 : (Fin 6 → ℝ) → ℝ := fun x => f_75 x + f_66 x
private noncomputable def f_77 : (Fin 6 → ℝ) → ℝ := fun x => f_68 x + f_70 x
private noncomputable def f_78 : (Fin 6 → ℝ) → ℝ := fun x => f_72 x + f_74 x
private noncomputable def f_79 : (Fin 6 → ℝ) → ℝ := fun x => f_77 x + f_78 x
private noncomputable def f_80 : (Fin 6 → ℝ) → ℝ := fun x => f_76 x - f_79 x
private theorem fold_782dx_raw :
    Fold evalFun829 nodes782dx [] = some (f_80 :: [f_79, f_78, f_77, f_76, f_75, f_74, f_73, f_72, f_71, f_70, f_69, f_68, f_67, f_66, f_65, f_64, f_63, f_62, f_61, f_60, f_59, f_58, f_57, f_56, f_55, f_54, f_53, f_52, f_51, f_50, f_49, f_48, f_47, f_46, f_45, f_44, f_43, f_42, f_41, f_40, f_39, f_38, f_37, f_36, f_35, f_34, f_33, f_32, f_31, f_30, f_29, f_28, f_27, f_26, f_25, f_24, f_23, f_22, f_21, f_20, f_19, f_18, f_17, f_16, f_15, f_14, f_13, f_12, f_11, f_10, f_9, f_8, f_7, f_6, f_5, f_4, f_3, f_2, f_1, f_0]) := by
  dsimp only [nodes782dx]
  refine fold_step (f := f_0) rfl ?_
  refine fold_step (f := f_1) rfl ?_
  refine fold_step (f := f_2) rfl ?_
  refine fold_step (f := f_3) rfl ?_
  refine fold_step (f := f_4) rfl ?_
  refine fold_step (f := f_5) rfl ?_
  refine fold_step (f := f_6) rfl ?_
  refine fold_step (f := f_7) rfl ?_
  refine fold_step (f := f_8) rfl ?_
  refine fold_step (f := f_9) rfl ?_
  refine fold_step (f := f_10) rfl ?_
  refine fold_step (f := f_11) rfl ?_
  refine fold_step (f := f_12) rfl ?_
  refine fold_step (f := f_13) rfl ?_
  refine fold_step (f := f_14) rfl ?_
  refine fold_step (f := f_15) rfl ?_
  refine fold_step (f := f_16) rfl ?_
  refine fold_step (f := f_17) rfl ?_
  refine fold_step (f := f_18) rfl ?_
  refine fold_step (f := f_19) rfl ?_
  refine fold_step (f := f_20) rfl ?_
  refine fold_step (f := f_21) rfl ?_
  refine fold_step (f := f_22) rfl ?_
  refine fold_step (f := f_23) rfl ?_
  refine fold_step (f := f_24) rfl ?_
  refine fold_step (f := f_25) rfl ?_
  refine fold_step (f := f_26) rfl ?_
  refine fold_step (f := f_27) rfl ?_
  refine fold_step (f := f_28) rfl ?_
  refine fold_step (f := f_29) rfl ?_
  refine fold_step (f := f_30) rfl ?_
  refine fold_step (f := f_31) rfl ?_
  refine fold_step (f := f_32) rfl ?_
  refine fold_step (f := f_33) rfl ?_
  refine fold_step (f := f_34) rfl ?_
  refine fold_step (f := f_35) rfl ?_
  refine fold_step (f := f_36) rfl ?_
  refine fold_step (f := f_37) rfl ?_
  refine fold_step (f := f_38) rfl ?_
  refine fold_step (f := f_39) rfl ?_
  refine fold_step (f := f_40) rfl ?_
  refine fold_step (f := f_41) rfl ?_
  refine fold_step (f := f_42) rfl ?_
  refine fold_step (f := f_43) rfl ?_
  refine fold_step (f := f_44) rfl ?_
  refine fold_step (f := f_45) rfl ?_
  refine fold_step (f := f_46) rfl ?_
  refine fold_step (f := f_47) rfl ?_
  refine fold_step (f := f_48) rfl ?_
  refine fold_step (f := f_49) rfl ?_
  refine fold_step (f := f_50) rfl ?_
  refine fold_step (f := f_51) rfl ?_
  refine fold_step (f := f_52) rfl ?_
  refine fold_step (f := f_53) rfl ?_
  refine fold_step (f := f_54) rfl ?_
  refine fold_step (f := f_55) rfl ?_
  refine fold_step (f := f_56) rfl ?_
  refine fold_step (f := f_57) rfl ?_
  refine fold_step (f := f_58) rfl ?_
  refine fold_step (f := f_59) rfl ?_
  refine fold_step (f := f_60) rfl ?_
  refine fold_step (f := f_61) rfl ?_
  refine fold_step (f := f_62) rfl ?_
  refine fold_step (f := f_63) rfl ?_
  refine fold_step (f := f_64) rfl ?_
  refine fold_step (f := f_65) rfl ?_
  refine fold_step (f := f_66) rfl ?_
  refine fold_step (f := f_67) rfl ?_
  refine fold_step (f := f_68) rfl ?_
  refine fold_step (f := f_69) rfl ?_
  refine fold_step (f := f_70) rfl ?_
  refine fold_step (f := f_71) rfl ?_
  refine fold_step (f := f_72) rfl ?_
  refine fold_step (f := f_73) rfl ?_
  refine fold_step (f := f_74) rfl ?_
  refine fold_step (f := f_75) rfl ?_
  refine fold_step (f := f_76) rfl ?_
  refine fold_step (f := f_77) rfl ?_
  refine fold_step (f := f_78) rfl ?_
  refine fold_step (f := f_79) rfl ?_
  refine fold_step (f := f_80) rfl ?_
  rfl
noncomputable def targetDX (x : Fin 6 → ℝ) : ℝ :=
  let t0 : ℝ := x ⟨0, by omega⟩
  let t1 : ℝ := x ⟨1, by omega⟩
  let t2 : ℝ := x ⟨2, by omega⟩
  let t3 : ℝ := x ⟨3, by omega⟩
  let t4 : ℝ := x ⟨4, by omega⟩
  let t5 : ℝ := x ⟨5, by omega⟩
  let t6 : ℝ := t0 * t0
  let t7 : ℝ := t1 * t1
  let t8 : ℝ := t2 * t2
  let t9 : ℝ := t3 * t3
  let t10 : ℝ := t4 * t4
  let t11 : ℝ := t5 * t5
  let t12 : ℝ := t6 + t7
  let t13 : ℝ := t12 + t8
  let t14 : ℝ := t9 + t10
  let t15 : ℝ := t14 + t11
  let t16 : ℝ := t13 + t15
  let t17 : ℝ := ((2 : ℝ) / ((1 : ℕ)))
  let t18 : ℝ := t6 * t9
  let t19 : ℝ := t6 + t9
  let t20 : ℝ := t17 * t19
  let t21 : ℝ := t16 - t20
  let t22 : ℝ := t18 * t21
  let t23 : ℝ := t7 * t10
  let t24 : ℝ := t7 + t10
  let t25 : ℝ := t17 * t24
  let t26 : ℝ := t16 - t25
  let t27 : ℝ := t23 * t26
  let t28 : ℝ := t8 * t11
  let t29 : ℝ := t8 + t11
  let t30 : ℝ := t17 * t29
  let t31 : ℝ := t16 - t30
  let t32 : ℝ := t28 * t31
  let t33 : ℝ := t7 * t8
  let t34 : ℝ := t33 * t9
  let t35 : ℝ := t6 * t8
  let t36 : ℝ := t35 * t10
  let t37 : ℝ := t6 * t7
  let t38 : ℝ := t37 * t11
  let t39 : ℝ := t9 * t10
  let t40 : ℝ := t39 * t11
  let t41 : ℝ := t22 + t27
  let t42 : ℝ := t41 + t32
  let t43 : ℝ := t34 + t36
  let t44 : ℝ := t38 + t40
  let t45 : ℝ := t43 + t44
  let t46 : ℝ := t42 - t45
  let t47 : ℝ := t6 + t7
  let t48 : ℝ := t47 + t8
  let t49 : ℝ := t9 + t10
  let t50 : ℝ := t49 + t11
  let t51 : ℝ := t48 + t50
  let t52 : ℝ := t6 * t9
  let t53 : ℝ := t6 + t9
  let t54 : ℝ := t17 * t53
  let t55 : ℝ := t51 - t54
  let t56 : ℝ := t52 * t55
  let t57 : ℝ := t7 * t10
  let t58 : ℝ := t7 + t10
  let t59 : ℝ := t17 * t58
  let t60 : ℝ := t51 - t59
  let t61 : ℝ := t57 * t60
  let t62 : ℝ := t8 * t11
  let t63 : ℝ := t8 + t11
  let t64 : ℝ := t17 * t63
  let t65 : ℝ := t51 - t64
  let t66 : ℝ := t62 * t65
  let t67 : ℝ := t7 * t8
  let t68 : ℝ := t67 * t9
  let t69 : ℝ := t6 * t8
  let t70 : ℝ := t69 * t10
  let t71 : ℝ := t6 * t7
  let t72 : ℝ := t71 * t11
  let t73 : ℝ := t9 * t10
  let t74 : ℝ := t73 * t11
  let t75 : ℝ := t56 + t61
  let t76 : ℝ := t75 + t66
  let t77 : ℝ := t68 + t70
  let t78 : ℝ := t72 + t74
  let t79 : ℝ := t77 + t78
  let t80 : ℝ := t76 - t79
  t80
private theorem f_root_eq : f_80 = targetDX := by
  funext x
  simp only [f_80, f_79, f_78, f_77, f_76, f_75, f_74, f_73, f_72, f_71, f_70, f_69, f_68, f_67, f_66, f_65, f_64, f_63, f_62, f_61, f_60, f_59, f_58, f_57, f_56, f_55, f_54, f_53, f_52, f_51, f_50, f_49, f_48, f_47, f_46, f_45, f_44, f_43, f_42, f_41, f_40, f_39, f_38, f_37, f_36, f_35, f_34, f_33, f_32, f_31, f_30, f_29, f_28, f_27, f_26, f_25, f_24, f_23, f_22, f_21, f_20, f_19, f_18, f_17, f_16, f_15, f_14, f_13, f_12, f_11, f_10, f_9, f_8, f_7, f_6, f_5, f_4, f_3, f_2, f_1, f_0, targetDX, show (⟨0, by omega⟩ : Fin 6) = 0 from rfl, show (⟨1, by omega⟩ : Fin 6) = 1 from rfl, show (⟨2, by omega⟩ : Fin 6) = 2 from rfl, show (⟨3, by omega⟩ : Fin 6) = 3 from rfl, show (⟨4, by omega⟩ : Fin 6) = 4 from rfl, show (⟨5, by omega⟩ : Fin 6) = 5 from rfl]
  norm_num
theorem fold_782dx :
    ∃ fs, Fold evalFun829 nodes782dx [] = some (targetDX :: fs) := by
  rw [← f_root_eq]; exact ⟨_, fold_782dx_raw⟩

theorem leaf782dx (lo hi cq wq : Fin 6 → QR)
    (hok : boxOkBN lo hi cq wq = true)
    (hpack : pCheckFuseSymK2 lit7P829 (wp829 ⟨lo, hi, cq, wq, nodes782dx⟩)
      ⟨lo, hi, cq, wq, nodes782dx⟩ = true) :
    ∀ x, (BoxN.mk lo hi).mem x → 0 < targetDX x :=
  leaf829_of_packed lo hi cq wq nodes782dx nodes782dx_pre829 fold_782dx hok hpack

#print axioms leaf782dx

end Kepler.Text.TaylorSecond.NLI6.Has1Family
