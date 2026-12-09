/-
Kepler.Text.TaylorSecond.NLI6.LP829Res.Align232 — lane `lp-v10-residual-w1` (2026-12-09).
Two-condition 6D certificates for LP #110 (`2324429938`):
  targetA = delta234 - 98   (delta234 = deltaX(3969/625, y2^2, y3^2, y4^2, 16, 16))
  targetB = -deltaX4
over `[2,63/25]^3 × [301/100,336/100] × [2,63/25]^2`. Tree predicate:
  fun x => 98 < delta234 x ∨ deltaX4 x < 0. Bridge closes `lpIneqStatement_110` shape.
Generated whole-file by `emit_wave232.py`. Trust: no axiom/sorry/admit/native_decide.
-/
import Kepler.Text.TaylorSecond.NLI6.LP829Family.Kit829

namespace Kepler
namespace Text
namespace TaylorSecond
namespace NLI6
namespace LP829Res

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero QR.toQ)
open Kepler.Text.TaylorCert.Packed
open Kepler.Text.TaylorSecond.NLI6.LP829Family

set_option autoImplicit false
set_option maxHeartbeats 8000000

private theorem fold_step232 {n : Nat} {acc : List ((Fin n → ℝ) → ℝ)} {nd : NNode n}
    {rest : List (NNode n)} {f : (Fin n → ℝ) → ℝ} {out : Option (List ((Fin n → ℝ) → ℝ))}
    (h1 : evalFun829 acc nd = some f) (h2 : Fold evalFun829 rest (f :: acc) = out) :
    Fold evalFun829 (nd :: rest) acc = out := by simp only [Fold, h1, h2]

/-! ## Target A: delta234 - 98 -/

noncomputable def res232TargetA (x : Fin 6 → ℝ) : ℝ :=
  let y1 := x 0; let y2 := x 1; let y3 := x 2; let y4 := x 3; let y5 := x 4; let y6 := x 5
  let x1 := y1 * y1; let x2 := y2 * y2; let x3 := y3 * y3; let x4 := y4 * y4
  let x5 := y5 * y5; let x6 := y6 * y6
  x1 * x4 * (-x1 + x2 + x3 - x4 + x5 + x6)
    + x2 * x5 * (x1 - x2 + x3 + x4 - x5 + x6)
    + x3 * x6 * (x1 + x2 - x3 + x4 + x5 - x6)
    - x2 * x3 * x4 - x1 * x3 * x5 - x1 * x2 * x6 - x4 * x5 * x6

def res232NodesA : List (NNode 6) := [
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
  ⟨2, 7, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨3, 12, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 10, 13, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 11, 14, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨0, 0, 0, ⟨(0 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨3, 16, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 15, 17, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 16, 18, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨3, 19, 16, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 10, 12, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 11, 21, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 17, 22, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨3, 23, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 6, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 24, 25, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 6, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 9, 27, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 11, 28, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨3, 16, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 29, 30, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨3, 16, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 31, 32, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 7, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 33, 34, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 6, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 9, 36, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 10, 37, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨3, 16, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 38, 39, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨3, 16, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 40, 41, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 8, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 42, 43, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 26, 35, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 44, 45, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 7, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 9, 47, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨3, 46, 48, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 6, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 10, 50, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨3, 49, 51, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 6, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 11, 53, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨3, 52, 54, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 9, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 11, 56, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨3, 55, 57, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
]
theorem res232NodesA_pre : res232NodesA.all pre829 = true := by decide +kernel
private noncomputable def fA_0 : (Fin 6 → ℝ) → ℝ := fun x => x ⟨0, by omega⟩
private noncomputable def fA_1 : (Fin 6 → ℝ) → ℝ := fun x => x ⟨1, by omega⟩
private noncomputable def fA_2 : (Fin 6 → ℝ) → ℝ := fun x => x ⟨2, by omega⟩
private noncomputable def fA_3 : (Fin 6 → ℝ) → ℝ := fun x => x ⟨3, by omega⟩
private noncomputable def fA_4 : (Fin 6 → ℝ) → ℝ := fun x => x ⟨4, by omega⟩
private noncomputable def fA_5 : (Fin 6 → ℝ) → ℝ := fun x => x ⟨5, by omega⟩
private noncomputable def fA_6 : (Fin 6 → ℝ) → ℝ := fun x => fA_0 x * fA_0 x
private noncomputable def fA_7 : (Fin 6 → ℝ) → ℝ := fun x => fA_1 x * fA_1 x
private noncomputable def fA_8 : (Fin 6 → ℝ) → ℝ := fun x => fA_2 x * fA_2 x
private noncomputable def fA_9 : (Fin 6 → ℝ) → ℝ := fun x => fA_3 x * fA_3 x
private noncomputable def fA_10 : (Fin 6 → ℝ) → ℝ := fun x => fA_4 x * fA_4 x
private noncomputable def fA_11 : (Fin 6 → ℝ) → ℝ := fun x => fA_5 x * fA_5 x
private noncomputable def fA_12 : (Fin 6 → ℝ) → ℝ := fun x => fA_7 x + fA_8 x
private noncomputable def fA_13 : (Fin 6 → ℝ) → ℝ := fun x => fA_12 x - fA_9 x
private noncomputable def fA_14 : (Fin 6 → ℝ) → ℝ := fun x => fA_10 x + fA_13 x
private noncomputable def fA_15 : (Fin 6 → ℝ) → ℝ := fun x => fA_11 x + fA_14 x
private noncomputable def fA_16 : (Fin 6 → ℝ) → ℝ := fun _ => (((((⟨(0 : Int), 0⟩ : QR).n : ℚ) / ((((⟨(0 : Int), 0⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def fA_17 : (Fin 6 → ℝ) → ℝ := fun x => fA_16 x - fA_6 x
private noncomputable def fA_18 : (Fin 6 → ℝ) → ℝ := fun x => fA_15 x + fA_17 x
private noncomputable def fA_19 : (Fin 6 → ℝ) → ℝ := fun x => fA_16 x + fA_18 x
private noncomputable def fA_20 : (Fin 6 → ℝ) → ℝ := fun x => fA_19 x - fA_16 x
private noncomputable def fA_21 : (Fin 6 → ℝ) → ℝ := fun x => fA_10 x + fA_12 x
private noncomputable def fA_22 : (Fin 6 → ℝ) → ℝ := fun x => fA_11 x + fA_21 x
private noncomputable def fA_23 : (Fin 6 → ℝ) → ℝ := fun x => fA_17 x + fA_22 x
private noncomputable def fA_24 : (Fin 6 → ℝ) → ℝ := fun x => fA_23 x - fA_9 x
private noncomputable def fA_25 : (Fin 6 → ℝ) → ℝ := fun x => fA_6 x * fA_9 x
private noncomputable def fA_26 : (Fin 6 → ℝ) → ℝ := fun x => fA_24 x * fA_25 x
private noncomputable def fA_27 : (Fin 6 → ℝ) → ℝ := fun x => fA_6 x + fA_8 x
private noncomputable def fA_28 : (Fin 6 → ℝ) → ℝ := fun x => fA_9 x + fA_27 x
private noncomputable def fA_29 : (Fin 6 → ℝ) → ℝ := fun x => fA_11 x + fA_28 x
private noncomputable def fA_30 : (Fin 6 → ℝ) → ℝ := fun x => fA_16 x - fA_7 x
private noncomputable def fA_31 : (Fin 6 → ℝ) → ℝ := fun x => fA_29 x + fA_30 x
private noncomputable def fA_32 : (Fin 6 → ℝ) → ℝ := fun x => fA_16 x - fA_10 x
private noncomputable def fA_33 : (Fin 6 → ℝ) → ℝ := fun x => fA_31 x + fA_32 x
private noncomputable def fA_34 : (Fin 6 → ℝ) → ℝ := fun x => fA_7 x * fA_10 x
private noncomputable def fA_35 : (Fin 6 → ℝ) → ℝ := fun x => fA_33 x * fA_34 x
private noncomputable def fA_36 : (Fin 6 → ℝ) → ℝ := fun x => fA_6 x + fA_7 x
private noncomputable def fA_37 : (Fin 6 → ℝ) → ℝ := fun x => fA_9 x + fA_36 x
private noncomputable def fA_38 : (Fin 6 → ℝ) → ℝ := fun x => fA_10 x + fA_37 x
private noncomputable def fA_39 : (Fin 6 → ℝ) → ℝ := fun x => fA_16 x - fA_11 x
private noncomputable def fA_40 : (Fin 6 → ℝ) → ℝ := fun x => fA_38 x + fA_39 x
private noncomputable def fA_41 : (Fin 6 → ℝ) → ℝ := fun x => fA_16 x - fA_8 x
private noncomputable def fA_42 : (Fin 6 → ℝ) → ℝ := fun x => fA_40 x + fA_41 x
private noncomputable def fA_43 : (Fin 6 → ℝ) → ℝ := fun x => fA_8 x * fA_11 x
private noncomputable def fA_44 : (Fin 6 → ℝ) → ℝ := fun x => fA_42 x * fA_43 x
private noncomputable def fA_45 : (Fin 6 → ℝ) → ℝ := fun x => fA_26 x + fA_35 x
private noncomputable def fA_46 : (Fin 6 → ℝ) → ℝ := fun x => fA_44 x + fA_45 x
private noncomputable def fA_47 : (Fin 6 → ℝ) → ℝ := fun x => fA_7 x * fA_8 x
private noncomputable def fA_48 : (Fin 6 → ℝ) → ℝ := fun x => fA_9 x * fA_47 x
private noncomputable def fA_49 : (Fin 6 → ℝ) → ℝ := fun x => fA_46 x - fA_48 x
private noncomputable def fA_50 : (Fin 6 → ℝ) → ℝ := fun x => fA_6 x * fA_8 x
private noncomputable def fA_51 : (Fin 6 → ℝ) → ℝ := fun x => fA_10 x * fA_50 x
private noncomputable def fA_52 : (Fin 6 → ℝ) → ℝ := fun x => fA_49 x - fA_51 x
private noncomputable def fA_53 : (Fin 6 → ℝ) → ℝ := fun x => fA_6 x * fA_7 x
private noncomputable def fA_54 : (Fin 6 → ℝ) → ℝ := fun x => fA_11 x * fA_53 x
private noncomputable def fA_55 : (Fin 6 → ℝ) → ℝ := fun x => fA_52 x - fA_54 x
private noncomputable def fA_56 : (Fin 6 → ℝ) → ℝ := fun x => fA_9 x * fA_10 x
private noncomputable def fA_57 : (Fin 6 → ℝ) → ℝ := fun x => fA_11 x * fA_56 x
private noncomputable def fA_58 : (Fin 6 → ℝ) → ℝ := fun x => fA_55 x - fA_57 x
private theorem foldfA_raw : Fold evalFun829 res232NodesA [] = some (fA_58 :: [fA_57, fA_56, fA_55, fA_54, fA_53, fA_52, fA_51, fA_50, fA_49, fA_48, fA_47, fA_46, fA_45, fA_44, fA_43, fA_42, fA_41, fA_40, fA_39, fA_38, fA_37, fA_36, fA_35, fA_34, fA_33, fA_32, fA_31, fA_30, fA_29, fA_28, fA_27, fA_26, fA_25, fA_24, fA_23, fA_22, fA_21, fA_20, fA_19, fA_18, fA_17, fA_16, fA_15, fA_14, fA_13, fA_12, fA_11, fA_10, fA_9, fA_8, fA_7, fA_6, fA_5, fA_4, fA_3, fA_2, fA_1, fA_0]) := by
  dsimp only [res232NodesA]
  refine fold_step232 (f := fA_0) rfl ?_;
  refine fold_step232 (f := fA_1) rfl ?_;
  refine fold_step232 (f := fA_2) rfl ?_;
  refine fold_step232 (f := fA_3) rfl ?_;
  refine fold_step232 (f := fA_4) rfl ?_;
  refine fold_step232 (f := fA_5) rfl ?_;
  refine fold_step232 (f := fA_6) rfl ?_;
  refine fold_step232 (f := fA_7) rfl ?_;
  refine fold_step232 (f := fA_8) rfl ?_;
  refine fold_step232 (f := fA_9) rfl ?_;
  refine fold_step232 (f := fA_10) rfl ?_;
  refine fold_step232 (f := fA_11) rfl ?_;
  refine fold_step232 (f := fA_12) rfl ?_;
  refine fold_step232 (f := fA_13) rfl ?_;
  refine fold_step232 (f := fA_14) rfl ?_;
  refine fold_step232 (f := fA_15) rfl ?_;
  refine fold_step232 (f := fA_16) rfl ?_;
  refine fold_step232 (f := fA_17) rfl ?_;
  refine fold_step232 (f := fA_18) rfl ?_;
  refine fold_step232 (f := fA_19) rfl ?_;
  refine fold_step232 (f := fA_20) rfl ?_;
  refine fold_step232 (f := fA_21) rfl ?_;
  refine fold_step232 (f := fA_22) rfl ?_;
  refine fold_step232 (f := fA_23) rfl ?_;
  refine fold_step232 (f := fA_24) rfl ?_;
  refine fold_step232 (f := fA_25) rfl ?_;
  refine fold_step232 (f := fA_26) rfl ?_;
  refine fold_step232 (f := fA_27) rfl ?_;
  refine fold_step232 (f := fA_28) rfl ?_;
  refine fold_step232 (f := fA_29) rfl ?_;
  refine fold_step232 (f := fA_30) rfl ?_;
  refine fold_step232 (f := fA_31) rfl ?_;
  refine fold_step232 (f := fA_32) rfl ?_;
  refine fold_step232 (f := fA_33) rfl ?_;
  refine fold_step232 (f := fA_34) rfl ?_;
  refine fold_step232 (f := fA_35) rfl ?_;
  refine fold_step232 (f := fA_36) rfl ?_;
  refine fold_step232 (f := fA_37) rfl ?_;
  refine fold_step232 (f := fA_38) rfl ?_;
  refine fold_step232 (f := fA_39) rfl ?_;
  refine fold_step232 (f := fA_40) rfl ?_;
  refine fold_step232 (f := fA_41) rfl ?_;
  refine fold_step232 (f := fA_42) rfl ?_;
  refine fold_step232 (f := fA_43) rfl ?_;
  refine fold_step232 (f := fA_44) rfl ?_;
  refine fold_step232 (f := fA_45) rfl ?_;
  refine fold_step232 (f := fA_46) rfl ?_;
  refine fold_step232 (f := fA_47) rfl ?_;
  refine fold_step232 (f := fA_48) rfl ?_;
  refine fold_step232 (f := fA_49) rfl ?_;
  refine fold_step232 (f := fA_50) rfl ?_;
  refine fold_step232 (f := fA_51) rfl ?_;
  refine fold_step232 (f := fA_52) rfl ?_;
  refine fold_step232 (f := fA_53) rfl ?_;
  refine fold_step232 (f := fA_54) rfl ?_;
  refine fold_step232 (f := fA_55) rfl ?_;
  refine fold_step232 (f := fA_56) rfl ?_;
  refine fold_step232 (f := fA_57) rfl ?_;
  refine fold_step232 (f := fA_58) rfl ?_
  rfl
private theorem fA_root_eq : fA_58 = res232TargetA := by
  funext x
  simp only [fA_0, fA_1, fA_2, fA_3, fA_4, fA_5, fA_6, fA_7, fA_8, fA_9, fA_10, fA_11, fA_12, fA_13, fA_14, fA_15, fA_16, fA_17, fA_18, fA_19, fA_20, fA_21, fA_22, fA_23, fA_24, fA_25, fA_26, fA_27, fA_28, fA_29, fA_30, fA_31, fA_32, fA_33, fA_34, fA_35, fA_36, fA_37, fA_38, fA_39, fA_40, fA_41, fA_42, fA_43, fA_44, fA_45, fA_46, fA_47, fA_48, fA_49, fA_50, fA_51, fA_52, fA_53, fA_54, fA_55, fA_56, fA_57, fA_58, res232TargetA,
    show (⟨0, by omega⟩ : Fin 6) = 0 from rfl, show (⟨1, by omega⟩ : Fin 6) = 1 from rfl, show (⟨2, by omega⟩ : Fin 6) = 2 from rfl, show (⟨3, by omega⟩ : Fin 6) = 3 from rfl, show (⟨4, by omega⟩ : Fin 6) = 4 from rfl, show (⟨5, by omega⟩ : Fin 6) = 5 from rfl]
  norm_num
  all_goals ring

theorem foldA232 : ∃ fs, Fold evalFun829 res232NodesA [] = some (res232TargetA :: fs) := by
  rw [← fA_root_eq]; exact ⟨_, foldfA_raw⟩

theorem leaf232A (lo hi cq wq : Fin 6 → QR)
    (hok : boxOkBN lo hi cq wq = true)
    (hpack : pCheckFuseSymK2 lit7P829 (wp829 ⟨lo, hi, cq, wq, res232NodesA⟩)
      ⟨lo, hi, cq, wq, res232NodesA⟩ = true) :
    ∀ x, (BoxN.mk lo hi).mem x → 0 < res232TargetA x :=
  leaf829_of_packed lo hi cq wq res232NodesA res232NodesA_pre foldA232 hok hpack

/-! ## Target B: -deltaX4 -/

noncomputable def res232TargetB (x : Fin 6 → ℝ) : ℝ :=
  let y1 := x 0; let y2 := x 1; let y3 := x 2; let y4 := x 3; let y5 := x 4; let y6 := x 5
  let x2 := y2 * y2; let x3 := y3 * y3; let x4 := y4 * y4
  98 - ((3969 / 625 : ℝ) * x4 * (-(3969 / 625) + x2 + x3 - x4 + 4 + 4)
    + x2 * 4 * ((3969 / 625) - x2 + x3 + x4 - 4 + 4)
    + x3 * 4 * ((3969 / 625) + x2 - x3 + x4 + 4 - 4)
    - x2 * x3 * x4 - (3969 / 625) * x3 * 4 - (3969 / 625) * x2 * 4 - x4 * 4 * 4)

def res232NodesB : List (NNode 6) := [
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
  ⟨0, 0, 0, ⟨(3969 : Int), 624⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨0, 0, 0, ⟨(4 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 7, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨3, 14, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 13, 15, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 13, 16, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨0, 0, 0, ⟨(0 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨3, 18, 12, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 17, 19, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨3, 20, 18, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 9, 12, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 21, 22, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨3, 12, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 8, 24, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 9, 25, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 18, 26, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 7, 13, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 27, 28, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 7, 12, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨3, 18, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 30, 31, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 9, 32, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 18, 33, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 8, 13, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 34, 35, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 23, 29, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 36, 37, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 7, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 9, 39, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨3, 38, 40, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 8, 12, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 13, 42, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨3, 41, 43, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 7, 12, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 13, 45, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨3, 44, 46, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 9, 13, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 13, 48, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨3, 47, 49, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨0, 0, 0, ⟨(98 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨3, 51, 50, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
]
theorem res232NodesB_pre : res232NodesB.all pre829 = true := by decide +kernel
private noncomputable def fB_0 : (Fin 6 → ℝ) → ℝ := fun x => x ⟨0, by omega⟩
private noncomputable def fB_1 : (Fin 6 → ℝ) → ℝ := fun x => x ⟨1, by omega⟩
private noncomputable def fB_2 : (Fin 6 → ℝ) → ℝ := fun x => x ⟨2, by omega⟩
private noncomputable def fB_3 : (Fin 6 → ℝ) → ℝ := fun x => x ⟨3, by omega⟩
private noncomputable def fB_4 : (Fin 6 → ℝ) → ℝ := fun x => x ⟨4, by omega⟩
private noncomputable def fB_5 : (Fin 6 → ℝ) → ℝ := fun x => x ⟨5, by omega⟩
private noncomputable def fB_6 : (Fin 6 → ℝ) → ℝ := fun x => fB_0 x * fB_0 x
private noncomputable def fB_7 : (Fin 6 → ℝ) → ℝ := fun x => fB_1 x * fB_1 x
private noncomputable def fB_8 : (Fin 6 → ℝ) → ℝ := fun x => fB_2 x * fB_2 x
private noncomputable def fB_9 : (Fin 6 → ℝ) → ℝ := fun x => fB_3 x * fB_3 x
private noncomputable def fB_10 : (Fin 6 → ℝ) → ℝ := fun x => fB_4 x * fB_4 x
private noncomputable def fB_11 : (Fin 6 → ℝ) → ℝ := fun x => fB_5 x * fB_5 x
private noncomputable def fB_12 : (Fin 6 → ℝ) → ℝ := fun _ => (((((⟨(3969 : Int), 624⟩ : QR).n : ℚ) / ((((⟨(3969 : Int), 624⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def fB_13 : (Fin 6 → ℝ) → ℝ := fun _ => (((((⟨(4 : Int), 0⟩ : QR).n : ℚ) / ((((⟨(4 : Int), 0⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def fB_14 : (Fin 6 → ℝ) → ℝ := fun x => fB_7 x + fB_8 x
private noncomputable def fB_15 : (Fin 6 → ℝ) → ℝ := fun x => fB_14 x - fB_9 x
private noncomputable def fB_16 : (Fin 6 → ℝ) → ℝ := fun x => fB_13 x + fB_15 x
private noncomputable def fB_17 : (Fin 6 → ℝ) → ℝ := fun x => fB_13 x + fB_16 x
private noncomputable def fB_18 : (Fin 6 → ℝ) → ℝ := fun _ => (((((⟨(0 : Int), 0⟩ : QR).n : ℚ) / ((((⟨(0 : Int), 0⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def fB_19 : (Fin 6 → ℝ) → ℝ := fun x => fB_18 x - fB_12 x
private noncomputable def fB_20 : (Fin 6 → ℝ) → ℝ := fun x => fB_17 x + fB_19 x
private noncomputable def fB_21 : (Fin 6 → ℝ) → ℝ := fun x => fB_20 x - fB_18 x
private noncomputable def fB_22 : (Fin 6 → ℝ) → ℝ := fun x => fB_9 x * fB_12 x
private noncomputable def fB_23 : (Fin 6 → ℝ) → ℝ := fun x => fB_21 x * fB_22 x
private noncomputable def fB_24 : (Fin 6 → ℝ) → ℝ := fun x => fB_12 x - fB_7 x
private noncomputable def fB_25 : (Fin 6 → ℝ) → ℝ := fun x => fB_8 x + fB_24 x
private noncomputable def fB_26 : (Fin 6 → ℝ) → ℝ := fun x => fB_9 x + fB_25 x
private noncomputable def fB_27 : (Fin 6 → ℝ) → ℝ := fun x => fB_18 x + fB_26 x
private noncomputable def fB_28 : (Fin 6 → ℝ) → ℝ := fun x => fB_7 x * fB_13 x
private noncomputable def fB_29 : (Fin 6 → ℝ) → ℝ := fun x => fB_27 x * fB_28 x
private noncomputable def fB_30 : (Fin 6 → ℝ) → ℝ := fun x => fB_7 x + fB_12 x
private noncomputable def fB_31 : (Fin 6 → ℝ) → ℝ := fun x => fB_18 x - fB_8 x
private noncomputable def fB_32 : (Fin 6 → ℝ) → ℝ := fun x => fB_30 x + fB_31 x
private noncomputable def fB_33 : (Fin 6 → ℝ) → ℝ := fun x => fB_9 x + fB_32 x
private noncomputable def fB_34 : (Fin 6 → ℝ) → ℝ := fun x => fB_18 x + fB_33 x
private noncomputable def fB_35 : (Fin 6 → ℝ) → ℝ := fun x => fB_8 x * fB_13 x
private noncomputable def fB_36 : (Fin 6 → ℝ) → ℝ := fun x => fB_34 x * fB_35 x
private noncomputable def fB_37 : (Fin 6 → ℝ) → ℝ := fun x => fB_23 x + fB_29 x
private noncomputable def fB_38 : (Fin 6 → ℝ) → ℝ := fun x => fB_36 x + fB_37 x
private noncomputable def fB_39 : (Fin 6 → ℝ) → ℝ := fun x => fB_7 x * fB_8 x
private noncomputable def fB_40 : (Fin 6 → ℝ) → ℝ := fun x => fB_9 x * fB_39 x
private noncomputable def fB_41 : (Fin 6 → ℝ) → ℝ := fun x => fB_38 x - fB_40 x
private noncomputable def fB_42 : (Fin 6 → ℝ) → ℝ := fun x => fB_8 x * fB_12 x
private noncomputable def fB_43 : (Fin 6 → ℝ) → ℝ := fun x => fB_13 x * fB_42 x
private noncomputable def fB_44 : (Fin 6 → ℝ) → ℝ := fun x => fB_41 x - fB_43 x
private noncomputable def fB_45 : (Fin 6 → ℝ) → ℝ := fun x => fB_7 x * fB_12 x
private noncomputable def fB_46 : (Fin 6 → ℝ) → ℝ := fun x => fB_13 x * fB_45 x
private noncomputable def fB_47 : (Fin 6 → ℝ) → ℝ := fun x => fB_44 x - fB_46 x
private noncomputable def fB_48 : (Fin 6 → ℝ) → ℝ := fun x => fB_9 x * fB_13 x
private noncomputable def fB_49 : (Fin 6 → ℝ) → ℝ := fun x => fB_13 x * fB_48 x
private noncomputable def fB_50 : (Fin 6 → ℝ) → ℝ := fun x => fB_47 x - fB_49 x
private noncomputable def fB_51 : (Fin 6 → ℝ) → ℝ := fun _ => (((((⟨(98 : Int), 0⟩ : QR).n : ℚ) / ((((⟨(98 : Int), 0⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def fB_52 : (Fin 6 → ℝ) → ℝ := fun x => fB_51 x - fB_50 x
private theorem foldfB_raw : Fold evalFun829 res232NodesB [] = some (fB_52 :: [fB_51, fB_50, fB_49, fB_48, fB_47, fB_46, fB_45, fB_44, fB_43, fB_42, fB_41, fB_40, fB_39, fB_38, fB_37, fB_36, fB_35, fB_34, fB_33, fB_32, fB_31, fB_30, fB_29, fB_28, fB_27, fB_26, fB_25, fB_24, fB_23, fB_22, fB_21, fB_20, fB_19, fB_18, fB_17, fB_16, fB_15, fB_14, fB_13, fB_12, fB_11, fB_10, fB_9, fB_8, fB_7, fB_6, fB_5, fB_4, fB_3, fB_2, fB_1, fB_0]) := by
  dsimp only [res232NodesB]
  refine fold_step232 (f := fB_0) rfl ?_;
  refine fold_step232 (f := fB_1) rfl ?_;
  refine fold_step232 (f := fB_2) rfl ?_;
  refine fold_step232 (f := fB_3) rfl ?_;
  refine fold_step232 (f := fB_4) rfl ?_;
  refine fold_step232 (f := fB_5) rfl ?_;
  refine fold_step232 (f := fB_6) rfl ?_;
  refine fold_step232 (f := fB_7) rfl ?_;
  refine fold_step232 (f := fB_8) rfl ?_;
  refine fold_step232 (f := fB_9) rfl ?_;
  refine fold_step232 (f := fB_10) rfl ?_;
  refine fold_step232 (f := fB_11) rfl ?_;
  refine fold_step232 (f := fB_12) rfl ?_;
  refine fold_step232 (f := fB_13) rfl ?_;
  refine fold_step232 (f := fB_14) rfl ?_;
  refine fold_step232 (f := fB_15) rfl ?_;
  refine fold_step232 (f := fB_16) rfl ?_;
  refine fold_step232 (f := fB_17) rfl ?_;
  refine fold_step232 (f := fB_18) rfl ?_;
  refine fold_step232 (f := fB_19) rfl ?_;
  refine fold_step232 (f := fB_20) rfl ?_;
  refine fold_step232 (f := fB_21) rfl ?_;
  refine fold_step232 (f := fB_22) rfl ?_;
  refine fold_step232 (f := fB_23) rfl ?_;
  refine fold_step232 (f := fB_24) rfl ?_;
  refine fold_step232 (f := fB_25) rfl ?_;
  refine fold_step232 (f := fB_26) rfl ?_;
  refine fold_step232 (f := fB_27) rfl ?_;
  refine fold_step232 (f := fB_28) rfl ?_;
  refine fold_step232 (f := fB_29) rfl ?_;
  refine fold_step232 (f := fB_30) rfl ?_;
  refine fold_step232 (f := fB_31) rfl ?_;
  refine fold_step232 (f := fB_32) rfl ?_;
  refine fold_step232 (f := fB_33) rfl ?_;
  refine fold_step232 (f := fB_34) rfl ?_;
  refine fold_step232 (f := fB_35) rfl ?_;
  refine fold_step232 (f := fB_36) rfl ?_;
  refine fold_step232 (f := fB_37) rfl ?_;
  refine fold_step232 (f := fB_38) rfl ?_;
  refine fold_step232 (f := fB_39) rfl ?_;
  refine fold_step232 (f := fB_40) rfl ?_;
  refine fold_step232 (f := fB_41) rfl ?_;
  refine fold_step232 (f := fB_42) rfl ?_;
  refine fold_step232 (f := fB_43) rfl ?_;
  refine fold_step232 (f := fB_44) rfl ?_;
  refine fold_step232 (f := fB_45) rfl ?_;
  refine fold_step232 (f := fB_46) rfl ?_;
  refine fold_step232 (f := fB_47) rfl ?_;
  refine fold_step232 (f := fB_48) rfl ?_;
  refine fold_step232 (f := fB_49) rfl ?_;
  refine fold_step232 (f := fB_50) rfl ?_;
  refine fold_step232 (f := fB_51) rfl ?_;
  refine fold_step232 (f := fB_52) rfl ?_
  rfl
private theorem fB_root_eq : fB_52 = res232TargetB := by
  funext x
  simp only [fB_0, fB_1, fB_2, fB_3, fB_4, fB_5, fB_6, fB_7, fB_8, fB_9, fB_10, fB_11, fB_12, fB_13, fB_14, fB_15, fB_16, fB_17, fB_18, fB_19, fB_20, fB_21, fB_22, fB_23, fB_24, fB_25, fB_26, fB_27, fB_28, fB_29, fB_30, fB_31, fB_32, fB_33, fB_34, fB_35, fB_36, fB_37, fB_38, fB_39, fB_40, fB_41, fB_42, fB_43, fB_44, fB_45, fB_46, fB_47, fB_48, fB_49, fB_50, fB_51, fB_52, res232TargetB,
    show (⟨0, by omega⟩ : Fin 6) = 0 from rfl, show (⟨1, by omega⟩ : Fin 6) = 1 from rfl, show (⟨2, by omega⟩ : Fin 6) = 2 from rfl, show (⟨3, by omega⟩ : Fin 6) = 3 from rfl, show (⟨4, by omega⟩ : Fin 6) = 4 from rfl, show (⟨5, by omega⟩ : Fin 6) = 5 from rfl]
  norm_num
  all_goals ring

theorem foldB232 : ∃ fs, Fold evalFun829 res232NodesB [] = some (res232TargetB :: fs) := by
  rw [← fB_root_eq]; exact ⟨_, foldfB_raw⟩

theorem leaf232B (lo hi cq wq : Fin 6 → QR)
    (hok : boxOkBN lo hi cq wq = true)
    (hpack : pCheckFuseSymK2 lit7P829 (wp829 ⟨lo, hi, cq, wq, res232NodesB⟩)
      ⟨lo, hi, cq, wq, res232NodesB⟩ = true) :
    ∀ x, (BoxN.mk lo hi).mem x → 0 < res232TargetB x :=
  leaf829_of_packed lo hi cq wq res232NodesB res232NodesB_pre foldB232 hok hpack

/-! ## Combined predicate -/

noncomputable def res232Pred (x : Fin 6 → ℝ) : Prop :=
  (res232TargetA x > 0 ∨ res232TargetB x > 0)

theorem leaf232lA (lo hi cq wq : Fin 6 → QR)
    (hok : boxOkBN lo hi cq wq = true)
    (hpack : pCheckFuseSymK2 lit7P829 (wp829 ⟨lo, hi, cq, wq, res232NodesA⟩)
      ⟨lo, hi, cq, wq, res232NodesA⟩ = true) :
    ∀ x, (BoxN.mk lo hi).mem x → res232Pred x :=
  fun x hx => Or.inl (leaf232A lo hi cq wq hok hpack x hx)

theorem leaf232lB (lo hi cq wq : Fin 6 → QR)
    (hok : boxOkBN lo hi cq wq = true)
    (hpack : pCheckFuseSymK2 lit7P829 (wp829 ⟨lo, hi, cq, wq, res232NodesB⟩)
      ⟨lo, hi, cq, wq, res232NodesB⟩ = true) :
    ∀ x, (BoxN.mk lo hi).mem x → res232Pred x :=
  fun x hx => Or.inr (leaf232B lo hi cq wq hok hpack x hx)

#print axioms leaf232lA
#print axioms leaf232lB

end LP829Res
end NLI6
end Kepler.Text.TaylorSecond
