/-
Kepler.Text.TaylorSecond.NLI6.LP829Res.Align842 — lane `lp-v10-residual-w1` (2026-12-09).
Two-condition 6D certificates for LP #105 (`8424429938`):
  targetA = delta234 - 98   (delta234 = deltaX(3969/625, y2^2, y3^2, y4^2, 16, 16))
  targetB = -deltaX4
over `[2,63/25]^3 × [301/100,336/100] × [2,63/25]^2`. Tree predicate:
  fun x => 98 < delta234 x ∨ deltaX4 x < 0. Bridge closes `lpIneqStatement_105` shape.
Generated whole-file by `emit_wave842.py`. Trust: no axiom/sorry/admit/native_decide.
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

private theorem fold_step842 {n : Nat} {acc : List ((Fin n → ℝ) → ℝ)} {nd : NNode n}
    {rest : List (NNode n)} {f : (Fin n → ℝ) → ℝ} {out : Option (List ((Fin n → ℝ) → ℝ))}
    (h1 : evalFun829 acc nd = some f) (h2 : Fold evalFun829 rest (f :: acc) = out) :
    Fold evalFun829 (nd :: rest) acc = out := by simp only [Fold, h1, h2]

/-! ## Target A: delta234 - 98 -/

noncomputable def res842TargetA (x : Fin 6 → ℝ) : ℝ :=
  let y1 := x 0; let y2 := x 1; let y3 := x 2; let y4 := x 3; let y5 := x 4; let y6 := x 5
  let x1 := y1 * y1; let x2 := y2 * y2; let x3 := y3 * y3; let x4 := y4 * y4
  let x5 := y5 * y5; let x6 := y6 * y6
  let D0 := -x2 * x3 + x2 * x5 + x3 * x6 - x5 * x6 + x1 * (-x1 + x2 + x3 + x5 + x6)
  let d4 := D0 - 2 * x1 * x4
  let u126 := x1 * (2 * (x2 + x6) - x1) - (x2 - x6) * (x2 - x6)
  let u135 := x1 * (2 * (x3 + x5) - x1) - (x3 - x5) * (x3 - x5)
  (4418 / 1000 : ℝ) * d4 * d4 - u126 * u135

def res842NodesA : List (NNode 6) := [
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
  ⟨0, 0, 0, ⟨(2 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 7, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 10, 13, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 11, 14, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨0, 0, 0, ⟨(0 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨3, 16, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 15, 17, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 7, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 7, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨3, 19, 20, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 8, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 21, 22, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 10, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨3, 16, 24, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 23, 25, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 6, 18, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 26, 27, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 6, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 12, 29, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨3, 28, 30, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 7, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 12, 32, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨3, 33, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 6, 34, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨3, 7, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 36, 36, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨3, 35, 37, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 8, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 12, 39, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨3, 40, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 6, 41, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨3, 8, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 43, 43, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨3, 42, 44, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 38, 45, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨0, 0, 0, ⟨(2209 : Int), 499⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 31, 31, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 47, 48, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨3, 49, 46, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
]
theorem res842NodesA_pre : res842NodesA.all pre829 = true := by decide +kernel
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
private noncomputable def fA_12 : (Fin 6 → ℝ) → ℝ := fun _ => (((((⟨(2 : Int), 0⟩ : QR).n : ℚ) / ((((⟨(2 : Int), 0⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def fA_13 : (Fin 6 → ℝ) → ℝ := fun x => fA_7 x + fA_8 x
private noncomputable def fA_14 : (Fin 6 → ℝ) → ℝ := fun x => fA_10 x + fA_13 x
private noncomputable def fA_15 : (Fin 6 → ℝ) → ℝ := fun x => fA_11 x + fA_14 x
private noncomputable def fA_16 : (Fin 6 → ℝ) → ℝ := fun _ => (((((⟨(0 : Int), 0⟩ : QR).n : ℚ) / ((((⟨(0 : Int), 0⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def fA_17 : (Fin 6 → ℝ) → ℝ := fun x => fA_16 x - fA_6 x
private noncomputable def fA_18 : (Fin 6 → ℝ) → ℝ := fun x => fA_15 x + fA_17 x
private noncomputable def fA_19 : (Fin 6 → ℝ) → ℝ := fun x => fA_7 x * fA_10 x
private noncomputable def fA_20 : (Fin 6 → ℝ) → ℝ := fun x => fA_7 x * fA_8 x
private noncomputable def fA_21 : (Fin 6 → ℝ) → ℝ := fun x => fA_19 x - fA_20 x
private noncomputable def fA_22 : (Fin 6 → ℝ) → ℝ := fun x => fA_8 x * fA_11 x
private noncomputable def fA_23 : (Fin 6 → ℝ) → ℝ := fun x => fA_21 x + fA_22 x
private noncomputable def fA_24 : (Fin 6 → ℝ) → ℝ := fun x => fA_10 x * fA_11 x
private noncomputable def fA_25 : (Fin 6 → ℝ) → ℝ := fun x => fA_16 x - fA_24 x
private noncomputable def fA_26 : (Fin 6 → ℝ) → ℝ := fun x => fA_23 x + fA_25 x
private noncomputable def fA_27 : (Fin 6 → ℝ) → ℝ := fun x => fA_6 x * fA_18 x
private noncomputable def fA_28 : (Fin 6 → ℝ) → ℝ := fun x => fA_26 x + fA_27 x
private noncomputable def fA_29 : (Fin 6 → ℝ) → ℝ := fun x => fA_6 x * fA_9 x
private noncomputable def fA_30 : (Fin 6 → ℝ) → ℝ := fun x => fA_12 x * fA_29 x
private noncomputable def fA_31 : (Fin 6 → ℝ) → ℝ := fun x => fA_28 x - fA_30 x
private noncomputable def fA_32 : (Fin 6 → ℝ) → ℝ := fun x => fA_7 x + fA_11 x
private noncomputable def fA_33 : (Fin 6 → ℝ) → ℝ := fun x => fA_12 x * fA_32 x
private noncomputable def fA_34 : (Fin 6 → ℝ) → ℝ := fun x => fA_33 x - fA_6 x
private noncomputable def fA_35 : (Fin 6 → ℝ) → ℝ := fun x => fA_6 x * fA_34 x
private noncomputable def fA_36 : (Fin 6 → ℝ) → ℝ := fun x => fA_7 x - fA_11 x
private noncomputable def fA_37 : (Fin 6 → ℝ) → ℝ := fun x => fA_36 x * fA_36 x
private noncomputable def fA_38 : (Fin 6 → ℝ) → ℝ := fun x => fA_35 x - fA_37 x
private noncomputable def fA_39 : (Fin 6 → ℝ) → ℝ := fun x => fA_8 x + fA_10 x
private noncomputable def fA_40 : (Fin 6 → ℝ) → ℝ := fun x => fA_12 x * fA_39 x
private noncomputable def fA_41 : (Fin 6 → ℝ) → ℝ := fun x => fA_40 x - fA_6 x
private noncomputable def fA_42 : (Fin 6 → ℝ) → ℝ := fun x => fA_6 x * fA_41 x
private noncomputable def fA_43 : (Fin 6 → ℝ) → ℝ := fun x => fA_8 x - fA_10 x
private noncomputable def fA_44 : (Fin 6 → ℝ) → ℝ := fun x => fA_43 x * fA_43 x
private noncomputable def fA_45 : (Fin 6 → ℝ) → ℝ := fun x => fA_42 x - fA_44 x
private noncomputable def fA_46 : (Fin 6 → ℝ) → ℝ := fun x => fA_38 x * fA_45 x
private noncomputable def fA_47 : (Fin 6 → ℝ) → ℝ := fun _ => (((((⟨(2209 : Int), 499⟩ : QR).n : ℚ) / ((((⟨(2209 : Int), 499⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def fA_48 : (Fin 6 → ℝ) → ℝ := fun x => fA_31 x * fA_31 x
private noncomputable def fA_49 : (Fin 6 → ℝ) → ℝ := fun x => fA_47 x * fA_48 x
private noncomputable def fA_50 : (Fin 6 → ℝ) → ℝ := fun x => fA_49 x - fA_46 x
private theorem foldfA_raw : Fold evalFun829 res842NodesA [] = some (fA_50 :: [fA_49, fA_48, fA_47, fA_46, fA_45, fA_44, fA_43, fA_42, fA_41, fA_40, fA_39, fA_38, fA_37, fA_36, fA_35, fA_34, fA_33, fA_32, fA_31, fA_30, fA_29, fA_28, fA_27, fA_26, fA_25, fA_24, fA_23, fA_22, fA_21, fA_20, fA_19, fA_18, fA_17, fA_16, fA_15, fA_14, fA_13, fA_12, fA_11, fA_10, fA_9, fA_8, fA_7, fA_6, fA_5, fA_4, fA_3, fA_2, fA_1, fA_0]) := by
  dsimp only [res842NodesA]
  refine fold_step842 (f := fA_0) rfl ?_;
  refine fold_step842 (f := fA_1) rfl ?_;
  refine fold_step842 (f := fA_2) rfl ?_;
  refine fold_step842 (f := fA_3) rfl ?_;
  refine fold_step842 (f := fA_4) rfl ?_;
  refine fold_step842 (f := fA_5) rfl ?_;
  refine fold_step842 (f := fA_6) rfl ?_;
  refine fold_step842 (f := fA_7) rfl ?_;
  refine fold_step842 (f := fA_8) rfl ?_;
  refine fold_step842 (f := fA_9) rfl ?_;
  refine fold_step842 (f := fA_10) rfl ?_;
  refine fold_step842 (f := fA_11) rfl ?_;
  refine fold_step842 (f := fA_12) rfl ?_;
  refine fold_step842 (f := fA_13) rfl ?_;
  refine fold_step842 (f := fA_14) rfl ?_;
  refine fold_step842 (f := fA_15) rfl ?_;
  refine fold_step842 (f := fA_16) rfl ?_;
  refine fold_step842 (f := fA_17) rfl ?_;
  refine fold_step842 (f := fA_18) rfl ?_;
  refine fold_step842 (f := fA_19) rfl ?_;
  refine fold_step842 (f := fA_20) rfl ?_;
  refine fold_step842 (f := fA_21) rfl ?_;
  refine fold_step842 (f := fA_22) rfl ?_;
  refine fold_step842 (f := fA_23) rfl ?_;
  refine fold_step842 (f := fA_24) rfl ?_;
  refine fold_step842 (f := fA_25) rfl ?_;
  refine fold_step842 (f := fA_26) rfl ?_;
  refine fold_step842 (f := fA_27) rfl ?_;
  refine fold_step842 (f := fA_28) rfl ?_;
  refine fold_step842 (f := fA_29) rfl ?_;
  refine fold_step842 (f := fA_30) rfl ?_;
  refine fold_step842 (f := fA_31) rfl ?_;
  refine fold_step842 (f := fA_32) rfl ?_;
  refine fold_step842 (f := fA_33) rfl ?_;
  refine fold_step842 (f := fA_34) rfl ?_;
  refine fold_step842 (f := fA_35) rfl ?_;
  refine fold_step842 (f := fA_36) rfl ?_;
  refine fold_step842 (f := fA_37) rfl ?_;
  refine fold_step842 (f := fA_38) rfl ?_;
  refine fold_step842 (f := fA_39) rfl ?_;
  refine fold_step842 (f := fA_40) rfl ?_;
  refine fold_step842 (f := fA_41) rfl ?_;
  refine fold_step842 (f := fA_42) rfl ?_;
  refine fold_step842 (f := fA_43) rfl ?_;
  refine fold_step842 (f := fA_44) rfl ?_;
  refine fold_step842 (f := fA_45) rfl ?_;
  refine fold_step842 (f := fA_46) rfl ?_;
  refine fold_step842 (f := fA_47) rfl ?_;
  refine fold_step842 (f := fA_48) rfl ?_;
  refine fold_step842 (f := fA_49) rfl ?_;
  refine fold_step842 (f := fA_50) rfl ?_
  rfl
private theorem fA_root_eq : fA_50 = res842TargetA := by
  funext x
  simp only [fA_0, fA_1, fA_2, fA_3, fA_4, fA_5, fA_6, fA_7, fA_8, fA_9, fA_10, fA_11, fA_12, fA_13, fA_14, fA_15, fA_16, fA_17, fA_18, fA_19, fA_20, fA_21, fA_22, fA_23, fA_24, fA_25, fA_26, fA_27, fA_28, fA_29, fA_30, fA_31, fA_32, fA_33, fA_34, fA_35, fA_36, fA_37, fA_38, fA_39, fA_40, fA_41, fA_42, fA_43, fA_44, fA_45, fA_46, fA_47, fA_48, fA_49, fA_50, res842TargetA,
    show (⟨0, by omega⟩ : Fin 6) = 0 from rfl, show (⟨1, by omega⟩ : Fin 6) = 1 from rfl, show (⟨2, by omega⟩ : Fin 6) = 2 from rfl, show (⟨3, by omega⟩ : Fin 6) = 3 from rfl, show (⟨4, by omega⟩ : Fin 6) = 4 from rfl, show (⟨5, by omega⟩ : Fin 6) = 5 from rfl]
  norm_num
  all_goals ring

theorem foldA842 : ∃ fs, Fold evalFun829 res842NodesA [] = some (res842TargetA :: fs) := by
  rw [← fA_root_eq]; exact ⟨_, foldfA_raw⟩

theorem leaf842A (lo hi cq wq : Fin 6 → QR)
    (hok : boxOkBN lo hi cq wq = true)
    (hpack : pCheckFuseSymK2 lit7P829 (wp829 ⟨lo, hi, cq, wq, res842NodesA⟩)
      ⟨lo, hi, cq, wq, res842NodesA⟩ = true) :
    ∀ x, (BoxN.mk lo hi).mem x → 0 < res842TargetA x :=
  leaf829_of_packed lo hi cq wq res842NodesA res842NodesA_pre foldA842 hok hpack

/-! ## Combined predicate -/

noncomputable def res842Pred (x : Fin 6 → ℝ) : Prop :=
  (res842TargetA x > 0)

theorem leaf842lA (lo hi cq wq : Fin 6 → QR)
    (hok : boxOkBN lo hi cq wq = true)
    (hpack : pCheckFuseSymK2 lit7P829 (wp829 ⟨lo, hi, cq, wq, res842NodesA⟩)
      ⟨lo, hi, cq, wq, res842NodesA⟩ = true) :
    ∀ x, (BoxN.mk lo hi).mem x → res842Pred x :=
  fun x hx => leaf842A lo hi cq wq hok hpack x hx

#print axioms leaf842lA

end LP829Res
end NLI6
end Kepler.Text.TaylorSecond
