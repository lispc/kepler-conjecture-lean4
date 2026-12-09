/-
Kepler.Text.TaylorSecond.NLI6.LP829Res.Align607 — lane `lp-v10-residual-w1` (2026-12-09).
Pure-polynomial 5D certificates for LP #115 (`6078657299`):
  targetA = (39709/100)*(D0 - 2*x1*(28224/2500))^2 - ups126*ups135
  targetB = 2*x1*(28224/2500) - D0
over `[2, 63/25]^5`. Bridge (Root607res) closes the statement shape of `lpIneqStatement_115`
via the discriminant identity `4*x1*delta + deltaX4^2 = ups126*ups135` + quadratic monotonicity.
Generated whole-file by `emit_wave607.py`. Trust: no axiom/sorry/admit/native_decide.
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

private theorem fold_step607 {n : Nat} {acc : List ((Fin n → ℝ) → ℝ)} {nd : NNode n}
    {rest : List (NNode n)} {f : (Fin n → ℝ) → ℝ} {out : Option (List ((Fin n → ℝ) → ℝ))}
    (h1 : evalFun829 acc nd = some f) (h2 : Fold evalFun829 rest (f :: acc) = out) :
    Fold evalFun829 (nd :: rest) acc = out := by simp only [Fold, h1, h2]

/-! ## Target A (main certificate) -/

noncomputable def res607TargetA (x : Fin 5 → ℝ) : ℝ :=
  let y1 := x 0; let y2 := x 1; let y3 := x 2
  let y5 := x 3; let y6 := x 4
  let x1 := y1 * y1; let x2 := y2 * y2; let x3 := y3 * y3; let x5 := y5 * y5; let x6 := y6 * y6
  let D0 := -x2 * x3 + x2 * x5 + x3 * x6 - x5 * x6 + x1 * (-x1 + x2 + x3 + x5 + x6)
  let u126 := x1 * (2 * (x2 + x6) - x1) - (x2 - x6) * (x2 - x6)
  let u135 := x1 * (2 * (x3 + x5) - x1) - (x3 - x5) * (x3 - x5)
  (39709 / 100 : ℝ) * (2 * x1 * (28224 / 2500) - D0) * (2 * x1 * (28224 / 2500) - D0) - u126 * u135

def res607NodesA : List (NNode 5) := [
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
  ⟨2, 6, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 8, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 9, 12, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨0, 0, 0, ⟨(0 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 14, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 13, 15, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 6, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 6, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 17, 18, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 7, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 19, 20, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 8, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 14, 22, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 21, 23, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 5, 16, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 24, 25, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 6, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 10, 27, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 28, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 5, 29, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 6, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 31, 31, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 30, 32, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 7, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 10, 34, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 35, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 5, 36, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 7, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 38, 38, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 37, 39, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 33, 40, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨0, 0, 0, ⟨(7056 : Int), 624⟩, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 5, 42, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 10, 43, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 26, 44, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨0, 0, 0, ⟨(39709 : Int), 99⟩, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 45, 45, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 46, 47, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 48, 41, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
]
theorem res607NodesA_pre : res607NodesA.all pre829 = true := by decide +kernel
private noncomputable def fA_0 : (Fin 5 → ℝ) → ℝ := fun x => x ⟨0, by omega⟩
private noncomputable def fA_1 : (Fin 5 → ℝ) → ℝ := fun x => x ⟨1, by omega⟩
private noncomputable def fA_2 : (Fin 5 → ℝ) → ℝ := fun x => x ⟨2, by omega⟩
private noncomputable def fA_3 : (Fin 5 → ℝ) → ℝ := fun x => x ⟨3, by omega⟩
private noncomputable def fA_4 : (Fin 5 → ℝ) → ℝ := fun x => x ⟨4, by omega⟩
private noncomputable def fA_5 : (Fin 5 → ℝ) → ℝ := fun x => fA_0 x * fA_0 x
private noncomputable def fA_6 : (Fin 5 → ℝ) → ℝ := fun x => fA_1 x * fA_1 x
private noncomputable def fA_7 : (Fin 5 → ℝ) → ℝ := fun x => fA_2 x * fA_2 x
private noncomputable def fA_8 : (Fin 5 → ℝ) → ℝ := fun x => fA_3 x * fA_3 x
private noncomputable def fA_9 : (Fin 5 → ℝ) → ℝ := fun x => fA_4 x * fA_4 x
private noncomputable def fA_10 : (Fin 5 → ℝ) → ℝ := fun _ => (((((⟨(2 : Int), 0⟩ : QR).n : ℚ) / ((((⟨(2 : Int), 0⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def fA_11 : (Fin 5 → ℝ) → ℝ := fun x => fA_6 x + fA_7 x
private noncomputable def fA_12 : (Fin 5 → ℝ) → ℝ := fun x => fA_8 x + fA_11 x
private noncomputable def fA_13 : (Fin 5 → ℝ) → ℝ := fun x => fA_9 x + fA_12 x
private noncomputable def fA_14 : (Fin 5 → ℝ) → ℝ := fun _ => (((((⟨(0 : Int), 0⟩ : QR).n : ℚ) / ((((⟨(0 : Int), 0⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def fA_15 : (Fin 5 → ℝ) → ℝ := fun x => fA_14 x - fA_5 x
private noncomputable def fA_16 : (Fin 5 → ℝ) → ℝ := fun x => fA_13 x + fA_15 x
private noncomputable def fA_17 : (Fin 5 → ℝ) → ℝ := fun x => fA_6 x * fA_8 x
private noncomputable def fA_18 : (Fin 5 → ℝ) → ℝ := fun x => fA_6 x * fA_7 x
private noncomputable def fA_19 : (Fin 5 → ℝ) → ℝ := fun x => fA_17 x - fA_18 x
private noncomputable def fA_20 : (Fin 5 → ℝ) → ℝ := fun x => fA_7 x * fA_9 x
private noncomputable def fA_21 : (Fin 5 → ℝ) → ℝ := fun x => fA_19 x + fA_20 x
private noncomputable def fA_22 : (Fin 5 → ℝ) → ℝ := fun x => fA_8 x * fA_9 x
private noncomputable def fA_23 : (Fin 5 → ℝ) → ℝ := fun x => fA_14 x - fA_22 x
private noncomputable def fA_24 : (Fin 5 → ℝ) → ℝ := fun x => fA_21 x + fA_23 x
private noncomputable def fA_25 : (Fin 5 → ℝ) → ℝ := fun x => fA_5 x * fA_16 x
private noncomputable def fA_26 : (Fin 5 → ℝ) → ℝ := fun x => fA_24 x + fA_25 x
private noncomputable def fA_27 : (Fin 5 → ℝ) → ℝ := fun x => fA_6 x + fA_9 x
private noncomputable def fA_28 : (Fin 5 → ℝ) → ℝ := fun x => fA_10 x * fA_27 x
private noncomputable def fA_29 : (Fin 5 → ℝ) → ℝ := fun x => fA_28 x - fA_5 x
private noncomputable def fA_30 : (Fin 5 → ℝ) → ℝ := fun x => fA_5 x * fA_29 x
private noncomputable def fA_31 : (Fin 5 → ℝ) → ℝ := fun x => fA_6 x - fA_9 x
private noncomputable def fA_32 : (Fin 5 → ℝ) → ℝ := fun x => fA_31 x * fA_31 x
private noncomputable def fA_33 : (Fin 5 → ℝ) → ℝ := fun x => fA_30 x - fA_32 x
private noncomputable def fA_34 : (Fin 5 → ℝ) → ℝ := fun x => fA_7 x + fA_8 x
private noncomputable def fA_35 : (Fin 5 → ℝ) → ℝ := fun x => fA_10 x * fA_34 x
private noncomputable def fA_36 : (Fin 5 → ℝ) → ℝ := fun x => fA_35 x - fA_5 x
private noncomputable def fA_37 : (Fin 5 → ℝ) → ℝ := fun x => fA_5 x * fA_36 x
private noncomputable def fA_38 : (Fin 5 → ℝ) → ℝ := fun x => fA_7 x - fA_8 x
private noncomputable def fA_39 : (Fin 5 → ℝ) → ℝ := fun x => fA_38 x * fA_38 x
private noncomputable def fA_40 : (Fin 5 → ℝ) → ℝ := fun x => fA_37 x - fA_39 x
private noncomputable def fA_41 : (Fin 5 → ℝ) → ℝ := fun x => fA_33 x * fA_40 x
private noncomputable def fA_42 : (Fin 5 → ℝ) → ℝ := fun _ => (((((⟨(7056 : Int), 624⟩ : QR).n : ℚ) / ((((⟨(7056 : Int), 624⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def fA_43 : (Fin 5 → ℝ) → ℝ := fun x => fA_5 x * fA_42 x
private noncomputable def fA_44 : (Fin 5 → ℝ) → ℝ := fun x => fA_10 x * fA_43 x
private noncomputable def fA_45 : (Fin 5 → ℝ) → ℝ := fun x => fA_26 x - fA_44 x
private noncomputable def fA_46 : (Fin 5 → ℝ) → ℝ := fun _ => (((((⟨(39709 : Int), 99⟩ : QR).n : ℚ) / ((((⟨(39709 : Int), 99⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def fA_47 : (Fin 5 → ℝ) → ℝ := fun x => fA_45 x * fA_45 x
private noncomputable def fA_48 : (Fin 5 → ℝ) → ℝ := fun x => fA_46 x * fA_47 x
private noncomputable def fA_49 : (Fin 5 → ℝ) → ℝ := fun x => fA_48 x - fA_41 x
private theorem foldfA_raw : Fold evalFun829 res607NodesA [] = some (fA_49 :: [fA_48, fA_47, fA_46, fA_45, fA_44, fA_43, fA_42, fA_41, fA_40, fA_39, fA_38, fA_37, fA_36, fA_35, fA_34, fA_33, fA_32, fA_31, fA_30, fA_29, fA_28, fA_27, fA_26, fA_25, fA_24, fA_23, fA_22, fA_21, fA_20, fA_19, fA_18, fA_17, fA_16, fA_15, fA_14, fA_13, fA_12, fA_11, fA_10, fA_9, fA_8, fA_7, fA_6, fA_5, fA_4, fA_3, fA_2, fA_1, fA_0]) := by
  dsimp only [res607NodesA]
  refine fold_step607 (f := fA_0) rfl ?_;
  refine fold_step607 (f := fA_1) rfl ?_;
  refine fold_step607 (f := fA_2) rfl ?_;
  refine fold_step607 (f := fA_3) rfl ?_;
  refine fold_step607 (f := fA_4) rfl ?_;
  refine fold_step607 (f := fA_5) rfl ?_;
  refine fold_step607 (f := fA_6) rfl ?_;
  refine fold_step607 (f := fA_7) rfl ?_;
  refine fold_step607 (f := fA_8) rfl ?_;
  refine fold_step607 (f := fA_9) rfl ?_;
  refine fold_step607 (f := fA_10) rfl ?_;
  refine fold_step607 (f := fA_11) rfl ?_;
  refine fold_step607 (f := fA_12) rfl ?_;
  refine fold_step607 (f := fA_13) rfl ?_;
  refine fold_step607 (f := fA_14) rfl ?_;
  refine fold_step607 (f := fA_15) rfl ?_;
  refine fold_step607 (f := fA_16) rfl ?_;
  refine fold_step607 (f := fA_17) rfl ?_;
  refine fold_step607 (f := fA_18) rfl ?_;
  refine fold_step607 (f := fA_19) rfl ?_;
  refine fold_step607 (f := fA_20) rfl ?_;
  refine fold_step607 (f := fA_21) rfl ?_;
  refine fold_step607 (f := fA_22) rfl ?_;
  refine fold_step607 (f := fA_23) rfl ?_;
  refine fold_step607 (f := fA_24) rfl ?_;
  refine fold_step607 (f := fA_25) rfl ?_;
  refine fold_step607 (f := fA_26) rfl ?_;
  refine fold_step607 (f := fA_27) rfl ?_;
  refine fold_step607 (f := fA_28) rfl ?_;
  refine fold_step607 (f := fA_29) rfl ?_;
  refine fold_step607 (f := fA_30) rfl ?_;
  refine fold_step607 (f := fA_31) rfl ?_;
  refine fold_step607 (f := fA_32) rfl ?_;
  refine fold_step607 (f := fA_33) rfl ?_;
  refine fold_step607 (f := fA_34) rfl ?_;
  refine fold_step607 (f := fA_35) rfl ?_;
  refine fold_step607 (f := fA_36) rfl ?_;
  refine fold_step607 (f := fA_37) rfl ?_;
  refine fold_step607 (f := fA_38) rfl ?_;
  refine fold_step607 (f := fA_39) rfl ?_;
  refine fold_step607 (f := fA_40) rfl ?_;
  refine fold_step607 (f := fA_41) rfl ?_;
  refine fold_step607 (f := fA_42) rfl ?_;
  refine fold_step607 (f := fA_43) rfl ?_;
  refine fold_step607 (f := fA_44) rfl ?_;
  refine fold_step607 (f := fA_45) rfl ?_;
  refine fold_step607 (f := fA_46) rfl ?_;
  refine fold_step607 (f := fA_47) rfl ?_;
  refine fold_step607 (f := fA_48) rfl ?_;
  refine fold_step607 (f := fA_49) rfl ?_
  rfl
private theorem fA_root_eq : fA_49 = res607TargetA := by
  funext x
  simp only [fA_0, fA_1, fA_2, fA_3, fA_4, fA_5, fA_6, fA_7, fA_8, fA_9, fA_10, fA_11, fA_12, fA_13, fA_14, fA_15, fA_16, fA_17, fA_18, fA_19, fA_20, fA_21, fA_22, fA_23, fA_24, fA_25, fA_26, fA_27, fA_28, fA_29, fA_30, fA_31, fA_32, fA_33, fA_34, fA_35, fA_36, fA_37, fA_38, fA_39, fA_40, fA_41, fA_42, fA_43, fA_44, fA_45, fA_46, fA_47, fA_48, fA_49, res607TargetA,
    show (⟨0, by omega⟩ : Fin 5) = 0 from rfl, show (⟨1, by omega⟩ : Fin 5) = 1 from rfl, show (⟨2, by omega⟩ : Fin 5) = 2 from rfl, show (⟨3, by omega⟩ : Fin 5) = 3 from rfl, show (⟨4, by omega⟩ : Fin 5) = 4 from rfl]
  norm_num
  ring

theorem foldA : ∃ fs, Fold evalFun829 res607NodesA [] = some (res607TargetA :: fs) := by
  rw [← fA_root_eq]; exact ⟨_, foldfA_raw⟩

theorem leaf607A (lo hi cq wq : Fin 5 → QR)
    (hok : boxOkBN lo hi cq wq = true)
    (hpack : pCheckFuseSymK2 lit7P829 (wp829 ⟨lo, hi, cq, wq, res607NodesA⟩)
      ⟨lo, hi, cq, wq, res607NodesA⟩ = true) :
    ∀ x, (BoxN.mk lo hi).mem x → 0 < res607TargetA x :=
  leaf829_of_packed lo hi cq wq res607NodesA res607NodesA_pre foldA hok hpack

/-! ## Target B (sign certificate) -/

noncomputable def res607TargetB (x : Fin 5 → ℝ) : ℝ :=
  let y1 := x 0; let y2 := x 1; let y3 := x 2
  let y5 := x 3; let y6 := x 4
  let x1 := y1 * y1; let x2 := y2 * y2; let x3 := y3 * y3; let x5 := y5 * y5; let x6 := y6 * y6
  let D0 := -x2 * x3 + x2 * x5 + x3 * x6 - x5 * x6 + x1 * (-x1 + x2 + x3 + x5 + x6)
  2 * x1 * (28224 / 2500) - D0

def res607NodesB : List (NNode 5) := [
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
  ⟨2, 6, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 8, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 9, 12, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨0, 0, 0, ⟨(0 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 14, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 13, 15, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 6, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 6, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 17, 18, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 7, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 19, 20, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 8, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 14, 22, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 21, 23, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 5, 16, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 24, 25, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 6, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 10, 27, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 28, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 5, 29, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 6, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 31, 31, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 30, 32, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 7, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 10, 34, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 35, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 5, 36, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 7, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 38, 38, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 37, 39, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 33, 40, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨0, 0, 0, ⟨(7056 : Int), 624⟩, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 5, 42, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 10, 43, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 44, 26, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
]
theorem res607NodesB_pre : res607NodesB.all pre829 = true := by decide +kernel
private noncomputable def fB_0 : (Fin 5 → ℝ) → ℝ := fun x => x ⟨0, by omega⟩
private noncomputable def fB_1 : (Fin 5 → ℝ) → ℝ := fun x => x ⟨1, by omega⟩
private noncomputable def fB_2 : (Fin 5 → ℝ) → ℝ := fun x => x ⟨2, by omega⟩
private noncomputable def fB_3 : (Fin 5 → ℝ) → ℝ := fun x => x ⟨3, by omega⟩
private noncomputable def fB_4 : (Fin 5 → ℝ) → ℝ := fun x => x ⟨4, by omega⟩
private noncomputable def fB_5 : (Fin 5 → ℝ) → ℝ := fun x => fB_0 x * fB_0 x
private noncomputable def fB_6 : (Fin 5 → ℝ) → ℝ := fun x => fB_1 x * fB_1 x
private noncomputable def fB_7 : (Fin 5 → ℝ) → ℝ := fun x => fB_2 x * fB_2 x
private noncomputable def fB_8 : (Fin 5 → ℝ) → ℝ := fun x => fB_3 x * fB_3 x
private noncomputable def fB_9 : (Fin 5 → ℝ) → ℝ := fun x => fB_4 x * fB_4 x
private noncomputable def fB_10 : (Fin 5 → ℝ) → ℝ := fun _ => (((((⟨(2 : Int), 0⟩ : QR).n : ℚ) / ((((⟨(2 : Int), 0⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def fB_11 : (Fin 5 → ℝ) → ℝ := fun x => fB_6 x + fB_7 x
private noncomputable def fB_12 : (Fin 5 → ℝ) → ℝ := fun x => fB_8 x + fB_11 x
private noncomputable def fB_13 : (Fin 5 → ℝ) → ℝ := fun x => fB_9 x + fB_12 x
private noncomputable def fB_14 : (Fin 5 → ℝ) → ℝ := fun _ => (((((⟨(0 : Int), 0⟩ : QR).n : ℚ) / ((((⟨(0 : Int), 0⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def fB_15 : (Fin 5 → ℝ) → ℝ := fun x => fB_14 x - fB_5 x
private noncomputable def fB_16 : (Fin 5 → ℝ) → ℝ := fun x => fB_13 x + fB_15 x
private noncomputable def fB_17 : (Fin 5 → ℝ) → ℝ := fun x => fB_6 x * fB_8 x
private noncomputable def fB_18 : (Fin 5 → ℝ) → ℝ := fun x => fB_6 x * fB_7 x
private noncomputable def fB_19 : (Fin 5 → ℝ) → ℝ := fun x => fB_17 x - fB_18 x
private noncomputable def fB_20 : (Fin 5 → ℝ) → ℝ := fun x => fB_7 x * fB_9 x
private noncomputable def fB_21 : (Fin 5 → ℝ) → ℝ := fun x => fB_19 x + fB_20 x
private noncomputable def fB_22 : (Fin 5 → ℝ) → ℝ := fun x => fB_8 x * fB_9 x
private noncomputable def fB_23 : (Fin 5 → ℝ) → ℝ := fun x => fB_14 x - fB_22 x
private noncomputable def fB_24 : (Fin 5 → ℝ) → ℝ := fun x => fB_21 x + fB_23 x
private noncomputable def fB_25 : (Fin 5 → ℝ) → ℝ := fun x => fB_5 x * fB_16 x
private noncomputable def fB_26 : (Fin 5 → ℝ) → ℝ := fun x => fB_24 x + fB_25 x
private noncomputable def fB_27 : (Fin 5 → ℝ) → ℝ := fun x => fB_6 x + fB_9 x
private noncomputable def fB_28 : (Fin 5 → ℝ) → ℝ := fun x => fB_10 x * fB_27 x
private noncomputable def fB_29 : (Fin 5 → ℝ) → ℝ := fun x => fB_28 x - fB_5 x
private noncomputable def fB_30 : (Fin 5 → ℝ) → ℝ := fun x => fB_5 x * fB_29 x
private noncomputable def fB_31 : (Fin 5 → ℝ) → ℝ := fun x => fB_6 x - fB_9 x
private noncomputable def fB_32 : (Fin 5 → ℝ) → ℝ := fun x => fB_31 x * fB_31 x
private noncomputable def fB_33 : (Fin 5 → ℝ) → ℝ := fun x => fB_30 x - fB_32 x
private noncomputable def fB_34 : (Fin 5 → ℝ) → ℝ := fun x => fB_7 x + fB_8 x
private noncomputable def fB_35 : (Fin 5 → ℝ) → ℝ := fun x => fB_10 x * fB_34 x
private noncomputable def fB_36 : (Fin 5 → ℝ) → ℝ := fun x => fB_35 x - fB_5 x
private noncomputable def fB_37 : (Fin 5 → ℝ) → ℝ := fun x => fB_5 x * fB_36 x
private noncomputable def fB_38 : (Fin 5 → ℝ) → ℝ := fun x => fB_7 x - fB_8 x
private noncomputable def fB_39 : (Fin 5 → ℝ) → ℝ := fun x => fB_38 x * fB_38 x
private noncomputable def fB_40 : (Fin 5 → ℝ) → ℝ := fun x => fB_37 x - fB_39 x
private noncomputable def fB_41 : (Fin 5 → ℝ) → ℝ := fun x => fB_33 x * fB_40 x
private noncomputable def fB_42 : (Fin 5 → ℝ) → ℝ := fun _ => (((((⟨(7056 : Int), 624⟩ : QR).n : ℚ) / ((((⟨(7056 : Int), 624⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def fB_43 : (Fin 5 → ℝ) → ℝ := fun x => fB_5 x * fB_42 x
private noncomputable def fB_44 : (Fin 5 → ℝ) → ℝ := fun x => fB_10 x * fB_43 x
private noncomputable def fB_45 : (Fin 5 → ℝ) → ℝ := fun x => fB_44 x - fB_26 x
private theorem foldfB_raw : Fold evalFun829 res607NodesB [] = some (fB_45 :: [fB_44, fB_43, fB_42, fB_41, fB_40, fB_39, fB_38, fB_37, fB_36, fB_35, fB_34, fB_33, fB_32, fB_31, fB_30, fB_29, fB_28, fB_27, fB_26, fB_25, fB_24, fB_23, fB_22, fB_21, fB_20, fB_19, fB_18, fB_17, fB_16, fB_15, fB_14, fB_13, fB_12, fB_11, fB_10, fB_9, fB_8, fB_7, fB_6, fB_5, fB_4, fB_3, fB_2, fB_1, fB_0]) := by
  dsimp only [res607NodesB]
  refine fold_step607 (f := fB_0) rfl ?_;
  refine fold_step607 (f := fB_1) rfl ?_;
  refine fold_step607 (f := fB_2) rfl ?_;
  refine fold_step607 (f := fB_3) rfl ?_;
  refine fold_step607 (f := fB_4) rfl ?_;
  refine fold_step607 (f := fB_5) rfl ?_;
  refine fold_step607 (f := fB_6) rfl ?_;
  refine fold_step607 (f := fB_7) rfl ?_;
  refine fold_step607 (f := fB_8) rfl ?_;
  refine fold_step607 (f := fB_9) rfl ?_;
  refine fold_step607 (f := fB_10) rfl ?_;
  refine fold_step607 (f := fB_11) rfl ?_;
  refine fold_step607 (f := fB_12) rfl ?_;
  refine fold_step607 (f := fB_13) rfl ?_;
  refine fold_step607 (f := fB_14) rfl ?_;
  refine fold_step607 (f := fB_15) rfl ?_;
  refine fold_step607 (f := fB_16) rfl ?_;
  refine fold_step607 (f := fB_17) rfl ?_;
  refine fold_step607 (f := fB_18) rfl ?_;
  refine fold_step607 (f := fB_19) rfl ?_;
  refine fold_step607 (f := fB_20) rfl ?_;
  refine fold_step607 (f := fB_21) rfl ?_;
  refine fold_step607 (f := fB_22) rfl ?_;
  refine fold_step607 (f := fB_23) rfl ?_;
  refine fold_step607 (f := fB_24) rfl ?_;
  refine fold_step607 (f := fB_25) rfl ?_;
  refine fold_step607 (f := fB_26) rfl ?_;
  refine fold_step607 (f := fB_27) rfl ?_;
  refine fold_step607 (f := fB_28) rfl ?_;
  refine fold_step607 (f := fB_29) rfl ?_;
  refine fold_step607 (f := fB_30) rfl ?_;
  refine fold_step607 (f := fB_31) rfl ?_;
  refine fold_step607 (f := fB_32) rfl ?_;
  refine fold_step607 (f := fB_33) rfl ?_;
  refine fold_step607 (f := fB_34) rfl ?_;
  refine fold_step607 (f := fB_35) rfl ?_;
  refine fold_step607 (f := fB_36) rfl ?_;
  refine fold_step607 (f := fB_37) rfl ?_;
  refine fold_step607 (f := fB_38) rfl ?_;
  refine fold_step607 (f := fB_39) rfl ?_;
  refine fold_step607 (f := fB_40) rfl ?_;
  refine fold_step607 (f := fB_41) rfl ?_;
  refine fold_step607 (f := fB_42) rfl ?_;
  refine fold_step607 (f := fB_43) rfl ?_;
  refine fold_step607 (f := fB_44) rfl ?_;
  refine fold_step607 (f := fB_45) rfl ?_
  rfl
private theorem fB_root_eq : fB_45 = res607TargetB := by
  funext x
  simp only [fB_0, fB_1, fB_2, fB_3, fB_4, fB_5, fB_6, fB_7, fB_8, fB_9, fB_10, fB_11, fB_12, fB_13, fB_14, fB_15, fB_16, fB_17, fB_18, fB_19, fB_20, fB_21, fB_22, fB_23, fB_24, fB_25, fB_26, fB_27, fB_28, fB_29, fB_30, fB_31, fB_32, fB_33, fB_34, fB_35, fB_36, fB_37, fB_38, fB_39, fB_40, fB_41, fB_42, fB_43, fB_44, fB_45, res607TargetB,
    show (⟨0, by omega⟩ : Fin 5) = 0 from rfl, show (⟨1, by omega⟩ : Fin 5) = 1 from rfl, show (⟨2, by omega⟩ : Fin 5) = 2 from rfl, show (⟨3, by omega⟩ : Fin 5) = 3 from rfl, show (⟨4, by omega⟩ : Fin 5) = 4 from rfl]
  norm_num
  ring

theorem foldB : ∃ fs, Fold evalFun829 res607NodesB [] = some (res607TargetB :: fs) := by
  rw [← fB_root_eq]; exact ⟨_, foldfB_raw⟩

theorem leaf607B (lo hi cq wq : Fin 5 → QR)
    (hok : boxOkBN lo hi cq wq = true)
    (hpack : pCheckFuseSymK2 lit7P829 (wp829 ⟨lo, hi, cq, wq, res607NodesB⟩)
      ⟨lo, hi, cq, wq, res607NodesB⟩ = true) :
    ∀ x, (BoxN.mk lo hi).mem x → 0 < res607TargetB x :=
  leaf829_of_packed lo hi cq wq res607NodesB res607NodesB_pre foldB hok hpack

#print axioms leaf607A
#print axioms leaf607B

end LP829Res
end NLI6
end Kepler.Text.TaylorSecond
