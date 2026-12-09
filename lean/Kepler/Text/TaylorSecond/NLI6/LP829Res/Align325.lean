/-
Kepler.Text.TaylorSecond.NLI6.LP829Res.Align325 — lane `lp-v10-residual-w1` (2026-12-09).
Pure-polynomial 5D certificates for LP #104 (`3253650737`):
  targetS = D0 - 2*x1*(3969/625)                    (sign: d4 ≥ d4hi ≥ 0 on box)
  targetM = 39*(D0 - 2*x1*(3969/625))^2 - ups126*ups135
over `[2,63/25]^4 × [301/100,39/10]`. Bridge (Root325res) closes the statement shape of
`lpIneqStatement_104` via the discriminant identity + monotone |d4| in x4.
Generated whole-file by `emit_wave325.py`. Trust: no axiom/sorry/admit/native_decide.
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

private theorem fold_step325 {n : Nat} {acc : List ((Fin n → ℝ) → ℝ)} {nd : NNode n}
    {rest : List (NNode n)} {f : (Fin n → ℝ) → ℝ} {out : Option (List ((Fin n → ℝ) → ℝ))}
    (h1 : evalFun829 acc nd = some f) (h2 : Fold evalFun829 rest (f :: acc) = out) :
    Fold evalFun829 (nd :: rest) acc = out := by simp only [Fold, h1, h2]

/-! ## Target S (sign) -/

noncomputable def res325TargetS (x : Fin 5 → ℝ) : ℝ :=
  let y1 := x 0; let y2 := x 1; let y3 := x 2
  let y5 := x 3; let y6 := x 4
  let x1 := y1 * y1; let x2 := y2 * y2; let x3 := y3 * y3; let x5 := y5 * y5; let x6 := y6 * y6
  let D0 := -x2 * x3 + x2 * x5 + x3 * x6 - x5 * x6 + x1 * (-x1 + x2 + x3 + x5 + x6)
  D0 - 2 * x1 * (3969 / 625)

def res325NodesS : List (NNode 5) := [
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
  ⟨0, 0, 0, ⟨(3969 : Int), 624⟩, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 5, 42, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 10, 43, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 26, 44, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
]
theorem res325NodesS_pre : res325NodesS.all pre829 = true := by decide +kernel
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
private noncomputable def fS_10 : (Fin 5 → ℝ) → ℝ := fun _ => (((((⟨(2 : Int), 0⟩ : QR).n : ℚ) / ((((⟨(2 : Int), 0⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def fS_11 : (Fin 5 → ℝ) → ℝ := fun x => fS_6 x + fS_7 x
private noncomputable def fS_12 : (Fin 5 → ℝ) → ℝ := fun x => fS_8 x + fS_11 x
private noncomputable def fS_13 : (Fin 5 → ℝ) → ℝ := fun x => fS_9 x + fS_12 x
private noncomputable def fS_14 : (Fin 5 → ℝ) → ℝ := fun _ => (((((⟨(0 : Int), 0⟩ : QR).n : ℚ) / ((((⟨(0 : Int), 0⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def fS_15 : (Fin 5 → ℝ) → ℝ := fun x => fS_14 x - fS_5 x
private noncomputable def fS_16 : (Fin 5 → ℝ) → ℝ := fun x => fS_13 x + fS_15 x
private noncomputable def fS_17 : (Fin 5 → ℝ) → ℝ := fun x => fS_6 x * fS_8 x
private noncomputable def fS_18 : (Fin 5 → ℝ) → ℝ := fun x => fS_6 x * fS_7 x
private noncomputable def fS_19 : (Fin 5 → ℝ) → ℝ := fun x => fS_17 x - fS_18 x
private noncomputable def fS_20 : (Fin 5 → ℝ) → ℝ := fun x => fS_7 x * fS_9 x
private noncomputable def fS_21 : (Fin 5 → ℝ) → ℝ := fun x => fS_19 x + fS_20 x
private noncomputable def fS_22 : (Fin 5 → ℝ) → ℝ := fun x => fS_8 x * fS_9 x
private noncomputable def fS_23 : (Fin 5 → ℝ) → ℝ := fun x => fS_14 x - fS_22 x
private noncomputable def fS_24 : (Fin 5 → ℝ) → ℝ := fun x => fS_21 x + fS_23 x
private noncomputable def fS_25 : (Fin 5 → ℝ) → ℝ := fun x => fS_5 x * fS_16 x
private noncomputable def fS_26 : (Fin 5 → ℝ) → ℝ := fun x => fS_24 x + fS_25 x
private noncomputable def fS_27 : (Fin 5 → ℝ) → ℝ := fun x => fS_6 x + fS_9 x
private noncomputable def fS_28 : (Fin 5 → ℝ) → ℝ := fun x => fS_10 x * fS_27 x
private noncomputable def fS_29 : (Fin 5 → ℝ) → ℝ := fun x => fS_28 x - fS_5 x
private noncomputable def fS_30 : (Fin 5 → ℝ) → ℝ := fun x => fS_5 x * fS_29 x
private noncomputable def fS_31 : (Fin 5 → ℝ) → ℝ := fun x => fS_6 x - fS_9 x
private noncomputable def fS_32 : (Fin 5 → ℝ) → ℝ := fun x => fS_31 x * fS_31 x
private noncomputable def fS_33 : (Fin 5 → ℝ) → ℝ := fun x => fS_30 x - fS_32 x
private noncomputable def fS_34 : (Fin 5 → ℝ) → ℝ := fun x => fS_7 x + fS_8 x
private noncomputable def fS_35 : (Fin 5 → ℝ) → ℝ := fun x => fS_10 x * fS_34 x
private noncomputable def fS_36 : (Fin 5 → ℝ) → ℝ := fun x => fS_35 x - fS_5 x
private noncomputable def fS_37 : (Fin 5 → ℝ) → ℝ := fun x => fS_5 x * fS_36 x
private noncomputable def fS_38 : (Fin 5 → ℝ) → ℝ := fun x => fS_7 x - fS_8 x
private noncomputable def fS_39 : (Fin 5 → ℝ) → ℝ := fun x => fS_38 x * fS_38 x
private noncomputable def fS_40 : (Fin 5 → ℝ) → ℝ := fun x => fS_37 x - fS_39 x
private noncomputable def fS_41 : (Fin 5 → ℝ) → ℝ := fun x => fS_33 x * fS_40 x
private noncomputable def fS_42 : (Fin 5 → ℝ) → ℝ := fun _ => (((((⟨(3969 : Int), 624⟩ : QR).n : ℚ) / ((((⟨(3969 : Int), 624⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def fS_43 : (Fin 5 → ℝ) → ℝ := fun x => fS_5 x * fS_42 x
private noncomputable def fS_44 : (Fin 5 → ℝ) → ℝ := fun x => fS_10 x * fS_43 x
private noncomputable def fS_45 : (Fin 5 → ℝ) → ℝ := fun x => fS_26 x - fS_44 x
private theorem foldfS_raw : Fold evalFun829 res325NodesS [] = some (fS_45 :: [fS_44, fS_43, fS_42, fS_41, fS_40, fS_39, fS_38, fS_37, fS_36, fS_35, fS_34, fS_33, fS_32, fS_31, fS_30, fS_29, fS_28, fS_27, fS_26, fS_25, fS_24, fS_23, fS_22, fS_21, fS_20, fS_19, fS_18, fS_17, fS_16, fS_15, fS_14, fS_13, fS_12, fS_11, fS_10, fS_9, fS_8, fS_7, fS_6, fS_5, fS_4, fS_3, fS_2, fS_1, fS_0]) := by
  dsimp only [res325NodesS]
  refine fold_step325 (f := fS_0) rfl ?_;
  refine fold_step325 (f := fS_1) rfl ?_;
  refine fold_step325 (f := fS_2) rfl ?_;
  refine fold_step325 (f := fS_3) rfl ?_;
  refine fold_step325 (f := fS_4) rfl ?_;
  refine fold_step325 (f := fS_5) rfl ?_;
  refine fold_step325 (f := fS_6) rfl ?_;
  refine fold_step325 (f := fS_7) rfl ?_;
  refine fold_step325 (f := fS_8) rfl ?_;
  refine fold_step325 (f := fS_9) rfl ?_;
  refine fold_step325 (f := fS_10) rfl ?_;
  refine fold_step325 (f := fS_11) rfl ?_;
  refine fold_step325 (f := fS_12) rfl ?_;
  refine fold_step325 (f := fS_13) rfl ?_;
  refine fold_step325 (f := fS_14) rfl ?_;
  refine fold_step325 (f := fS_15) rfl ?_;
  refine fold_step325 (f := fS_16) rfl ?_;
  refine fold_step325 (f := fS_17) rfl ?_;
  refine fold_step325 (f := fS_18) rfl ?_;
  refine fold_step325 (f := fS_19) rfl ?_;
  refine fold_step325 (f := fS_20) rfl ?_;
  refine fold_step325 (f := fS_21) rfl ?_;
  refine fold_step325 (f := fS_22) rfl ?_;
  refine fold_step325 (f := fS_23) rfl ?_;
  refine fold_step325 (f := fS_24) rfl ?_;
  refine fold_step325 (f := fS_25) rfl ?_;
  refine fold_step325 (f := fS_26) rfl ?_;
  refine fold_step325 (f := fS_27) rfl ?_;
  refine fold_step325 (f := fS_28) rfl ?_;
  refine fold_step325 (f := fS_29) rfl ?_;
  refine fold_step325 (f := fS_30) rfl ?_;
  refine fold_step325 (f := fS_31) rfl ?_;
  refine fold_step325 (f := fS_32) rfl ?_;
  refine fold_step325 (f := fS_33) rfl ?_;
  refine fold_step325 (f := fS_34) rfl ?_;
  refine fold_step325 (f := fS_35) rfl ?_;
  refine fold_step325 (f := fS_36) rfl ?_;
  refine fold_step325 (f := fS_37) rfl ?_;
  refine fold_step325 (f := fS_38) rfl ?_;
  refine fold_step325 (f := fS_39) rfl ?_;
  refine fold_step325 (f := fS_40) rfl ?_;
  refine fold_step325 (f := fS_41) rfl ?_;
  refine fold_step325 (f := fS_42) rfl ?_;
  refine fold_step325 (f := fS_43) rfl ?_;
  refine fold_step325 (f := fS_44) rfl ?_;
  refine fold_step325 (f := fS_45) rfl ?_
  rfl
private theorem fS_root_eq : fS_45 = res325TargetS := by
  funext x
  simp only [fS_0, fS_1, fS_2, fS_3, fS_4, fS_5, fS_6, fS_7, fS_8, fS_9, fS_10, fS_11, fS_12, fS_13, fS_14, fS_15, fS_16, fS_17, fS_18, fS_19, fS_20, fS_21, fS_22, fS_23, fS_24, fS_25, fS_26, fS_27, fS_28, fS_29, fS_30, fS_31, fS_32, fS_33, fS_34, fS_35, fS_36, fS_37, fS_38, fS_39, fS_40, fS_41, fS_42, fS_43, fS_44, fS_45, res325TargetS,
    show (⟨0, by omega⟩ : Fin 5) = 0 from rfl, show (⟨1, by omega⟩ : Fin 5) = 1 from rfl, show (⟨2, by omega⟩ : Fin 5) = 2 from rfl, show (⟨3, by omega⟩ : Fin 5) = 3 from rfl, show (⟨4, by omega⟩ : Fin 5) = 4 from rfl]
  norm_num
  all_goals ring

theorem foldS : ∃ fs, Fold evalFun829 res325NodesS [] = some (res325TargetS :: fs) := by
  rw [← fS_root_eq]; exact ⟨_, foldfS_raw⟩

theorem leaf325S (lo hi cq wq : Fin 5 → QR)
    (hok : boxOkBN lo hi cq wq = true)
    (hpack : pCheckFuseSymK2 lit7P829 (wp829 ⟨lo, hi, cq, wq, res325NodesS⟩)
      ⟨lo, hi, cq, wq, res325NodesS⟩ = true) :
    ∀ x, (BoxN.mk lo hi).mem x → 0 < res325TargetS x :=
  leaf829_of_packed lo hi cq wq res325NodesS res325NodesS_pre foldS hok hpack

/-! ## Target M (main) -/

noncomputable def res325TargetM (x : Fin 5 → ℝ) : ℝ :=
  let y1 := x 0; let y2 := x 1; let y3 := x 2
  let y5 := x 3; let y6 := x 4
  let x1 := y1 * y1; let x2 := y2 * y2; let x3 := y3 * y3; let x5 := y5 * y5; let x6 := y6 * y6
  let D0 := -x2 * x3 + x2 * x5 + x3 * x6 - x5 * x6 + x1 * (-x1 + x2 + x3 + x5 + x6)
  let u126 := x1 * (2 * (x2 + x6) - x1) - (x2 - x6) * (x2 - x6)
  let u135 := x1 * (2 * (x3 + x5) - x1) - (x3 - x5) * (x3 - x5)
  (39 : ℝ) * (D0 - 2 * x1 * (3969 / 625)) * (D0 - 2 * x1 * (3969 / 625)) - u126 * u135

def res325NodesM : List (NNode 5) := [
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
  ⟨0, 0, 0, ⟨(3969 : Int), 624⟩, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 5, 42, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 10, 43, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 26, 44, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨0, 0, 0, ⟨(39 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 45, 45, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 46, 47, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 48, 41, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
]
theorem res325NodesM_pre : res325NodesM.all pre829 = true := by decide +kernel
private noncomputable def fM_0 : (Fin 5 → ℝ) → ℝ := fun x => x ⟨0, by omega⟩
private noncomputable def fM_1 : (Fin 5 → ℝ) → ℝ := fun x => x ⟨1, by omega⟩
private noncomputable def fM_2 : (Fin 5 → ℝ) → ℝ := fun x => x ⟨2, by omega⟩
private noncomputable def fM_3 : (Fin 5 → ℝ) → ℝ := fun x => x ⟨3, by omega⟩
private noncomputable def fM_4 : (Fin 5 → ℝ) → ℝ := fun x => x ⟨4, by omega⟩
private noncomputable def fM_5 : (Fin 5 → ℝ) → ℝ := fun x => fM_0 x * fM_0 x
private noncomputable def fM_6 : (Fin 5 → ℝ) → ℝ := fun x => fM_1 x * fM_1 x
private noncomputable def fM_7 : (Fin 5 → ℝ) → ℝ := fun x => fM_2 x * fM_2 x
private noncomputable def fM_8 : (Fin 5 → ℝ) → ℝ := fun x => fM_3 x * fM_3 x
private noncomputable def fM_9 : (Fin 5 → ℝ) → ℝ := fun x => fM_4 x * fM_4 x
private noncomputable def fM_10 : (Fin 5 → ℝ) → ℝ := fun _ => (((((⟨(2 : Int), 0⟩ : QR).n : ℚ) / ((((⟨(2 : Int), 0⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def fM_11 : (Fin 5 → ℝ) → ℝ := fun x => fM_6 x + fM_7 x
private noncomputable def fM_12 : (Fin 5 → ℝ) → ℝ := fun x => fM_8 x + fM_11 x
private noncomputable def fM_13 : (Fin 5 → ℝ) → ℝ := fun x => fM_9 x + fM_12 x
private noncomputable def fM_14 : (Fin 5 → ℝ) → ℝ := fun _ => (((((⟨(0 : Int), 0⟩ : QR).n : ℚ) / ((((⟨(0 : Int), 0⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def fM_15 : (Fin 5 → ℝ) → ℝ := fun x => fM_14 x - fM_5 x
private noncomputable def fM_16 : (Fin 5 → ℝ) → ℝ := fun x => fM_13 x + fM_15 x
private noncomputable def fM_17 : (Fin 5 → ℝ) → ℝ := fun x => fM_6 x * fM_8 x
private noncomputable def fM_18 : (Fin 5 → ℝ) → ℝ := fun x => fM_6 x * fM_7 x
private noncomputable def fM_19 : (Fin 5 → ℝ) → ℝ := fun x => fM_17 x - fM_18 x
private noncomputable def fM_20 : (Fin 5 → ℝ) → ℝ := fun x => fM_7 x * fM_9 x
private noncomputable def fM_21 : (Fin 5 → ℝ) → ℝ := fun x => fM_19 x + fM_20 x
private noncomputable def fM_22 : (Fin 5 → ℝ) → ℝ := fun x => fM_8 x * fM_9 x
private noncomputable def fM_23 : (Fin 5 → ℝ) → ℝ := fun x => fM_14 x - fM_22 x
private noncomputable def fM_24 : (Fin 5 → ℝ) → ℝ := fun x => fM_21 x + fM_23 x
private noncomputable def fM_25 : (Fin 5 → ℝ) → ℝ := fun x => fM_5 x * fM_16 x
private noncomputable def fM_26 : (Fin 5 → ℝ) → ℝ := fun x => fM_24 x + fM_25 x
private noncomputable def fM_27 : (Fin 5 → ℝ) → ℝ := fun x => fM_6 x + fM_9 x
private noncomputable def fM_28 : (Fin 5 → ℝ) → ℝ := fun x => fM_10 x * fM_27 x
private noncomputable def fM_29 : (Fin 5 → ℝ) → ℝ := fun x => fM_28 x - fM_5 x
private noncomputable def fM_30 : (Fin 5 → ℝ) → ℝ := fun x => fM_5 x * fM_29 x
private noncomputable def fM_31 : (Fin 5 → ℝ) → ℝ := fun x => fM_6 x - fM_9 x
private noncomputable def fM_32 : (Fin 5 → ℝ) → ℝ := fun x => fM_31 x * fM_31 x
private noncomputable def fM_33 : (Fin 5 → ℝ) → ℝ := fun x => fM_30 x - fM_32 x
private noncomputable def fM_34 : (Fin 5 → ℝ) → ℝ := fun x => fM_7 x + fM_8 x
private noncomputable def fM_35 : (Fin 5 → ℝ) → ℝ := fun x => fM_10 x * fM_34 x
private noncomputable def fM_36 : (Fin 5 → ℝ) → ℝ := fun x => fM_35 x - fM_5 x
private noncomputable def fM_37 : (Fin 5 → ℝ) → ℝ := fun x => fM_5 x * fM_36 x
private noncomputable def fM_38 : (Fin 5 → ℝ) → ℝ := fun x => fM_7 x - fM_8 x
private noncomputable def fM_39 : (Fin 5 → ℝ) → ℝ := fun x => fM_38 x * fM_38 x
private noncomputable def fM_40 : (Fin 5 → ℝ) → ℝ := fun x => fM_37 x - fM_39 x
private noncomputable def fM_41 : (Fin 5 → ℝ) → ℝ := fun x => fM_33 x * fM_40 x
private noncomputable def fM_42 : (Fin 5 → ℝ) → ℝ := fun _ => (((((⟨(3969 : Int), 624⟩ : QR).n : ℚ) / ((((⟨(3969 : Int), 624⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def fM_43 : (Fin 5 → ℝ) → ℝ := fun x => fM_5 x * fM_42 x
private noncomputable def fM_44 : (Fin 5 → ℝ) → ℝ := fun x => fM_10 x * fM_43 x
private noncomputable def fM_45 : (Fin 5 → ℝ) → ℝ := fun x => fM_26 x - fM_44 x
private noncomputable def fM_46 : (Fin 5 → ℝ) → ℝ := fun _ => (((((⟨(39 : Int), 0⟩ : QR).n : ℚ) / ((((⟨(39 : Int), 0⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def fM_47 : (Fin 5 → ℝ) → ℝ := fun x => fM_45 x * fM_45 x
private noncomputable def fM_48 : (Fin 5 → ℝ) → ℝ := fun x => fM_46 x * fM_47 x
private noncomputable def fM_49 : (Fin 5 → ℝ) → ℝ := fun x => fM_48 x - fM_41 x
private theorem foldfM_raw : Fold evalFun829 res325NodesM [] = some (fM_49 :: [fM_48, fM_47, fM_46, fM_45, fM_44, fM_43, fM_42, fM_41, fM_40, fM_39, fM_38, fM_37, fM_36, fM_35, fM_34, fM_33, fM_32, fM_31, fM_30, fM_29, fM_28, fM_27, fM_26, fM_25, fM_24, fM_23, fM_22, fM_21, fM_20, fM_19, fM_18, fM_17, fM_16, fM_15, fM_14, fM_13, fM_12, fM_11, fM_10, fM_9, fM_8, fM_7, fM_6, fM_5, fM_4, fM_3, fM_2, fM_1, fM_0]) := by
  dsimp only [res325NodesM]
  refine fold_step325 (f := fM_0) rfl ?_;
  refine fold_step325 (f := fM_1) rfl ?_;
  refine fold_step325 (f := fM_2) rfl ?_;
  refine fold_step325 (f := fM_3) rfl ?_;
  refine fold_step325 (f := fM_4) rfl ?_;
  refine fold_step325 (f := fM_5) rfl ?_;
  refine fold_step325 (f := fM_6) rfl ?_;
  refine fold_step325 (f := fM_7) rfl ?_;
  refine fold_step325 (f := fM_8) rfl ?_;
  refine fold_step325 (f := fM_9) rfl ?_;
  refine fold_step325 (f := fM_10) rfl ?_;
  refine fold_step325 (f := fM_11) rfl ?_;
  refine fold_step325 (f := fM_12) rfl ?_;
  refine fold_step325 (f := fM_13) rfl ?_;
  refine fold_step325 (f := fM_14) rfl ?_;
  refine fold_step325 (f := fM_15) rfl ?_;
  refine fold_step325 (f := fM_16) rfl ?_;
  refine fold_step325 (f := fM_17) rfl ?_;
  refine fold_step325 (f := fM_18) rfl ?_;
  refine fold_step325 (f := fM_19) rfl ?_;
  refine fold_step325 (f := fM_20) rfl ?_;
  refine fold_step325 (f := fM_21) rfl ?_;
  refine fold_step325 (f := fM_22) rfl ?_;
  refine fold_step325 (f := fM_23) rfl ?_;
  refine fold_step325 (f := fM_24) rfl ?_;
  refine fold_step325 (f := fM_25) rfl ?_;
  refine fold_step325 (f := fM_26) rfl ?_;
  refine fold_step325 (f := fM_27) rfl ?_;
  refine fold_step325 (f := fM_28) rfl ?_;
  refine fold_step325 (f := fM_29) rfl ?_;
  refine fold_step325 (f := fM_30) rfl ?_;
  refine fold_step325 (f := fM_31) rfl ?_;
  refine fold_step325 (f := fM_32) rfl ?_;
  refine fold_step325 (f := fM_33) rfl ?_;
  refine fold_step325 (f := fM_34) rfl ?_;
  refine fold_step325 (f := fM_35) rfl ?_;
  refine fold_step325 (f := fM_36) rfl ?_;
  refine fold_step325 (f := fM_37) rfl ?_;
  refine fold_step325 (f := fM_38) rfl ?_;
  refine fold_step325 (f := fM_39) rfl ?_;
  refine fold_step325 (f := fM_40) rfl ?_;
  refine fold_step325 (f := fM_41) rfl ?_;
  refine fold_step325 (f := fM_42) rfl ?_;
  refine fold_step325 (f := fM_43) rfl ?_;
  refine fold_step325 (f := fM_44) rfl ?_;
  refine fold_step325 (f := fM_45) rfl ?_;
  refine fold_step325 (f := fM_46) rfl ?_;
  refine fold_step325 (f := fM_47) rfl ?_;
  refine fold_step325 (f := fM_48) rfl ?_;
  refine fold_step325 (f := fM_49) rfl ?_
  rfl
private theorem fM_root_eq : fM_49 = res325TargetM := by
  funext x
  simp only [fM_0, fM_1, fM_2, fM_3, fM_4, fM_5, fM_6, fM_7, fM_8, fM_9, fM_10, fM_11, fM_12, fM_13, fM_14, fM_15, fM_16, fM_17, fM_18, fM_19, fM_20, fM_21, fM_22, fM_23, fM_24, fM_25, fM_26, fM_27, fM_28, fM_29, fM_30, fM_31, fM_32, fM_33, fM_34, fM_35, fM_36, fM_37, fM_38, fM_39, fM_40, fM_41, fM_42, fM_43, fM_44, fM_45, fM_46, fM_47, fM_48, fM_49, res325TargetM,
    show (⟨0, by omega⟩ : Fin 5) = 0 from rfl, show (⟨1, by omega⟩ : Fin 5) = 1 from rfl, show (⟨2, by omega⟩ : Fin 5) = 2 from rfl, show (⟨3, by omega⟩ : Fin 5) = 3 from rfl, show (⟨4, by omega⟩ : Fin 5) = 4 from rfl]
  norm_num
  all_goals ring

theorem foldM : ∃ fs, Fold evalFun829 res325NodesM [] = some (res325TargetM :: fs) := by
  rw [← fM_root_eq]; exact ⟨_, foldfM_raw⟩

theorem leaf325M (lo hi cq wq : Fin 5 → QR)
    (hok : boxOkBN lo hi cq wq = true)
    (hpack : pCheckFuseSymK2 lit7P829 (wp829 ⟨lo, hi, cq, wq, res325NodesM⟩)
      ⟨lo, hi, cq, wq, res325NodesM⟩ = true) :
    ∀ x, (BoxN.mk lo hi).mem x → 0 < res325TargetM x :=
  leaf829_of_packed lo hi cq wq res325NodesM res325NodesM_pre foldM hok hpack

#print axioms leaf325S
#print axioms leaf325M

end LP829Res
end NLI6
end Kepler.Text.TaylorSecond
