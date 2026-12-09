/-
Kepler.Text.TaylorSecond.NLI6.LP829Res.AlignGate — lane `lp-v10-residual-w1` (2026-12-09).
Pure-polynomial 5D certificates for LP #122 (`3287695934`, y4' bound gate):
  targetS = 2*x1*(3969/625) - D0                (delta decreasing in x4 on box)
  targetM = x1*(3969/625)^2 - (3969/625)*D0 - C (= -delta(x4lo))
over `[437/100,126/25] × [2,63/25]^4`. delta(x4) = C + D0*x4 - x1*x4^2 is concave with
vertex ≤ 3969/625 (sign cert), so delta ≤ delta(x4lo) < 0 on the whole gate box.
Generated whole-file by `emit_wave_gate.py`. Trust: no axiom/sorry/admit/native_decide.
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

private theorem fold_stepGate {n : Nat} {acc : List ((Fin n → ℝ) → ℝ)} {nd : NNode n}
    {rest : List (NNode n)} {f : (Fin n → ℝ) → ℝ} {out : Option (List ((Fin n → ℝ) → ℝ))}
    (h1 : evalFun829 acc nd = some f) (h2 : Fold evalFun829 rest (f :: acc) = out) :
    Fold evalFun829 (nd :: rest) acc = out := by simp only [Fold, h1, h2]

/-! ## Target S (sign) -/

noncomputable def resGateTargetS (x : Fin 5 → ℝ) : ℝ :=
  let y1 := x 0; let y2 := x 1; let y3 := x 2; let y5 := x 3; let y6 := x 4
  let x1 := y1 * y1; let x2 := y2 * y2; let x3 := y3 * y3; let x5 := y5 * y5; let x6 := y6 * y6
  let D0 := -x2 * x3 + x2 * x5 + x3 * x6 - x5 * x6 + x1 * (-x1 + x2 + x3 + x5 + x6)
  2 * x1 * (3969 / 625) - D0

def resGateNodesS : List (NNode 5) := [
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
  ⟨0, 0, 0, ⟨(3969 : Int), 624⟩, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 5, 27, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 10, 28, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 29, 26, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
]
theorem resGateNodesS_pre : resGateNodesS.all pre829 = true := by decide +kernel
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
private noncomputable def fS_27 : (Fin 5 → ℝ) → ℝ := fun _ => (((((⟨(3969 : Int), 624⟩ : QR).n : ℚ) / ((((⟨(3969 : Int), 624⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def fS_28 : (Fin 5 → ℝ) → ℝ := fun x => fS_5 x * fS_27 x
private noncomputable def fS_29 : (Fin 5 → ℝ) → ℝ := fun x => fS_10 x * fS_28 x
private noncomputable def fS_30 : (Fin 5 → ℝ) → ℝ := fun x => fS_29 x - fS_26 x
private theorem foldGateS_raw : Fold evalFun829 resGateNodesS [] = some (fS_30 :: [fS_29, fS_28, fS_27, fS_26, fS_25, fS_24, fS_23, fS_22, fS_21, fS_20, fS_19, fS_18, fS_17, fS_16, fS_15, fS_14, fS_13, fS_12, fS_11, fS_10, fS_9, fS_8, fS_7, fS_6, fS_5, fS_4, fS_3, fS_2, fS_1, fS_0]) := by
  dsimp only [resGateNodesS]
  refine fold_stepGate (f := fS_0) rfl ?_;
  refine fold_stepGate (f := fS_1) rfl ?_;
  refine fold_stepGate (f := fS_2) rfl ?_;
  refine fold_stepGate (f := fS_3) rfl ?_;
  refine fold_stepGate (f := fS_4) rfl ?_;
  refine fold_stepGate (f := fS_5) rfl ?_;
  refine fold_stepGate (f := fS_6) rfl ?_;
  refine fold_stepGate (f := fS_7) rfl ?_;
  refine fold_stepGate (f := fS_8) rfl ?_;
  refine fold_stepGate (f := fS_9) rfl ?_;
  refine fold_stepGate (f := fS_10) rfl ?_;
  refine fold_stepGate (f := fS_11) rfl ?_;
  refine fold_stepGate (f := fS_12) rfl ?_;
  refine fold_stepGate (f := fS_13) rfl ?_;
  refine fold_stepGate (f := fS_14) rfl ?_;
  refine fold_stepGate (f := fS_15) rfl ?_;
  refine fold_stepGate (f := fS_16) rfl ?_;
  refine fold_stepGate (f := fS_17) rfl ?_;
  refine fold_stepGate (f := fS_18) rfl ?_;
  refine fold_stepGate (f := fS_19) rfl ?_;
  refine fold_stepGate (f := fS_20) rfl ?_;
  refine fold_stepGate (f := fS_21) rfl ?_;
  refine fold_stepGate (f := fS_22) rfl ?_;
  refine fold_stepGate (f := fS_23) rfl ?_;
  refine fold_stepGate (f := fS_24) rfl ?_;
  refine fold_stepGate (f := fS_25) rfl ?_;
  refine fold_stepGate (f := fS_26) rfl ?_;
  refine fold_stepGate (f := fS_27) rfl ?_;
  refine fold_stepGate (f := fS_28) rfl ?_;
  refine fold_stepGate (f := fS_29) rfl ?_;
  refine fold_stepGate (f := fS_30) rfl ?_
  rfl
private theorem fSGate_root_eq : fS_30 = resGateTargetS := by
  funext x
  simp only [fS_0, fS_1, fS_2, fS_3, fS_4, fS_5, fS_6, fS_7, fS_8, fS_9, fS_10, fS_11, fS_12, fS_13, fS_14, fS_15, fS_16, fS_17, fS_18, fS_19, fS_20, fS_21, fS_22, fS_23, fS_24, fS_25, fS_26, fS_27, fS_28, fS_29, fS_30, resGateTargetS,
    show (⟨0, by omega⟩ : Fin 5) = 0 from rfl, show (⟨1, by omega⟩ : Fin 5) = 1 from rfl, show (⟨2, by omega⟩ : Fin 5) = 2 from rfl, show (⟨3, by omega⟩ : Fin 5) = 3 from rfl, show (⟨4, by omega⟩ : Fin 5) = 4 from rfl]
  norm_num
  all_goals ring

theorem foldGateS : ∃ fs, Fold evalFun829 resGateNodesS [] = some (resGateTargetS :: fs) := by
  rw [← fSGate_root_eq]; exact ⟨_, foldGateS_raw⟩

theorem leafGateS (lo hi cq wq : Fin 5 → QR)
    (hok : boxOkBN lo hi cq wq = true)
    (hpack : pCheckFuseSymK2 lit7P829 (wp829 ⟨lo, hi, cq, wq, resGateNodesS⟩)
      ⟨lo, hi, cq, wq, resGateNodesS⟩ = true) :
    ∀ x, (BoxN.mk lo hi).mem x → 0 < resGateTargetS x :=
  leaf829_of_packed lo hi cq wq resGateNodesS resGateNodesS_pre foldGateS hok hpack

/-! ## Target M (main) -/

noncomputable def resGateTargetM (x : Fin 5 → ℝ) : ℝ :=
  let y1 := x 0; let y2 := x 1; let y3 := x 2; let y5 := x 3; let y6 := x 4
  let x1 := y1 * y1; let x2 := y2 * y2; let x3 := y3 * y3; let x5 := y5 * y5; let x6 := y6 * y6
  let D0 := -x2 * x3 + x2 * x5 + x3 * x6 - x5 * x6 + x1 * (-x1 + x2 + x3 + x5 + x6)
  let sC1 := x1 - x2 + x3 - x5 + x6
  let sC2 := x1 + x2 - x3 + x5 - x6
  let C := x2 * x5 * sC1 + x3 * x6 * sC2 - x1 * x3 * x5 - x1 * x2 * x6
  x1 * (3969 / 625) * (3969 / 625) - (3969 / 625) * D0 - C

def resGateNodesM : List (NNode 5) := [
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
  ⟨0, 0, 0, ⟨(3969 : Int), 624⟩, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 5, 27, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 10, 28, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 5, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 9, 30, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 14, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 31, 32, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 14, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 33, 34, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 17, 35, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 5, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 8, 37, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 14, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 38, 39, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 14, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 40, 41, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 20, 42, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 36, 43, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 5, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 8, 45, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 5, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 9, 47, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨2, 46, 48, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 44, 49, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 27, 27, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 5, 51, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨4, 26, 27, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 52, 53, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
  ⟨3, 54, 50, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 5⟩,
]
theorem resGateNodesM_pre : resGateNodesM.all pre829 = true := by decide +kernel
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
private noncomputable def fM_27 : (Fin 5 → ℝ) → ℝ := fun _ => (((((⟨(3969 : Int), 624⟩ : QR).n : ℚ) / ((((⟨(3969 : Int), 624⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def fM_28 : (Fin 5 → ℝ) → ℝ := fun x => fM_5 x * fM_27 x
private noncomputable def fM_29 : (Fin 5 → ℝ) → ℝ := fun x => fM_10 x * fM_28 x
private noncomputable def fM_30 : (Fin 5 → ℝ) → ℝ := fun x => fM_5 x + fM_7 x
private noncomputable def fM_31 : (Fin 5 → ℝ) → ℝ := fun x => fM_9 x + fM_30 x
private noncomputable def fM_32 : (Fin 5 → ℝ) → ℝ := fun x => fM_14 x - fM_6 x
private noncomputable def fM_33 : (Fin 5 → ℝ) → ℝ := fun x => fM_31 x + fM_32 x
private noncomputable def fM_34 : (Fin 5 → ℝ) → ℝ := fun x => fM_14 x - fM_8 x
private noncomputable def fM_35 : (Fin 5 → ℝ) → ℝ := fun x => fM_33 x + fM_34 x
private noncomputable def fM_36 : (Fin 5 → ℝ) → ℝ := fun x => fM_17 x * fM_35 x
private noncomputable def fM_37 : (Fin 5 → ℝ) → ℝ := fun x => fM_5 x + fM_6 x
private noncomputable def fM_38 : (Fin 5 → ℝ) → ℝ := fun x => fM_8 x + fM_37 x
private noncomputable def fM_39 : (Fin 5 → ℝ) → ℝ := fun x => fM_14 x - fM_9 x
private noncomputable def fM_40 : (Fin 5 → ℝ) → ℝ := fun x => fM_38 x + fM_39 x
private noncomputable def fM_41 : (Fin 5 → ℝ) → ℝ := fun x => fM_14 x - fM_7 x
private noncomputable def fM_42 : (Fin 5 → ℝ) → ℝ := fun x => fM_40 x + fM_41 x
private noncomputable def fM_43 : (Fin 5 → ℝ) → ℝ := fun x => fM_20 x * fM_42 x
private noncomputable def fM_44 : (Fin 5 → ℝ) → ℝ := fun x => fM_36 x + fM_43 x
private noncomputable def fM_45 : (Fin 5 → ℝ) → ℝ := fun x => fM_5 x * fM_7 x
private noncomputable def fM_46 : (Fin 5 → ℝ) → ℝ := fun x => fM_8 x * fM_45 x
private noncomputable def fM_47 : (Fin 5 → ℝ) → ℝ := fun x => fM_5 x * fM_6 x
private noncomputable def fM_48 : (Fin 5 → ℝ) → ℝ := fun x => fM_9 x * fM_47 x
private noncomputable def fM_49 : (Fin 5 → ℝ) → ℝ := fun x => fM_46 x + fM_48 x
private noncomputable def fM_50 : (Fin 5 → ℝ) → ℝ := fun x => fM_44 x - fM_49 x
private noncomputable def fM_51 : (Fin 5 → ℝ) → ℝ := fun x => fM_27 x * fM_27 x
private noncomputable def fM_52 : (Fin 5 → ℝ) → ℝ := fun x => fM_5 x * fM_51 x
private noncomputable def fM_53 : (Fin 5 → ℝ) → ℝ := fun x => fM_26 x * fM_27 x
private noncomputable def fM_54 : (Fin 5 → ℝ) → ℝ := fun x => fM_52 x - fM_53 x
private noncomputable def fM_55 : (Fin 5 → ℝ) → ℝ := fun x => fM_54 x - fM_50 x
private theorem foldGateM_raw : Fold evalFun829 resGateNodesM [] = some (fM_55 :: [fM_54, fM_53, fM_52, fM_51, fM_50, fM_49, fM_48, fM_47, fM_46, fM_45, fM_44, fM_43, fM_42, fM_41, fM_40, fM_39, fM_38, fM_37, fM_36, fM_35, fM_34, fM_33, fM_32, fM_31, fM_30, fM_29, fM_28, fM_27, fM_26, fM_25, fM_24, fM_23, fM_22, fM_21, fM_20, fM_19, fM_18, fM_17, fM_16, fM_15, fM_14, fM_13, fM_12, fM_11, fM_10, fM_9, fM_8, fM_7, fM_6, fM_5, fM_4, fM_3, fM_2, fM_1, fM_0]) := by
  dsimp only [resGateNodesM]
  refine fold_stepGate (f := fM_0) rfl ?_;
  refine fold_stepGate (f := fM_1) rfl ?_;
  refine fold_stepGate (f := fM_2) rfl ?_;
  refine fold_stepGate (f := fM_3) rfl ?_;
  refine fold_stepGate (f := fM_4) rfl ?_;
  refine fold_stepGate (f := fM_5) rfl ?_;
  refine fold_stepGate (f := fM_6) rfl ?_;
  refine fold_stepGate (f := fM_7) rfl ?_;
  refine fold_stepGate (f := fM_8) rfl ?_;
  refine fold_stepGate (f := fM_9) rfl ?_;
  refine fold_stepGate (f := fM_10) rfl ?_;
  refine fold_stepGate (f := fM_11) rfl ?_;
  refine fold_stepGate (f := fM_12) rfl ?_;
  refine fold_stepGate (f := fM_13) rfl ?_;
  refine fold_stepGate (f := fM_14) rfl ?_;
  refine fold_stepGate (f := fM_15) rfl ?_;
  refine fold_stepGate (f := fM_16) rfl ?_;
  refine fold_stepGate (f := fM_17) rfl ?_;
  refine fold_stepGate (f := fM_18) rfl ?_;
  refine fold_stepGate (f := fM_19) rfl ?_;
  refine fold_stepGate (f := fM_20) rfl ?_;
  refine fold_stepGate (f := fM_21) rfl ?_;
  refine fold_stepGate (f := fM_22) rfl ?_;
  refine fold_stepGate (f := fM_23) rfl ?_;
  refine fold_stepGate (f := fM_24) rfl ?_;
  refine fold_stepGate (f := fM_25) rfl ?_;
  refine fold_stepGate (f := fM_26) rfl ?_;
  refine fold_stepGate (f := fM_27) rfl ?_;
  refine fold_stepGate (f := fM_28) rfl ?_;
  refine fold_stepGate (f := fM_29) rfl ?_;
  refine fold_stepGate (f := fM_30) rfl ?_;
  refine fold_stepGate (f := fM_31) rfl ?_;
  refine fold_stepGate (f := fM_32) rfl ?_;
  refine fold_stepGate (f := fM_33) rfl ?_;
  refine fold_stepGate (f := fM_34) rfl ?_;
  refine fold_stepGate (f := fM_35) rfl ?_;
  refine fold_stepGate (f := fM_36) rfl ?_;
  refine fold_stepGate (f := fM_37) rfl ?_;
  refine fold_stepGate (f := fM_38) rfl ?_;
  refine fold_stepGate (f := fM_39) rfl ?_;
  refine fold_stepGate (f := fM_40) rfl ?_;
  refine fold_stepGate (f := fM_41) rfl ?_;
  refine fold_stepGate (f := fM_42) rfl ?_;
  refine fold_stepGate (f := fM_43) rfl ?_;
  refine fold_stepGate (f := fM_44) rfl ?_;
  refine fold_stepGate (f := fM_45) rfl ?_;
  refine fold_stepGate (f := fM_46) rfl ?_;
  refine fold_stepGate (f := fM_47) rfl ?_;
  refine fold_stepGate (f := fM_48) rfl ?_;
  refine fold_stepGate (f := fM_49) rfl ?_;
  refine fold_stepGate (f := fM_50) rfl ?_;
  refine fold_stepGate (f := fM_51) rfl ?_;
  refine fold_stepGate (f := fM_52) rfl ?_;
  refine fold_stepGate (f := fM_53) rfl ?_;
  refine fold_stepGate (f := fM_54) rfl ?_;
  refine fold_stepGate (f := fM_55) rfl ?_
  rfl
private theorem fMGate_root_eq : fM_55 = resGateTargetM := by
  funext x
  simp only [fM_0, fM_1, fM_2, fM_3, fM_4, fM_5, fM_6, fM_7, fM_8, fM_9, fM_10, fM_11, fM_12, fM_13, fM_14, fM_15, fM_16, fM_17, fM_18, fM_19, fM_20, fM_21, fM_22, fM_23, fM_24, fM_25, fM_26, fM_27, fM_28, fM_29, fM_30, fM_31, fM_32, fM_33, fM_34, fM_35, fM_36, fM_37, fM_38, fM_39, fM_40, fM_41, fM_42, fM_43, fM_44, fM_45, fM_46, fM_47, fM_48, fM_49, fM_50, fM_51, fM_52, fM_53, fM_54, fM_55, resGateTargetM,
    show (⟨0, by omega⟩ : Fin 5) = 0 from rfl, show (⟨1, by omega⟩ : Fin 5) = 1 from rfl, show (⟨2, by omega⟩ : Fin 5) = 2 from rfl, show (⟨3, by omega⟩ : Fin 5) = 3 from rfl, show (⟨4, by omega⟩ : Fin 5) = 4 from rfl]
  norm_num
  all_goals ring

theorem foldGateM : ∃ fs, Fold evalFun829 resGateNodesM [] = some (resGateTargetM :: fs) := by
  rw [← fMGate_root_eq]; exact ⟨_, foldGateM_raw⟩

theorem leafGateM (lo hi cq wq : Fin 5 → QR)
    (hok : boxOkBN lo hi cq wq = true)
    (hpack : pCheckFuseSymK2 lit7P829 (wp829 ⟨lo, hi, cq, wq, resGateNodesM⟩)
      ⟨lo, hi, cq, wq, resGateNodesM⟩ = true) :
    ∀ x, (BoxN.mk lo hi).mem x → 0 < resGateTargetM x :=
  leaf829_of_packed lo hi cq wq resGateNodesM resGateNodesM_pre foldGateM hok hpack

#print axioms leafGateS
#print axioms leafGateM

end LP829Res
end NLI6
end Kepler.Text.TaylorSecond
