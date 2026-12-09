/-
Kepler.Text.TaylorSecond.NLI6.Has1Family.Has1DagE — lane
`t11-has1-wave0-mono-and-111-w1` (2026-12-09).  4D Piece-B euler branch: -eulerAX(y1,y2,y3,3.01,y5,3.01) (pure polynomial).
Generated whole-file by `emit_111.py`; every leaf re-verified through the
bit-exact packed K2 mirror (2^-96, allow_tag12=False) before emission.
Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/

import Kepler.Text.TaylorSecond.NLI6.LP829Family.Align829
import Kepler.Text.LocalAuto1
import Mathlib.Data.Fin.VecNotation

namespace Kepler.Text.TaylorSecond.NLI6.Has1Family

open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero)
open Kepler.Text.TaylorSecond.NLI6.LP829Family
open Kepler.Text.TaylorCert.Packed

set_option autoImplicit false
set_option maxRecDepth 400000
set_option maxHeartbeats 4000000

private theorem fold_step {n : Nat} {acc : List ((Fin n → ℝ) → ℝ)} {nd : NNode n} {rest : List (NNode n)} {f : (Fin n → ℝ) → ℝ} {out : Option (List ((Fin n → ℝ) → ℝ))} (h1 : evalFun829 acc nd = some f) (h2 : Fold evalFun829 rest (f :: acc) = out) : Fold evalFun829 (nd :: rest) acc = out := by simp only [Fold, h1, h2]

def nodesEPre : List (NNode 4) := [
  ⟨1, 0, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨1, 1, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨1, 2, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨0, 0, 0, ⟨(301 : Int), 99⟩, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨1, 3, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨4, 0, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨4, 1, 1, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨4, 2, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨4, 3, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨4, 4, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨4, 3, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨0, 0, 0, ⟨(1 : Int), 1⟩, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨4, 0, 1, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨4, 12, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨2, 6, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨3, 14, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨4, 0, 15, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨4, 11, 16, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨2, 5, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨3, 18, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨4, 1, 19, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨4, 11, 20, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨2, 5, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨3, 22, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨4, 2, 23, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨4, 11, 24, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨2, 13, 17, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨2, 21, 25, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨2, 26, 27, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨0, 0, 0, ⟨(0 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨3, 29, 28, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
]
def nodesE : List (NNode 4) := nodesEPre
theorem nodesE_pre829 : nodesE.all pre829 = true := by decide +kernel

private noncomputable def f_0 : (Fin 4 → ℝ) → ℝ := fun x => x ⟨0, by omega⟩
private noncomputable def f_1 : (Fin 4 → ℝ) → ℝ := fun x => x ⟨1, by omega⟩
private noncomputable def f_2 : (Fin 4 → ℝ) → ℝ := fun x => x ⟨2, by omega⟩
private noncomputable def f_3 : (Fin 4 → ℝ) → ℝ := fun _ => ((((( ⟨(301 : Int), 99⟩ : QR).n : ℚ) / (((( ⟨(301 : Int), 99⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def f_4 : (Fin 4 → ℝ) → ℝ := fun x => x ⟨3, by omega⟩
private noncomputable def f_5 : (Fin 4 → ℝ) → ℝ := fun x => f_0 x * f_0 x
private noncomputable def f_6 : (Fin 4 → ℝ) → ℝ := fun x => f_1 x * f_1 x
private noncomputable def f_7 : (Fin 4 → ℝ) → ℝ := fun x => f_2 x * f_2 x
private noncomputable def f_8 : (Fin 4 → ℝ) → ℝ := fun x => f_3 x * f_3 x
private noncomputable def f_9 : (Fin 4 → ℝ) → ℝ := fun x => f_4 x * f_4 x
private noncomputable def f_10 : (Fin 4 → ℝ) → ℝ := fun x => f_3 x * f_3 x
private noncomputable def f_11 : (Fin 4 → ℝ) → ℝ := fun _ => ((((( ⟨(1 : Int), 1⟩ : QR).n : ℚ) / (((( ⟨(1 : Int), 1⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def f_12 : (Fin 4 → ℝ) → ℝ := fun x => f_0 x * f_1 x
private noncomputable def f_13 : (Fin 4 → ℝ) → ℝ := fun x => f_12 x * f_2 x
private noncomputable def f_14 : (Fin 4 → ℝ) → ℝ := fun x => f_6 x + f_7 x
private noncomputable def f_15 : (Fin 4 → ℝ) → ℝ := fun x => f_14 x - f_8 x
private noncomputable def f_16 : (Fin 4 → ℝ) → ℝ := fun x => f_0 x * f_15 x
private noncomputable def f_17 : (Fin 4 → ℝ) → ℝ := fun x => f_11 x * f_16 x
private noncomputable def f_18 : (Fin 4 → ℝ) → ℝ := fun x => f_5 x + f_7 x
private noncomputable def f_19 : (Fin 4 → ℝ) → ℝ := fun x => f_18 x - f_9 x
private noncomputable def f_20 : (Fin 4 → ℝ) → ℝ := fun x => f_1 x * f_19 x
private noncomputable def f_21 : (Fin 4 → ℝ) → ℝ := fun x => f_11 x * f_20 x
private noncomputable def f_22 : (Fin 4 → ℝ) → ℝ := fun x => f_5 x + f_6 x
private noncomputable def f_23 : (Fin 4 → ℝ) → ℝ := fun x => f_22 x - f_10 x
private noncomputable def f_24 : (Fin 4 → ℝ) → ℝ := fun x => f_2 x * f_23 x
private noncomputable def f_25 : (Fin 4 → ℝ) → ℝ := fun x => f_11 x * f_24 x
private noncomputable def f_26 : (Fin 4 → ℝ) → ℝ := fun x => f_13 x + f_17 x
private noncomputable def f_27 : (Fin 4 → ℝ) → ℝ := fun x => f_21 x + f_25 x
private noncomputable def f_28 : (Fin 4 → ℝ) → ℝ := fun x => f_26 x + f_27 x
private noncomputable def f_29 : (Fin 4 → ℝ) → ℝ := fun _ => ((((( ⟨(0 : Int), 0⟩ : QR).n : ℚ) / (((( ⟨(0 : Int), 0⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def f_30 : (Fin 4 → ℝ) → ℝ := fun x => f_29 x - f_28 x
private theorem fold_E_raw :
    Fold evalFun829 (nodesE) [] = some (f_30 :: [f_29, f_28, f_27, f_26, f_25, f_24, f_23, f_22, f_21, f_20, f_19, f_18, f_17, f_16, f_15, f_14, f_13, f_12, f_11, f_10, f_9, f_8, f_7, f_6, f_5, f_4, f_3, f_2, f_1, f_0]) := by
  dsimp only [nodesE, nodesEPre]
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
  rfl
noncomputable def targetEulerB (x : Fin 4 → ℝ) : ℝ :=
  let t0 : ℝ := x ⟨0, by omega⟩
  let t1 : ℝ := x ⟨1, by omega⟩
  let t2 : ℝ := x ⟨2, by omega⟩
  let t3 : ℝ := ((301 : ℝ) / ((100 : ℕ)))
  let t4 : ℝ := x ⟨3, by omega⟩
  let t5 : ℝ := t0 * t0
  let t6 : ℝ := t1 * t1
  let t7 : ℝ := t2 * t2
  let t8 : ℝ := t3 * t3
  let t9 : ℝ := t4 * t4
  let t10 : ℝ := t3 * t3
  let t11 : ℝ := ((1 : ℝ) / ((2 : ℕ)))
  let t12 : ℝ := t0 * t1
  let t13 : ℝ := t12 * t2
  let t14 : ℝ := t6 + t7
  let t15 : ℝ := t14 - t8
  let t16 : ℝ := t0 * t15
  let t17 : ℝ := t11 * t16
  let t18 : ℝ := t5 + t7
  let t19 : ℝ := t18 - t9
  let t20 : ℝ := t1 * t19
  let t21 : ℝ := t11 * t20
  let t22 : ℝ := t5 + t6
  let t23 : ℝ := t22 - t10
  let t24 : ℝ := t2 * t23
  let t25 : ℝ := t11 * t24
  let t26 : ℝ := t13 + t17
  let t27 : ℝ := t21 + t25
  let t28 : ℝ := t26 + t27
  let t29 : ℝ := ((0 : ℝ) / ((1 : ℕ)))
  let t30 : ℝ := t29 - t28
  t30
private theorem f_root_eq : f_30 = targetEulerB := by
  funext x
  simp only [f_30, f_29, f_28, f_27, f_26, f_25, f_24, f_23, f_22, f_21, f_20, f_19, f_18, f_17, f_16, f_15, f_14, f_13, f_12, f_11, f_10, f_9, f_8, f_7, f_6, f_5, f_4, f_3, f_2, f_1, f_0, targetEulerB, show (⟨0, by omega⟩ : Fin 4) = 0 from rfl, show (⟨1, by omega⟩ : Fin 4) = 1 from rfl, show (⟨2, by omega⟩ : Fin 4) = 2 from rfl, show (⟨3, by omega⟩ : Fin 4) = 3 from rfl]
  norm_num
theorem fold_E :
    ∃ fs, Fold evalFun829 (nodesE) [] = some (targetEulerB :: fs) := by
  rw [← f_root_eq]; exact ⟨_, fold_E_raw⟩

theorem leafE (lo hi cq wq : Fin 4 → QR)
    (hok : boxOkBN lo hi cq wq = true)
    (hpack : pCheckFuseSymK2 lit7P829 (wp829 ⟨lo, hi, cq, wq, nodesE⟩)
      ⟨lo, hi, cq, wq, nodesE⟩ = true) :
    ∀ x, (BoxN.mk lo hi).mem x → 0 < targetEulerB x :=
  leaf829_of_packed lo hi cq wq (nodesE)
    (nodesE_pre829) (fold_E) hok hpack

#print axioms leafE

end Kepler.Text.TaylorSecond.NLI6.Has1Family
