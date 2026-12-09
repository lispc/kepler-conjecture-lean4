/-
Kepler.Text.TaylorSecond.NLI6.Has1Family.Has1Dag782ea — lane
`t11-has1-wave0-mono-and-111-w1` (2026-12-09).  782 branch B: -eulerAX(y^2) as a 6D y-space polynomial.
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

def nodes782ea : List (NNode 6) := [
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
  ⟨0, 0, 0, ⟨(1 : Int), 1⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 0, 1, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 13, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 7, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨3, 15, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 0, 16, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 12, 17, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 6, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨3, 19, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 1, 20, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 12, 21, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 6, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨3, 23, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 2, 24, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 12, 25, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 14, 18, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 22, 26, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 27, 28, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨0, 0, 0, ⟨(0 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨3, 30, 29, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 0, 1, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 32, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 7, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨3, 34, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 0, 35, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 12, 36, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 6, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨3, 38, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 1, 39, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 12, 40, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 6, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨3, 42, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 2, 43, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 12, 44, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 33, 37, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 41, 45, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 46, 47, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨3, 30, 48, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
]
theorem nodes782ea_pre829 : nodes782ea.all pre829 = true := by decide +kernel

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
private noncomputable def f_12 : (Fin 6 → ℝ) → ℝ := fun _ => ((((( ⟨(1 : Int), 1⟩ : QR).n : ℚ) / (((( ⟨(1 : Int), 1⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def f_13 : (Fin 6 → ℝ) → ℝ := fun x => f_0 x * f_1 x
private noncomputable def f_14 : (Fin 6 → ℝ) → ℝ := fun x => f_13 x * f_2 x
private noncomputable def f_15 : (Fin 6 → ℝ) → ℝ := fun x => f_7 x + f_8 x
private noncomputable def f_16 : (Fin 6 → ℝ) → ℝ := fun x => f_15 x - f_9 x
private noncomputable def f_17 : (Fin 6 → ℝ) → ℝ := fun x => f_0 x * f_16 x
private noncomputable def f_18 : (Fin 6 → ℝ) → ℝ := fun x => f_12 x * f_17 x
private noncomputable def f_19 : (Fin 6 → ℝ) → ℝ := fun x => f_6 x + f_8 x
private noncomputable def f_20 : (Fin 6 → ℝ) → ℝ := fun x => f_19 x - f_10 x
private noncomputable def f_21 : (Fin 6 → ℝ) → ℝ := fun x => f_1 x * f_20 x
private noncomputable def f_22 : (Fin 6 → ℝ) → ℝ := fun x => f_12 x * f_21 x
private noncomputable def f_23 : (Fin 6 → ℝ) → ℝ := fun x => f_6 x + f_7 x
private noncomputable def f_24 : (Fin 6 → ℝ) → ℝ := fun x => f_23 x - f_11 x
private noncomputable def f_25 : (Fin 6 → ℝ) → ℝ := fun x => f_2 x * f_24 x
private noncomputable def f_26 : (Fin 6 → ℝ) → ℝ := fun x => f_12 x * f_25 x
private noncomputable def f_27 : (Fin 6 → ℝ) → ℝ := fun x => f_14 x + f_18 x
private noncomputable def f_28 : (Fin 6 → ℝ) → ℝ := fun x => f_22 x + f_26 x
private noncomputable def f_29 : (Fin 6 → ℝ) → ℝ := fun x => f_27 x + f_28 x
private noncomputable def f_30 : (Fin 6 → ℝ) → ℝ := fun _ => ((((( ⟨(0 : Int), 0⟩ : QR).n : ℚ) / (((( ⟨(0 : Int), 0⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def f_31 : (Fin 6 → ℝ) → ℝ := fun x => f_30 x - f_29 x
private noncomputable def f_32 : (Fin 6 → ℝ) → ℝ := fun x => f_0 x * f_1 x
private noncomputable def f_33 : (Fin 6 → ℝ) → ℝ := fun x => f_32 x * f_2 x
private noncomputable def f_34 : (Fin 6 → ℝ) → ℝ := fun x => f_7 x + f_8 x
private noncomputable def f_35 : (Fin 6 → ℝ) → ℝ := fun x => f_34 x - f_9 x
private noncomputable def f_36 : (Fin 6 → ℝ) → ℝ := fun x => f_0 x * f_35 x
private noncomputable def f_37 : (Fin 6 → ℝ) → ℝ := fun x => f_12 x * f_36 x
private noncomputable def f_38 : (Fin 6 → ℝ) → ℝ := fun x => f_6 x + f_8 x
private noncomputable def f_39 : (Fin 6 → ℝ) → ℝ := fun x => f_38 x - f_10 x
private noncomputable def f_40 : (Fin 6 → ℝ) → ℝ := fun x => f_1 x * f_39 x
private noncomputable def f_41 : (Fin 6 → ℝ) → ℝ := fun x => f_12 x * f_40 x
private noncomputable def f_42 : (Fin 6 → ℝ) → ℝ := fun x => f_6 x + f_7 x
private noncomputable def f_43 : (Fin 6 → ℝ) → ℝ := fun x => f_42 x - f_11 x
private noncomputable def f_44 : (Fin 6 → ℝ) → ℝ := fun x => f_2 x * f_43 x
private noncomputable def f_45 : (Fin 6 → ℝ) → ℝ := fun x => f_12 x * f_44 x
private noncomputable def f_46 : (Fin 6 → ℝ) → ℝ := fun x => f_33 x + f_37 x
private noncomputable def f_47 : (Fin 6 → ℝ) → ℝ := fun x => f_41 x + f_45 x
private noncomputable def f_48 : (Fin 6 → ℝ) → ℝ := fun x => f_46 x + f_47 x
private noncomputable def f_49 : (Fin 6 → ℝ) → ℝ := fun x => f_30 x - f_48 x
private theorem fold_782ea_raw :
    Fold evalFun829 nodes782ea [] = some (f_49 :: [f_48, f_47, f_46, f_45, f_44, f_43, f_42, f_41, f_40, f_39, f_38, f_37, f_36, f_35, f_34, f_33, f_32, f_31, f_30, f_29, f_28, f_27, f_26, f_25, f_24, f_23, f_22, f_21, f_20, f_19, f_18, f_17, f_16, f_15, f_14, f_13, f_12, f_11, f_10, f_9, f_8, f_7, f_6, f_5, f_4, f_3, f_2, f_1, f_0]) := by
  dsimp only [nodes782ea]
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
  rfl
noncomputable def targetEA (x : Fin 6 → ℝ) : ℝ :=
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
  let t12 : ℝ := ((1 : ℝ) / ((2 : ℕ)))
  let t13 : ℝ := t0 * t1
  let t14 : ℝ := t13 * t2
  let t15 : ℝ := t7 + t8
  let t16 : ℝ := t15 - t9
  let t17 : ℝ := t0 * t16
  let t18 : ℝ := t12 * t17
  let t19 : ℝ := t6 + t8
  let t20 : ℝ := t19 - t10
  let t21 : ℝ := t1 * t20
  let t22 : ℝ := t12 * t21
  let t23 : ℝ := t6 + t7
  let t24 : ℝ := t23 - t11
  let t25 : ℝ := t2 * t24
  let t26 : ℝ := t12 * t25
  let t27 : ℝ := t14 + t18
  let t28 : ℝ := t22 + t26
  let t29 : ℝ := t27 + t28
  let t30 : ℝ := ((0 : ℝ) / ((1 : ℕ)))
  let t31 : ℝ := t30 - t29
  let t32 : ℝ := t0 * t1
  let t33 : ℝ := t32 * t2
  let t34 : ℝ := t7 + t8
  let t35 : ℝ := t34 - t9
  let t36 : ℝ := t0 * t35
  let t37 : ℝ := t12 * t36
  let t38 : ℝ := t6 + t8
  let t39 : ℝ := t38 - t10
  let t40 : ℝ := t1 * t39
  let t41 : ℝ := t12 * t40
  let t42 : ℝ := t6 + t7
  let t43 : ℝ := t42 - t11
  let t44 : ℝ := t2 * t43
  let t45 : ℝ := t12 * t44
  let t46 : ℝ := t33 + t37
  let t47 : ℝ := t41 + t45
  let t48 : ℝ := t46 + t47
  let t49 : ℝ := t30 - t48
  t49
private theorem f_root_eq : f_49 = targetEA := by
  funext x
  simp only [f_49, f_48, f_47, f_46, f_45, f_44, f_43, f_42, f_41, f_40, f_39, f_38, f_37, f_36, f_35, f_34, f_33, f_32, f_31, f_30, f_29, f_28, f_27, f_26, f_25, f_24, f_23, f_22, f_21, f_20, f_19, f_18, f_17, f_16, f_15, f_14, f_13, f_12, f_11, f_10, f_9, f_8, f_7, f_6, f_5, f_4, f_3, f_2, f_1, f_0, targetEA, show (⟨0, by omega⟩ : Fin 6) = 0 from rfl, show (⟨1, by omega⟩ : Fin 6) = 1 from rfl, show (⟨2, by omega⟩ : Fin 6) = 2 from rfl, show (⟨3, by omega⟩ : Fin 6) = 3 from rfl, show (⟨4, by omega⟩ : Fin 6) = 4 from rfl, show (⟨5, by omega⟩ : Fin 6) = 5 from rfl]
  norm_num
theorem fold_782ea :
    ∃ fs, Fold evalFun829 nodes782ea [] = some (targetEA :: fs) := by
  rw [← f_root_eq]; exact ⟨_, fold_782ea_raw⟩

theorem leaf782ea (lo hi cq wq : Fin 6 → QR)
    (hok : boxOkBN lo hi cq wq = true)
    (hpack : pCheckFuseSymK2 lit7P829 (wp829 ⟨lo, hi, cq, wq, nodes782ea⟩)
      ⟨lo, hi, cq, wq, nodes782ea⟩ = true) :
    ∀ x, (BoxN.mk lo hi).mem x → 0 < targetEA x :=
  leaf829_of_packed lo hi cq wq nodes782ea nodes782ea_pre829 fold_782ea hok hpack

#print axioms leaf782ea

end Kepler.Text.TaylorSecond.NLI6.Has1Family
