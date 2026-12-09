/-
Kepler.Text.TaylorSecond.NLI6.Has1Family.Has1DagA — lane
`t11-has1-wave0-mono-and-111-w1` (2026-12-09).  3D Piece-A DAG: taum(y1,y2,y3,3.01,3.01,3.01) - 712/1000 (atan form, 1 sqrt).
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

def nodesAPre : List (NNode 3) := [
  ⟨1, 0, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨1, 1, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨1, 2, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨0, 0, 0, ⟨(301 : Int), 99⟩, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 0, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 1, 1, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 2, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 3, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 3, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 3, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨2, 4, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨2, 10, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨2, 7, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨2, 12, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨2, 11, 13, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨0, 0, 0, ⟨(2 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 4, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨2, 4, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 15, 17, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨3, 14, 18, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 16, 19, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 5, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨2, 5, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 15, 22, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨3, 14, 23, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 21, 24, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 6, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨2, 6, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 15, 27, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨3, 14, 28, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 26, 29, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 5, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 31, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 4, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 33, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 4, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 35, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 7, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 37, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨2, 20, 25, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨2, 39, 30, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨2, 32, 34, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨2, 36, 38, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨2, 41, 42, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨3, 40, 43, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
]
def mkSqrtA (s0 s1 s2 s3 : QR) : NNode 3 := ⟨6, 44, 0, s0, s1, s2, s3, 0, 0, dZeroJet 3⟩
def nodesAPost : List (NNode 3) := [
  ⟨2, 5, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨2, 46, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨2, 47, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 15, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨2, 4, 49, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨3, 48, 50, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 4, 51, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 5, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨2, 52, 53, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 6, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨2, 54, 55, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 5, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 8, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨2, 57, 58, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨3, 56, 59, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨2, 6, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨2, 61, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨2, 62, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 15, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨2, 5, 64, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨3, 63, 65, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 5, 66, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 6, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨2, 67, 68, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 4, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨2, 69, 70, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 6, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 9, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨2, 72, 73, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨3, 71, 74, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨2, 4, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨2, 76, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨2, 77, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 15, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨2, 6, 79, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨3, 78, 80, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 6, 81, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 4, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨2, 82, 83, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 5, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨2, 84, 85, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 4, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 7, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨2, 87, 88, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨3, 86, 89, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨7, 3, 0, dZero, dZero, dZero, dZero, 0, 0, litPi2PlusAh 3⟩,
  ⟨7, 4, 0, dZero, dZero, dZero, dZero, 0, 0, litPi2MinusAh 3⟩,
  ⟨0, 0, 0, ⟨(1 : Int), 1⟩, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨3, 92, 91, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 93, 94, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨2, 91, 95, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 15, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 97, 45, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨0, 0, 0, ⟨(0 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨3, 99, 60, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨5, 98, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 100, 101, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨11, 102, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 15, 1, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 104, 45, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨3, 99, 75, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨5, 105, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 106, 107, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨11, 108, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 15, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 110, 45, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨3, 99, 90, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨5, 111, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 112, 113, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨11, 114, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨0, 0, 0, ⟨(1 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨7, 5, 0, dZero, dZero, dZero, dZero, 0, 0, litCLy 3⟩,
  ⟨3, 0, 15, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 117, 118, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨2, 116, 119, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨3, 1, 15, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 117, 121, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨2, 116, 122, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨3, 2, 15, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 117, 124, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨2, 116, 125, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨2, 120, 123, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨2, 127, 126, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 128, 96, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 120, 103, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 123, 109, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨2, 130, 131, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨4, 126, 115, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨2, 132, 133, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨2, 129, 134, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨7, 6, 0, dZero, dZero, dZero, dZero, 0, 0, litConstSub 3⟩,
  ⟨3, 135, 136, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨0, 0, 0, ⟨(369 : Int), 499⟩, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
  ⟨3, 137, 138, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 3⟩,
]
def nodesA (s0 s1 s2 s3 : QR) : List (NNode 3) :=
  nodesAPre ++ [mkSqrtA s0 s1 s2 s3] ++ nodesAPost
private theorem preA_ok : nodesAPre.all pre829 = true := by decide +kernel
private theorem postA_ok : nodesAPost.all pre829 = true := by decide +kernel
private theorem sqrtA_ok (s0 s1 s2 s3 : QR) : pre829 (mkSqrtA s0 s1 s2 s3) = true := rfl
theorem nodesA_pre829 (s0 s1 s2 s3 : QR) : (nodesA s0 s1 s2 s3).all pre829 = true :=
  by simp only [nodesA, List.all_append, List.all_cons, List.all_nil,
    preA_ok, postA_ok, sqrtA_ok, Bool.and_true]

private noncomputable def f_0 : (Fin 3 → ℝ) → ℝ := fun x => x ⟨0, by omega⟩
private noncomputable def f_1 : (Fin 3 → ℝ) → ℝ := fun x => x ⟨1, by omega⟩
private noncomputable def f_2 : (Fin 3 → ℝ) → ℝ := fun x => x ⟨2, by omega⟩
private noncomputable def f_3 : (Fin 3 → ℝ) → ℝ := fun _ => ((((( ⟨(301 : Int), 99⟩ : QR).n : ℚ) / (((( ⟨(301 : Int), 99⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def f_4 : (Fin 3 → ℝ) → ℝ := fun x => f_0 x * f_0 x
private noncomputable def f_5 : (Fin 3 → ℝ) → ℝ := fun x => f_1 x * f_1 x
private noncomputable def f_6 : (Fin 3 → ℝ) → ℝ := fun x => f_2 x * f_2 x
private noncomputable def f_7 : (Fin 3 → ℝ) → ℝ := fun x => f_3 x * f_3 x
private noncomputable def f_8 : (Fin 3 → ℝ) → ℝ := fun x => f_3 x * f_3 x
private noncomputable def f_9 : (Fin 3 → ℝ) → ℝ := fun x => f_3 x * f_3 x
private noncomputable def f_10 : (Fin 3 → ℝ) → ℝ := fun x => f_4 x + f_5 x
private noncomputable def f_11 : (Fin 3 → ℝ) → ℝ := fun x => f_10 x + f_6 x
private noncomputable def f_12 : (Fin 3 → ℝ) → ℝ := fun x => f_7 x + f_8 x
private noncomputable def f_13 : (Fin 3 → ℝ) → ℝ := fun x => f_12 x + f_9 x
private noncomputable def f_14 : (Fin 3 → ℝ) → ℝ := fun x => f_11 x + f_13 x
private noncomputable def f_15 : (Fin 3 → ℝ) → ℝ := fun _ => ((((( ⟨(2 : Int), 0⟩ : QR).n : ℚ) / (((( ⟨(2 : Int), 0⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def f_16 : (Fin 3 → ℝ) → ℝ := fun x => f_4 x * f_7 x
private noncomputable def f_17 : (Fin 3 → ℝ) → ℝ := fun x => f_4 x + f_7 x
private noncomputable def f_18 : (Fin 3 → ℝ) → ℝ := fun x => f_15 x * f_17 x
private noncomputable def f_19 : (Fin 3 → ℝ) → ℝ := fun x => f_14 x - f_18 x
private noncomputable def f_20 : (Fin 3 → ℝ) → ℝ := fun x => f_16 x * f_19 x
private noncomputable def f_21 : (Fin 3 → ℝ) → ℝ := fun x => f_5 x * f_8 x
private noncomputable def f_22 : (Fin 3 → ℝ) → ℝ := fun x => f_5 x + f_8 x
private noncomputable def f_23 : (Fin 3 → ℝ) → ℝ := fun x => f_15 x * f_22 x
private noncomputable def f_24 : (Fin 3 → ℝ) → ℝ := fun x => f_14 x - f_23 x
private noncomputable def f_25 : (Fin 3 → ℝ) → ℝ := fun x => f_21 x * f_24 x
private noncomputable def f_26 : (Fin 3 → ℝ) → ℝ := fun x => f_6 x * f_9 x
private noncomputable def f_27 : (Fin 3 → ℝ) → ℝ := fun x => f_6 x + f_9 x
private noncomputable def f_28 : (Fin 3 → ℝ) → ℝ := fun x => f_15 x * f_27 x
private noncomputable def f_29 : (Fin 3 → ℝ) → ℝ := fun x => f_14 x - f_28 x
private noncomputable def f_30 : (Fin 3 → ℝ) → ℝ := fun x => f_26 x * f_29 x
private noncomputable def f_31 : (Fin 3 → ℝ) → ℝ := fun x => f_5 x * f_6 x
private noncomputable def f_32 : (Fin 3 → ℝ) → ℝ := fun x => f_31 x * f_7 x
private noncomputable def f_33 : (Fin 3 → ℝ) → ℝ := fun x => f_4 x * f_6 x
private noncomputable def f_34 : (Fin 3 → ℝ) → ℝ := fun x => f_33 x * f_8 x
private noncomputable def f_35 : (Fin 3 → ℝ) → ℝ := fun x => f_4 x * f_5 x
private noncomputable def f_36 : (Fin 3 → ℝ) → ℝ := fun x => f_35 x * f_9 x
private noncomputable def f_37 : (Fin 3 → ℝ) → ℝ := fun x => f_7 x * f_8 x
private noncomputable def f_38 : (Fin 3 → ℝ) → ℝ := fun x => f_37 x * f_9 x
private noncomputable def f_39 : (Fin 3 → ℝ) → ℝ := fun x => f_20 x + f_25 x
private noncomputable def f_40 : (Fin 3 → ℝ) → ℝ := fun x => f_39 x + f_30 x
private noncomputable def f_41 : (Fin 3 → ℝ) → ℝ := fun x => f_32 x + f_34 x
private noncomputable def f_42 : (Fin 3 → ℝ) → ℝ := fun x => f_36 x + f_38 x
private noncomputable def f_43 : (Fin 3 → ℝ) → ℝ := fun x => f_41 x + f_42 x
private noncomputable def f_44 : (Fin 3 → ℝ) → ℝ := fun x => f_40 x - f_43 x
private noncomputable def f_45 : (Fin 3 → ℝ) → ℝ := fun x => Real.sqrt (f_44 x)
private noncomputable def f_46 : (Fin 3 → ℝ) → ℝ := fun x => f_5 x + f_6 x
private noncomputable def f_47 : (Fin 3 → ℝ) → ℝ := fun x => f_46 x + f_8 x
private noncomputable def f_48 : (Fin 3 → ℝ) → ℝ := fun x => f_47 x + f_9 x
private noncomputable def f_49 : (Fin 3 → ℝ) → ℝ := fun x => f_15 x * f_7 x
private noncomputable def f_50 : (Fin 3 → ℝ) → ℝ := fun x => f_4 x + f_49 x
private noncomputable def f_51 : (Fin 3 → ℝ) → ℝ := fun x => f_48 x - f_50 x
private noncomputable def f_52 : (Fin 3 → ℝ) → ℝ := fun x => f_4 x * f_51 x
private noncomputable def f_53 : (Fin 3 → ℝ) → ℝ := fun x => f_5 x * f_8 x
private noncomputable def f_54 : (Fin 3 → ℝ) → ℝ := fun x => f_52 x + f_53 x
private noncomputable def f_55 : (Fin 3 → ℝ) → ℝ := fun x => f_6 x * f_9 x
private noncomputable def f_56 : (Fin 3 → ℝ) → ℝ := fun x => f_54 x + f_55 x
private noncomputable def f_57 : (Fin 3 → ℝ) → ℝ := fun x => f_5 x * f_6 x
private noncomputable def f_58 : (Fin 3 → ℝ) → ℝ := fun x => f_8 x * f_9 x
private noncomputable def f_59 : (Fin 3 → ℝ) → ℝ := fun x => f_57 x + f_58 x
private noncomputable def f_60 : (Fin 3 → ℝ) → ℝ := fun x => f_56 x - f_59 x
private noncomputable def f_61 : (Fin 3 → ℝ) → ℝ := fun x => f_6 x + f_4 x
private noncomputable def f_62 : (Fin 3 → ℝ) → ℝ := fun x => f_61 x + f_9 x
private noncomputable def f_63 : (Fin 3 → ℝ) → ℝ := fun x => f_62 x + f_7 x
private noncomputable def f_64 : (Fin 3 → ℝ) → ℝ := fun x => f_15 x * f_8 x
private noncomputable def f_65 : (Fin 3 → ℝ) → ℝ := fun x => f_5 x + f_64 x
private noncomputable def f_66 : (Fin 3 → ℝ) → ℝ := fun x => f_63 x - f_65 x
private noncomputable def f_67 : (Fin 3 → ℝ) → ℝ := fun x => f_5 x * f_66 x
private noncomputable def f_68 : (Fin 3 → ℝ) → ℝ := fun x => f_6 x * f_9 x
private noncomputable def f_69 : (Fin 3 → ℝ) → ℝ := fun x => f_67 x + f_68 x
private noncomputable def f_70 : (Fin 3 → ℝ) → ℝ := fun x => f_4 x * f_7 x
private noncomputable def f_71 : (Fin 3 → ℝ) → ℝ := fun x => f_69 x + f_70 x
private noncomputable def f_72 : (Fin 3 → ℝ) → ℝ := fun x => f_6 x * f_4 x
private noncomputable def f_73 : (Fin 3 → ℝ) → ℝ := fun x => f_9 x * f_7 x
private noncomputable def f_74 : (Fin 3 → ℝ) → ℝ := fun x => f_72 x + f_73 x
private noncomputable def f_75 : (Fin 3 → ℝ) → ℝ := fun x => f_71 x - f_74 x
private noncomputable def f_76 : (Fin 3 → ℝ) → ℝ := fun x => f_4 x + f_5 x
private noncomputable def f_77 : (Fin 3 → ℝ) → ℝ := fun x => f_76 x + f_7 x
private noncomputable def f_78 : (Fin 3 → ℝ) → ℝ := fun x => f_77 x + f_8 x
private noncomputable def f_79 : (Fin 3 → ℝ) → ℝ := fun x => f_15 x * f_9 x
private noncomputable def f_80 : (Fin 3 → ℝ) → ℝ := fun x => f_6 x + f_79 x
private noncomputable def f_81 : (Fin 3 → ℝ) → ℝ := fun x => f_78 x - f_80 x
private noncomputable def f_82 : (Fin 3 → ℝ) → ℝ := fun x => f_6 x * f_81 x
private noncomputable def f_83 : (Fin 3 → ℝ) → ℝ := fun x => f_4 x * f_7 x
private noncomputable def f_84 : (Fin 3 → ℝ) → ℝ := fun x => f_82 x + f_83 x
private noncomputable def f_85 : (Fin 3 → ℝ) → ℝ := fun x => f_5 x * f_8 x
private noncomputable def f_86 : (Fin 3 → ℝ) → ℝ := fun x => f_84 x + f_85 x
private noncomputable def f_87 : (Fin 3 → ℝ) → ℝ := fun x => f_4 x * f_5 x
private noncomputable def f_88 : (Fin 3 → ℝ) → ℝ := fun x => f_7 x * f_8 x
private noncomputable def f_89 : (Fin 3 → ℝ) → ℝ := fun x => f_87 x + f_88 x
private noncomputable def f_90 : (Fin 3 → ℝ) → ℝ := fun x => f_86 x - f_89 x
private noncomputable def f_91 : (Fin 3 → ℝ) → ℝ := fun _ => val829 3
private noncomputable def f_92 : (Fin 3 → ℝ) → ℝ := fun _ => val829 4
private noncomputable def f_93 : (Fin 3 → ℝ) → ℝ := fun _ => ((((( ⟨(1 : Int), 1⟩ : QR).n : ℚ) / (((( ⟨(1 : Int), 1⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def f_94 : (Fin 3 → ℝ) → ℝ := fun x => f_92 x - f_91 x
private noncomputable def f_95 : (Fin 3 → ℝ) → ℝ := fun x => f_93 x * f_94 x
private noncomputable def f_96 : (Fin 3 → ℝ) → ℝ := fun x => f_91 x + f_95 x
private noncomputable def f_97 : (Fin 3 → ℝ) → ℝ := fun x => f_15 x * f_0 x
private noncomputable def f_98 : (Fin 3 → ℝ) → ℝ := fun x => f_97 x * f_45 x
private noncomputable def f_99 : (Fin 3 → ℝ) → ℝ := fun _ => ((((( ⟨(0 : Int), 0⟩ : QR).n : ℚ) / (((( ⟨(0 : Int), 0⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def f_100 : (Fin 3 → ℝ) → ℝ := fun x => f_99 x - f_60 x
private noncomputable def f_101 : (Fin 3 → ℝ) → ℝ := fun x => (f_98 x)⁻¹
private noncomputable def f_102 : (Fin 3 → ℝ) → ℝ := fun x => f_100 x * f_101 x
private noncomputable def f_103 : (Fin 3 → ℝ) → ℝ := fun x => Real.arctan (f_102 x)
private noncomputable def f_104 : (Fin 3 → ℝ) → ℝ := fun x => f_15 x * f_1 x
private noncomputable def f_105 : (Fin 3 → ℝ) → ℝ := fun x => f_104 x * f_45 x
private noncomputable def f_106 : (Fin 3 → ℝ) → ℝ := fun x => f_99 x - f_75 x
private noncomputable def f_107 : (Fin 3 → ℝ) → ℝ := fun x => (f_105 x)⁻¹
private noncomputable def f_108 : (Fin 3 → ℝ) → ℝ := fun x => f_106 x * f_107 x
private noncomputable def f_109 : (Fin 3 → ℝ) → ℝ := fun x => Real.arctan (f_108 x)
private noncomputable def f_110 : (Fin 3 → ℝ) → ℝ := fun x => f_15 x * f_2 x
private noncomputable def f_111 : (Fin 3 → ℝ) → ℝ := fun x => f_110 x * f_45 x
private noncomputable def f_112 : (Fin 3 → ℝ) → ℝ := fun x => f_99 x - f_90 x
private noncomputable def f_113 : (Fin 3 → ℝ) → ℝ := fun x => (f_111 x)⁻¹
private noncomputable def f_114 : (Fin 3 → ℝ) → ℝ := fun x => f_112 x * f_113 x
private noncomputable def f_115 : (Fin 3 → ℝ) → ℝ := fun x => Real.arctan (f_114 x)
private noncomputable def f_116 : (Fin 3 → ℝ) → ℝ := fun _ => ((((( ⟨(1 : Int), 0⟩ : QR).n : ℚ) / (((( ⟨(1 : Int), 0⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def f_117 : (Fin 3 → ℝ) → ℝ := fun _ => val829 5
private noncomputable def f_118 : (Fin 3 → ℝ) → ℝ := fun x => f_0 x - f_15 x
private noncomputable def f_119 : (Fin 3 → ℝ) → ℝ := fun x => f_117 x * f_118 x
private noncomputable def f_120 : (Fin 3 → ℝ) → ℝ := fun x => f_116 x + f_119 x
private noncomputable def f_121 : (Fin 3 → ℝ) → ℝ := fun x => f_1 x - f_15 x
private noncomputable def f_122 : (Fin 3 → ℝ) → ℝ := fun x => f_117 x * f_121 x
private noncomputable def f_123 : (Fin 3 → ℝ) → ℝ := fun x => f_116 x + f_122 x
private noncomputable def f_124 : (Fin 3 → ℝ) → ℝ := fun x => f_2 x - f_15 x
private noncomputable def f_125 : (Fin 3 → ℝ) → ℝ := fun x => f_117 x * f_124 x
private noncomputable def f_126 : (Fin 3 → ℝ) → ℝ := fun x => f_116 x + f_125 x
private noncomputable def f_127 : (Fin 3 → ℝ) → ℝ := fun x => f_120 x + f_123 x
private noncomputable def f_128 : (Fin 3 → ℝ) → ℝ := fun x => f_127 x + f_126 x
private noncomputable def f_129 : (Fin 3 → ℝ) → ℝ := fun x => f_128 x * f_96 x
private noncomputable def f_130 : (Fin 3 → ℝ) → ℝ := fun x => f_120 x * f_103 x
private noncomputable def f_131 : (Fin 3 → ℝ) → ℝ := fun x => f_123 x * f_109 x
private noncomputable def f_132 : (Fin 3 → ℝ) → ℝ := fun x => f_130 x + f_131 x
private noncomputable def f_133 : (Fin 3 → ℝ) → ℝ := fun x => f_126 x * f_115 x
private noncomputable def f_134 : (Fin 3 → ℝ) → ℝ := fun x => f_132 x + f_133 x
private noncomputable def f_135 : (Fin 3 → ℝ) → ℝ := fun x => f_129 x + f_134 x
private noncomputable def f_136 : (Fin 3 → ℝ) → ℝ := fun _ => val829 6
private noncomputable def f_137 : (Fin 3 → ℝ) → ℝ := fun x => f_135 x - f_136 x
private noncomputable def f_138 : (Fin 3 → ℝ) → ℝ := fun _ => ((((( ⟨(369 : Int), 499⟩ : QR).n : ℚ) / (((( ⟨(369 : Int), 499⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def f_139 : (Fin 3 → ℝ) → ℝ := fun x => f_137 x - f_138 x
private theorem fold_A_raw (s0 s1 s2 s3 : QR) :
    Fold evalFun829 (nodesA s0 s1 s2 s3) [] = some (f_139 :: [f_138, f_137, f_136, f_135, f_134, f_133, f_132, f_131, f_130, f_129, f_128, f_127, f_126, f_125, f_124, f_123, f_122, f_121, f_120, f_119, f_118, f_117, f_116, f_115, f_114, f_113, f_112, f_111, f_110, f_109, f_108, f_107, f_106, f_105, f_104, f_103, f_102, f_101, f_100, f_99, f_98, f_97, f_96, f_95, f_94, f_93, f_92, f_91, f_90, f_89, f_88, f_87, f_86, f_85, f_84, f_83, f_82, f_81, f_80, f_79, f_78, f_77, f_76, f_75, f_74, f_73, f_72, f_71, f_70, f_69, f_68, f_67, f_66, f_65, f_64, f_63, f_62, f_61, f_60, f_59, f_58, f_57, f_56, f_55, f_54, f_53, f_52, f_51, f_50, f_49, f_48, f_47, f_46, f_45, f_44, f_43, f_42, f_41, f_40, f_39, f_38, f_37, f_36, f_35, f_34, f_33, f_32, f_31, f_30, f_29, f_28, f_27, f_26, f_25, f_24, f_23, f_22, f_21, f_20, f_19, f_18, f_17, f_16, f_15, f_14, f_13, f_12, f_11, f_10, f_9, f_8, f_7, f_6, f_5, f_4, f_3, f_2, f_1, f_0]) := by
  dsimp only [nodesA, nodesAPre, nodesAPost, mkSqrtA, List.cons_append, List.nil_append]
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
  refine fold_step (f := f_81) rfl ?_
  refine fold_step (f := f_82) rfl ?_
  refine fold_step (f := f_83) rfl ?_
  refine fold_step (f := f_84) rfl ?_
  refine fold_step (f := f_85) rfl ?_
  refine fold_step (f := f_86) rfl ?_
  refine fold_step (f := f_87) rfl ?_
  refine fold_step (f := f_88) rfl ?_
  refine fold_step (f := f_89) rfl ?_
  refine fold_step (f := f_90) rfl ?_
  refine fold_step (f := f_91) rfl ?_
  refine fold_step (f := f_92) rfl ?_
  refine fold_step (f := f_93) rfl ?_
  refine fold_step (f := f_94) rfl ?_
  refine fold_step (f := f_95) rfl ?_
  refine fold_step (f := f_96) rfl ?_
  refine fold_step (f := f_97) rfl ?_
  refine fold_step (f := f_98) rfl ?_
  refine fold_step (f := f_99) rfl ?_
  refine fold_step (f := f_100) rfl ?_
  refine fold_step (f := f_101) rfl ?_
  refine fold_step (f := f_102) rfl ?_
  refine fold_step (f := f_103) rfl ?_
  refine fold_step (f := f_104) rfl ?_
  refine fold_step (f := f_105) rfl ?_
  refine fold_step (f := f_106) rfl ?_
  refine fold_step (f := f_107) rfl ?_
  refine fold_step (f := f_108) rfl ?_
  refine fold_step (f := f_109) rfl ?_
  refine fold_step (f := f_110) rfl ?_
  refine fold_step (f := f_111) rfl ?_
  refine fold_step (f := f_112) rfl ?_
  refine fold_step (f := f_113) rfl ?_
  refine fold_step (f := f_114) rfl ?_
  refine fold_step (f := f_115) rfl ?_
  refine fold_step (f := f_116) rfl ?_
  refine fold_step (f := f_117) rfl ?_
  refine fold_step (f := f_118) rfl ?_
  refine fold_step (f := f_119) rfl ?_
  refine fold_step (f := f_120) rfl ?_
  refine fold_step (f := f_121) rfl ?_
  refine fold_step (f := f_122) rfl ?_
  refine fold_step (f := f_123) rfl ?_
  refine fold_step (f := f_124) rfl ?_
  refine fold_step (f := f_125) rfl ?_
  refine fold_step (f := f_126) rfl ?_
  refine fold_step (f := f_127) rfl ?_
  refine fold_step (f := f_128) rfl ?_
  refine fold_step (f := f_129) rfl ?_
  refine fold_step (f := f_130) rfl ?_
  refine fold_step (f := f_131) rfl ?_
  refine fold_step (f := f_132) rfl ?_
  refine fold_step (f := f_133) rfl ?_
  refine fold_step (f := f_134) rfl ?_
  refine fold_step (f := f_135) rfl ?_
  refine fold_step (f := f_136) rfl ?_
  refine fold_step (f := f_137) rfl ?_
  refine fold_step (f := f_138) rfl ?_
  refine fold_step (f := f_139) rfl ?_
  rfl
noncomputable def targetMainA (x : Fin 3 → ℝ) : ℝ :=
  let t0 : ℝ := x ⟨0, by omega⟩
  let t1 : ℝ := x ⟨1, by omega⟩
  let t2 : ℝ := x ⟨2, by omega⟩
  let t3 : ℝ := ((301 : ℝ) / ((100 : ℕ)))
  let t4 : ℝ := t0 * t0
  let t5 : ℝ := t1 * t1
  let t6 : ℝ := t2 * t2
  let t7 : ℝ := t3 * t3
  let t8 : ℝ := t3 * t3
  let t9 : ℝ := t3 * t3
  let t10 : ℝ := t4 + t5
  let t11 : ℝ := t10 + t6
  let t12 : ℝ := t7 + t8
  let t13 : ℝ := t12 + t9
  let t14 : ℝ := t11 + t13
  let t15 : ℝ := ((2 : ℝ) / ((1 : ℕ)))
  let t16 : ℝ := t4 * t7
  let t17 : ℝ := t4 + t7
  let t18 : ℝ := t15 * t17
  let t19 : ℝ := t14 - t18
  let t20 : ℝ := t16 * t19
  let t21 : ℝ := t5 * t8
  let t22 : ℝ := t5 + t8
  let t23 : ℝ := t15 * t22
  let t24 : ℝ := t14 - t23
  let t25 : ℝ := t21 * t24
  let t26 : ℝ := t6 * t9
  let t27 : ℝ := t6 + t9
  let t28 : ℝ := t15 * t27
  let t29 : ℝ := t14 - t28
  let t30 : ℝ := t26 * t29
  let t31 : ℝ := t5 * t6
  let t32 : ℝ := t31 * t7
  let t33 : ℝ := t4 * t6
  let t34 : ℝ := t33 * t8
  let t35 : ℝ := t4 * t5
  let t36 : ℝ := t35 * t9
  let t37 : ℝ := t7 * t8
  let t38 : ℝ := t37 * t9
  let t39 : ℝ := t20 + t25
  let t40 : ℝ := t39 + t30
  let t41 : ℝ := t32 + t34
  let t42 : ℝ := t36 + t38
  let t43 : ℝ := t41 + t42
  let t44 : ℝ := t40 - t43
  let t45 : ℝ := Real.sqrt t44
  let t46 : ℝ := t5 + t6
  let t47 : ℝ := t46 + t8
  let t48 : ℝ := t47 + t9
  let t49 : ℝ := t15 * t7
  let t50 : ℝ := t4 + t49
  let t51 : ℝ := t48 - t50
  let t52 : ℝ := t4 * t51
  let t53 : ℝ := t5 * t8
  let t54 : ℝ := t52 + t53
  let t55 : ℝ := t6 * t9
  let t56 : ℝ := t54 + t55
  let t57 : ℝ := t5 * t6
  let t58 : ℝ := t8 * t9
  let t59 : ℝ := t57 + t58
  let t60 : ℝ := t56 - t59
  let t61 : ℝ := t6 + t4
  let t62 : ℝ := t61 + t9
  let t63 : ℝ := t62 + t7
  let t64 : ℝ := t15 * t8
  let t65 : ℝ := t5 + t64
  let t66 : ℝ := t63 - t65
  let t67 : ℝ := t5 * t66
  let t68 : ℝ := t6 * t9
  let t69 : ℝ := t67 + t68
  let t70 : ℝ := t4 * t7
  let t71 : ℝ := t69 + t70
  let t72 : ℝ := t6 * t4
  let t73 : ℝ := t9 * t7
  let t74 : ℝ := t72 + t73
  let t75 : ℝ := t71 - t74
  let t76 : ℝ := t4 + t5
  let t77 : ℝ := t76 + t7
  let t78 : ℝ := t77 + t8
  let t79 : ℝ := t15 * t9
  let t80 : ℝ := t6 + t79
  let t81 : ℝ := t78 - t80
  let t82 : ℝ := t6 * t81
  let t83 : ℝ := t4 * t7
  let t84 : ℝ := t82 + t83
  let t85 : ℝ := t5 * t8
  let t86 : ℝ := t84 + t85
  let t87 : ℝ := t4 * t5
  let t88 : ℝ := t7 * t8
  let t89 : ℝ := t87 + t88
  let t90 : ℝ := t86 - t89
  let t91 : ℝ := val829 3
  let t92 : ℝ := val829 4
  let t93 : ℝ := ((1 : ℝ) / ((2 : ℕ)))
  let t94 : ℝ := t92 - t91
  let t95 : ℝ := t93 * t94
  let t96 : ℝ := t91 + t95
  let t97 : ℝ := t15 * t0
  let t98 : ℝ := t97 * t45
  let t99 : ℝ := ((0 : ℝ) / ((1 : ℕ)))
  let t100 : ℝ := t99 - t60
  let t101 : ℝ := (t98)⁻¹
  let t102 : ℝ := t100 * t101
  let t103 : ℝ := Real.arctan t102
  let t104 : ℝ := t15 * t1
  let t105 : ℝ := t104 * t45
  let t106 : ℝ := t99 - t75
  let t107 : ℝ := (t105)⁻¹
  let t108 : ℝ := t106 * t107
  let t109 : ℝ := Real.arctan t108
  let t110 : ℝ := t15 * t2
  let t111 : ℝ := t110 * t45
  let t112 : ℝ := t99 - t90
  let t113 : ℝ := (t111)⁻¹
  let t114 : ℝ := t112 * t113
  let t115 : ℝ := Real.arctan t114
  let t116 : ℝ := ((1 : ℝ) / ((1 : ℕ)))
  let t117 : ℝ := val829 5
  let t118 : ℝ := t0 - t15
  let t119 : ℝ := t117 * t118
  let t120 : ℝ := t116 + t119
  let t121 : ℝ := t1 - t15
  let t122 : ℝ := t117 * t121
  let t123 : ℝ := t116 + t122
  let t124 : ℝ := t2 - t15
  let t125 : ℝ := t117 * t124
  let t126 : ℝ := t116 + t125
  let t127 : ℝ := t120 + t123
  let t128 : ℝ := t127 + t126
  let t129 : ℝ := t128 * t96
  let t130 : ℝ := t120 * t103
  let t131 : ℝ := t123 * t109
  let t132 : ℝ := t130 + t131
  let t133 : ℝ := t126 * t115
  let t134 : ℝ := t132 + t133
  let t135 : ℝ := t129 + t134
  let t136 : ℝ := val829 6
  let t137 : ℝ := t135 - t136
  let t138 : ℝ := ((369 : ℝ) / ((500 : ℕ)))
  let t139 : ℝ := t137 - t138
  t139
private theorem f_root_eq (s0 s1 s2 s3 : QR) : f_139 = targetMainA := by
  funext x
  simp only [f_139, f_138, f_137, f_136, f_135, f_134, f_133, f_132, f_131, f_130, f_129, f_128, f_127, f_126, f_125, f_124, f_123, f_122, f_121, f_120, f_119, f_118, f_117, f_116, f_115, f_114, f_113, f_112, f_111, f_110, f_109, f_108, f_107, f_106, f_105, f_104, f_103, f_102, f_101, f_100, f_99, f_98, f_97, f_96, f_95, f_94, f_93, f_92, f_91, f_90, f_89, f_88, f_87, f_86, f_85, f_84, f_83, f_82, f_81, f_80, f_79, f_78, f_77, f_76, f_75, f_74, f_73, f_72, f_71, f_70, f_69, f_68, f_67, f_66, f_65, f_64, f_63, f_62, f_61, f_60, f_59, f_58, f_57, f_56, f_55, f_54, f_53, f_52, f_51, f_50, f_49, f_48, f_47, f_46, f_45, f_44, f_43, f_42, f_41, f_40, f_39, f_38, f_37, f_36, f_35, f_34, f_33, f_32, f_31, f_30, f_29, f_28, f_27, f_26, f_25, f_24, f_23, f_22, f_21, f_20, f_19, f_18, f_17, f_16, f_15, f_14, f_13, f_12, f_11, f_10, f_9, f_8, f_7, f_6, f_5, f_4, f_3, f_2, f_1, f_0, targetMainA, show (⟨0, by omega⟩ : Fin 3) = 0 from rfl, show (⟨1, by omega⟩ : Fin 3) = 1 from rfl, show (⟨2, by omega⟩ : Fin 3) = 2 from rfl]
  norm_num
theorem fold_A (s0 s1 s2 s3 : QR) :
    ∃ fs, Fold evalFun829 (nodesA s0 s1 s2 s3) [] = some (targetMainA :: fs) := by
  rw [← f_root_eq s0 s1 s2 s3]; exact ⟨_, fold_A_raw s0 s1 s2 s3⟩

theorem leafA (lo hi cq wq : Fin 3 → QR) (s0 s1 s2 s3 : QR)
    (hok : boxOkBN lo hi cq wq = true)
    (hpack : pCheckFuseSymK2 lit7P829 (wp829 ⟨lo, hi, cq, wq, nodesA s0 s1 s2 s3⟩)
      ⟨lo, hi, cq, wq, nodesA s0 s1 s2 s3⟩ = true) :
    ∀ x, (BoxN.mk lo hi).mem x → 0 < targetMainA x :=
  leaf829_of_packed lo hi cq wq (nodesA s0 s1 s2 s3)
    (nodesA_pre829 s0 s1 s2 s3) (fold_A s0 s1 s2 s3) hok hpack

#print axioms leafA

end Kepler.Text.TaylorSecond.NLI6.Has1Family
