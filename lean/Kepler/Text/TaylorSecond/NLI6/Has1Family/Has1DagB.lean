/-
Kepler.Text.TaylorSecond.NLI6.Has1Family.Has1DagB — lane
`t11-has1-wave0-mono-and-111-w1` (2026-12-09).  4D Piece-B DAG: taum(y1,y2,y3,3.01,y5,3.01) - 712/1000 (atan form, 1 sqrt).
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

def nodesBPre : List (NNode 4) := [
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
  ⟨2, 5, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨2, 11, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨2, 8, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨2, 13, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨2, 12, 14, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨0, 0, 0, ⟨(2 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨4, 5, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨2, 5, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨4, 16, 18, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨3, 15, 19, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨4, 17, 20, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨4, 6, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨2, 6, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨4, 16, 23, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨3, 15, 24, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨4, 22, 25, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨4, 7, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨2, 7, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨4, 16, 28, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨3, 15, 29, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨4, 27, 30, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨4, 6, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨4, 32, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨4, 5, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨4, 34, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨4, 5, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨4, 36, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨4, 8, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨4, 38, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨2, 21, 26, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨2, 40, 31, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨2, 33, 35, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨2, 37, 39, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨2, 42, 43, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨3, 41, 44, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
]
def mkSqrtB (s0 s1 s2 s3 : QR) : NNode 4 := ⟨6, 45, 0, s0, s1, s2, s3, 0, 0, dZeroJet 4⟩
def nodesBPost : List (NNode 4) := [
  ⟨2, 6, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨2, 47, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨2, 48, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨4, 16, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨2, 5, 50, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨3, 49, 51, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨4, 5, 52, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨4, 6, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨2, 53, 54, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨4, 7, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨2, 55, 56, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨4, 6, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨4, 9, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨2, 58, 59, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨3, 57, 60, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨2, 7, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨2, 62, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨2, 63, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨4, 16, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨2, 6, 65, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨3, 64, 66, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨4, 6, 67, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨4, 7, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨2, 68, 69, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨4, 5, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨2, 70, 71, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨4, 7, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨4, 10, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨2, 73, 74, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨3, 72, 75, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨2, 5, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨2, 77, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨2, 78, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨4, 16, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨2, 7, 80, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨3, 79, 81, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨4, 7, 82, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨4, 5, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨2, 83, 84, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨4, 6, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨2, 85, 86, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨4, 5, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨4, 8, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨2, 88, 89, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨3, 87, 90, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨7, 3, 0, dZero, dZero, dZero, dZero, 0, 0, litPi2PlusAh 4⟩,
  ⟨7, 4, 0, dZero, dZero, dZero, dZero, 0, 0, litPi2MinusAh 4⟩,
  ⟨0, 0, 0, ⟨(1 : Int), 1⟩, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨3, 93, 92, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨4, 94, 95, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨2, 92, 96, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨4, 16, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨4, 98, 46, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨0, 0, 0, ⟨(0 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨3, 100, 61, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨5, 99, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨4, 101, 102, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨11, 103, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨4, 16, 1, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨4, 105, 46, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨3, 100, 76, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨5, 106, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨4, 107, 108, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨11, 109, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨4, 16, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨4, 111, 46, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨3, 100, 91, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨5, 112, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨4, 113, 114, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨11, 115, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨0, 0, 0, ⟨(1 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨7, 5, 0, dZero, dZero, dZero, dZero, 0, 0, litCLy 4⟩,
  ⟨3, 0, 16, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨4, 118, 119, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨2, 117, 120, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨3, 1, 16, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨4, 118, 122, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨2, 117, 123, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨3, 2, 16, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨4, 118, 125, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨2, 117, 126, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨2, 121, 124, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨2, 128, 127, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨4, 129, 97, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨4, 121, 104, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨4, 124, 110, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨2, 131, 132, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨4, 127, 116, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨2, 133, 134, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨2, 130, 135, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨7, 6, 0, dZero, dZero, dZero, dZero, 0, 0, litConstSub 4⟩,
  ⟨3, 136, 137, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨0, 0, 0, ⟨(369 : Int), 499⟩, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
  ⟨3, 138, 139, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 4⟩,
]
def nodesB (s0 s1 s2 s3 : QR) : List (NNode 4) :=
  nodesBPre ++ [mkSqrtB s0 s1 s2 s3] ++ nodesBPost
private theorem preB_ok : nodesBPre.all pre829 = true := by decide +kernel
private theorem postB_ok : nodesBPost.all pre829 = true := by decide +kernel
private theorem sqrtB_ok (s0 s1 s2 s3 : QR) : pre829 (mkSqrtB s0 s1 s2 s3) = true := rfl
theorem nodesB_pre829 (s0 s1 s2 s3 : QR) : (nodesB s0 s1 s2 s3).all pre829 = true :=
  by simp only [nodesB, List.all_append, List.all_cons, List.all_nil,
    preB_ok, postB_ok, sqrtB_ok, Bool.and_true]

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
private noncomputable def f_11 : (Fin 4 → ℝ) → ℝ := fun x => f_5 x + f_6 x
private noncomputable def f_12 : (Fin 4 → ℝ) → ℝ := fun x => f_11 x + f_7 x
private noncomputable def f_13 : (Fin 4 → ℝ) → ℝ := fun x => f_8 x + f_9 x
private noncomputable def f_14 : (Fin 4 → ℝ) → ℝ := fun x => f_13 x + f_10 x
private noncomputable def f_15 : (Fin 4 → ℝ) → ℝ := fun x => f_12 x + f_14 x
private noncomputable def f_16 : (Fin 4 → ℝ) → ℝ := fun _ => ((((( ⟨(2 : Int), 0⟩ : QR).n : ℚ) / (((( ⟨(2 : Int), 0⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def f_17 : (Fin 4 → ℝ) → ℝ := fun x => f_5 x * f_8 x
private noncomputable def f_18 : (Fin 4 → ℝ) → ℝ := fun x => f_5 x + f_8 x
private noncomputable def f_19 : (Fin 4 → ℝ) → ℝ := fun x => f_16 x * f_18 x
private noncomputable def f_20 : (Fin 4 → ℝ) → ℝ := fun x => f_15 x - f_19 x
private noncomputable def f_21 : (Fin 4 → ℝ) → ℝ := fun x => f_17 x * f_20 x
private noncomputable def f_22 : (Fin 4 → ℝ) → ℝ := fun x => f_6 x * f_9 x
private noncomputable def f_23 : (Fin 4 → ℝ) → ℝ := fun x => f_6 x + f_9 x
private noncomputable def f_24 : (Fin 4 → ℝ) → ℝ := fun x => f_16 x * f_23 x
private noncomputable def f_25 : (Fin 4 → ℝ) → ℝ := fun x => f_15 x - f_24 x
private noncomputable def f_26 : (Fin 4 → ℝ) → ℝ := fun x => f_22 x * f_25 x
private noncomputable def f_27 : (Fin 4 → ℝ) → ℝ := fun x => f_7 x * f_10 x
private noncomputable def f_28 : (Fin 4 → ℝ) → ℝ := fun x => f_7 x + f_10 x
private noncomputable def f_29 : (Fin 4 → ℝ) → ℝ := fun x => f_16 x * f_28 x
private noncomputable def f_30 : (Fin 4 → ℝ) → ℝ := fun x => f_15 x - f_29 x
private noncomputable def f_31 : (Fin 4 → ℝ) → ℝ := fun x => f_27 x * f_30 x
private noncomputable def f_32 : (Fin 4 → ℝ) → ℝ := fun x => f_6 x * f_7 x
private noncomputable def f_33 : (Fin 4 → ℝ) → ℝ := fun x => f_32 x * f_8 x
private noncomputable def f_34 : (Fin 4 → ℝ) → ℝ := fun x => f_5 x * f_7 x
private noncomputable def f_35 : (Fin 4 → ℝ) → ℝ := fun x => f_34 x * f_9 x
private noncomputable def f_36 : (Fin 4 → ℝ) → ℝ := fun x => f_5 x * f_6 x
private noncomputable def f_37 : (Fin 4 → ℝ) → ℝ := fun x => f_36 x * f_10 x
private noncomputable def f_38 : (Fin 4 → ℝ) → ℝ := fun x => f_8 x * f_9 x
private noncomputable def f_39 : (Fin 4 → ℝ) → ℝ := fun x => f_38 x * f_10 x
private noncomputable def f_40 : (Fin 4 → ℝ) → ℝ := fun x => f_21 x + f_26 x
private noncomputable def f_41 : (Fin 4 → ℝ) → ℝ := fun x => f_40 x + f_31 x
private noncomputable def f_42 : (Fin 4 → ℝ) → ℝ := fun x => f_33 x + f_35 x
private noncomputable def f_43 : (Fin 4 → ℝ) → ℝ := fun x => f_37 x + f_39 x
private noncomputable def f_44 : (Fin 4 → ℝ) → ℝ := fun x => f_42 x + f_43 x
private noncomputable def f_45 : (Fin 4 → ℝ) → ℝ := fun x => f_41 x - f_44 x
private noncomputable def f_46 : (Fin 4 → ℝ) → ℝ := fun x => Real.sqrt (f_45 x)
private noncomputable def f_47 : (Fin 4 → ℝ) → ℝ := fun x => f_6 x + f_7 x
private noncomputable def f_48 : (Fin 4 → ℝ) → ℝ := fun x => f_47 x + f_9 x
private noncomputable def f_49 : (Fin 4 → ℝ) → ℝ := fun x => f_48 x + f_10 x
private noncomputable def f_50 : (Fin 4 → ℝ) → ℝ := fun x => f_16 x * f_8 x
private noncomputable def f_51 : (Fin 4 → ℝ) → ℝ := fun x => f_5 x + f_50 x
private noncomputable def f_52 : (Fin 4 → ℝ) → ℝ := fun x => f_49 x - f_51 x
private noncomputable def f_53 : (Fin 4 → ℝ) → ℝ := fun x => f_5 x * f_52 x
private noncomputable def f_54 : (Fin 4 → ℝ) → ℝ := fun x => f_6 x * f_9 x
private noncomputable def f_55 : (Fin 4 → ℝ) → ℝ := fun x => f_53 x + f_54 x
private noncomputable def f_56 : (Fin 4 → ℝ) → ℝ := fun x => f_7 x * f_10 x
private noncomputable def f_57 : (Fin 4 → ℝ) → ℝ := fun x => f_55 x + f_56 x
private noncomputable def f_58 : (Fin 4 → ℝ) → ℝ := fun x => f_6 x * f_7 x
private noncomputable def f_59 : (Fin 4 → ℝ) → ℝ := fun x => f_9 x * f_10 x
private noncomputable def f_60 : (Fin 4 → ℝ) → ℝ := fun x => f_58 x + f_59 x
private noncomputable def f_61 : (Fin 4 → ℝ) → ℝ := fun x => f_57 x - f_60 x
private noncomputable def f_62 : (Fin 4 → ℝ) → ℝ := fun x => f_7 x + f_5 x
private noncomputable def f_63 : (Fin 4 → ℝ) → ℝ := fun x => f_62 x + f_10 x
private noncomputable def f_64 : (Fin 4 → ℝ) → ℝ := fun x => f_63 x + f_8 x
private noncomputable def f_65 : (Fin 4 → ℝ) → ℝ := fun x => f_16 x * f_9 x
private noncomputable def f_66 : (Fin 4 → ℝ) → ℝ := fun x => f_6 x + f_65 x
private noncomputable def f_67 : (Fin 4 → ℝ) → ℝ := fun x => f_64 x - f_66 x
private noncomputable def f_68 : (Fin 4 → ℝ) → ℝ := fun x => f_6 x * f_67 x
private noncomputable def f_69 : (Fin 4 → ℝ) → ℝ := fun x => f_7 x * f_10 x
private noncomputable def f_70 : (Fin 4 → ℝ) → ℝ := fun x => f_68 x + f_69 x
private noncomputable def f_71 : (Fin 4 → ℝ) → ℝ := fun x => f_5 x * f_8 x
private noncomputable def f_72 : (Fin 4 → ℝ) → ℝ := fun x => f_70 x + f_71 x
private noncomputable def f_73 : (Fin 4 → ℝ) → ℝ := fun x => f_7 x * f_5 x
private noncomputable def f_74 : (Fin 4 → ℝ) → ℝ := fun x => f_10 x * f_8 x
private noncomputable def f_75 : (Fin 4 → ℝ) → ℝ := fun x => f_73 x + f_74 x
private noncomputable def f_76 : (Fin 4 → ℝ) → ℝ := fun x => f_72 x - f_75 x
private noncomputable def f_77 : (Fin 4 → ℝ) → ℝ := fun x => f_5 x + f_6 x
private noncomputable def f_78 : (Fin 4 → ℝ) → ℝ := fun x => f_77 x + f_8 x
private noncomputable def f_79 : (Fin 4 → ℝ) → ℝ := fun x => f_78 x + f_9 x
private noncomputable def f_80 : (Fin 4 → ℝ) → ℝ := fun x => f_16 x * f_10 x
private noncomputable def f_81 : (Fin 4 → ℝ) → ℝ := fun x => f_7 x + f_80 x
private noncomputable def f_82 : (Fin 4 → ℝ) → ℝ := fun x => f_79 x - f_81 x
private noncomputable def f_83 : (Fin 4 → ℝ) → ℝ := fun x => f_7 x * f_82 x
private noncomputable def f_84 : (Fin 4 → ℝ) → ℝ := fun x => f_5 x * f_8 x
private noncomputable def f_85 : (Fin 4 → ℝ) → ℝ := fun x => f_83 x + f_84 x
private noncomputable def f_86 : (Fin 4 → ℝ) → ℝ := fun x => f_6 x * f_9 x
private noncomputable def f_87 : (Fin 4 → ℝ) → ℝ := fun x => f_85 x + f_86 x
private noncomputable def f_88 : (Fin 4 → ℝ) → ℝ := fun x => f_5 x * f_6 x
private noncomputable def f_89 : (Fin 4 → ℝ) → ℝ := fun x => f_8 x * f_9 x
private noncomputable def f_90 : (Fin 4 → ℝ) → ℝ := fun x => f_88 x + f_89 x
private noncomputable def f_91 : (Fin 4 → ℝ) → ℝ := fun x => f_87 x - f_90 x
private noncomputable def f_92 : (Fin 4 → ℝ) → ℝ := fun _ => val829 3
private noncomputable def f_93 : (Fin 4 → ℝ) → ℝ := fun _ => val829 4
private noncomputable def f_94 : (Fin 4 → ℝ) → ℝ := fun _ => ((((( ⟨(1 : Int), 1⟩ : QR).n : ℚ) / (((( ⟨(1 : Int), 1⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def f_95 : (Fin 4 → ℝ) → ℝ := fun x => f_93 x - f_92 x
private noncomputable def f_96 : (Fin 4 → ℝ) → ℝ := fun x => f_94 x * f_95 x
private noncomputable def f_97 : (Fin 4 → ℝ) → ℝ := fun x => f_92 x + f_96 x
private noncomputable def f_98 : (Fin 4 → ℝ) → ℝ := fun x => f_16 x * f_0 x
private noncomputable def f_99 : (Fin 4 → ℝ) → ℝ := fun x => f_98 x * f_46 x
private noncomputable def f_100 : (Fin 4 → ℝ) → ℝ := fun _ => ((((( ⟨(0 : Int), 0⟩ : QR).n : ℚ) / (((( ⟨(0 : Int), 0⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def f_101 : (Fin 4 → ℝ) → ℝ := fun x => f_100 x - f_61 x
private noncomputable def f_102 : (Fin 4 → ℝ) → ℝ := fun x => (f_99 x)⁻¹
private noncomputable def f_103 : (Fin 4 → ℝ) → ℝ := fun x => f_101 x * f_102 x
private noncomputable def f_104 : (Fin 4 → ℝ) → ℝ := fun x => Real.arctan (f_103 x)
private noncomputable def f_105 : (Fin 4 → ℝ) → ℝ := fun x => f_16 x * f_1 x
private noncomputable def f_106 : (Fin 4 → ℝ) → ℝ := fun x => f_105 x * f_46 x
private noncomputable def f_107 : (Fin 4 → ℝ) → ℝ := fun x => f_100 x - f_76 x
private noncomputable def f_108 : (Fin 4 → ℝ) → ℝ := fun x => (f_106 x)⁻¹
private noncomputable def f_109 : (Fin 4 → ℝ) → ℝ := fun x => f_107 x * f_108 x
private noncomputable def f_110 : (Fin 4 → ℝ) → ℝ := fun x => Real.arctan (f_109 x)
private noncomputable def f_111 : (Fin 4 → ℝ) → ℝ := fun x => f_16 x * f_2 x
private noncomputable def f_112 : (Fin 4 → ℝ) → ℝ := fun x => f_111 x * f_46 x
private noncomputable def f_113 : (Fin 4 → ℝ) → ℝ := fun x => f_100 x - f_91 x
private noncomputable def f_114 : (Fin 4 → ℝ) → ℝ := fun x => (f_112 x)⁻¹
private noncomputable def f_115 : (Fin 4 → ℝ) → ℝ := fun x => f_113 x * f_114 x
private noncomputable def f_116 : (Fin 4 → ℝ) → ℝ := fun x => Real.arctan (f_115 x)
private noncomputable def f_117 : (Fin 4 → ℝ) → ℝ := fun _ => ((((( ⟨(1 : Int), 0⟩ : QR).n : ℚ) / (((( ⟨(1 : Int), 0⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def f_118 : (Fin 4 → ℝ) → ℝ := fun _ => val829 5
private noncomputable def f_119 : (Fin 4 → ℝ) → ℝ := fun x => f_0 x - f_16 x
private noncomputable def f_120 : (Fin 4 → ℝ) → ℝ := fun x => f_118 x * f_119 x
private noncomputable def f_121 : (Fin 4 → ℝ) → ℝ := fun x => f_117 x + f_120 x
private noncomputable def f_122 : (Fin 4 → ℝ) → ℝ := fun x => f_1 x - f_16 x
private noncomputable def f_123 : (Fin 4 → ℝ) → ℝ := fun x => f_118 x * f_122 x
private noncomputable def f_124 : (Fin 4 → ℝ) → ℝ := fun x => f_117 x + f_123 x
private noncomputable def f_125 : (Fin 4 → ℝ) → ℝ := fun x => f_2 x - f_16 x
private noncomputable def f_126 : (Fin 4 → ℝ) → ℝ := fun x => f_118 x * f_125 x
private noncomputable def f_127 : (Fin 4 → ℝ) → ℝ := fun x => f_117 x + f_126 x
private noncomputable def f_128 : (Fin 4 → ℝ) → ℝ := fun x => f_121 x + f_124 x
private noncomputable def f_129 : (Fin 4 → ℝ) → ℝ := fun x => f_128 x + f_127 x
private noncomputable def f_130 : (Fin 4 → ℝ) → ℝ := fun x => f_129 x * f_97 x
private noncomputable def f_131 : (Fin 4 → ℝ) → ℝ := fun x => f_121 x * f_104 x
private noncomputable def f_132 : (Fin 4 → ℝ) → ℝ := fun x => f_124 x * f_110 x
private noncomputable def f_133 : (Fin 4 → ℝ) → ℝ := fun x => f_131 x + f_132 x
private noncomputable def f_134 : (Fin 4 → ℝ) → ℝ := fun x => f_127 x * f_116 x
private noncomputable def f_135 : (Fin 4 → ℝ) → ℝ := fun x => f_133 x + f_134 x
private noncomputable def f_136 : (Fin 4 → ℝ) → ℝ := fun x => f_130 x + f_135 x
private noncomputable def f_137 : (Fin 4 → ℝ) → ℝ := fun _ => val829 6
private noncomputable def f_138 : (Fin 4 → ℝ) → ℝ := fun x => f_136 x - f_137 x
private noncomputable def f_139 : (Fin 4 → ℝ) → ℝ := fun _ => ((((( ⟨(369 : Int), 499⟩ : QR).n : ℚ) / (((( ⟨(369 : Int), 499⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def f_140 : (Fin 4 → ℝ) → ℝ := fun x => f_138 x - f_139 x
private theorem fold_B_raw (s0 s1 s2 s3 : QR) :
    Fold evalFun829 (nodesB s0 s1 s2 s3) [] = some (f_140 :: [f_139, f_138, f_137, f_136, f_135, f_134, f_133, f_132, f_131, f_130, f_129, f_128, f_127, f_126, f_125, f_124, f_123, f_122, f_121, f_120, f_119, f_118, f_117, f_116, f_115, f_114, f_113, f_112, f_111, f_110, f_109, f_108, f_107, f_106, f_105, f_104, f_103, f_102, f_101, f_100, f_99, f_98, f_97, f_96, f_95, f_94, f_93, f_92, f_91, f_90, f_89, f_88, f_87, f_86, f_85, f_84, f_83, f_82, f_81, f_80, f_79, f_78, f_77, f_76, f_75, f_74, f_73, f_72, f_71, f_70, f_69, f_68, f_67, f_66, f_65, f_64, f_63, f_62, f_61, f_60, f_59, f_58, f_57, f_56, f_55, f_54, f_53, f_52, f_51, f_50, f_49, f_48, f_47, f_46, f_45, f_44, f_43, f_42, f_41, f_40, f_39, f_38, f_37, f_36, f_35, f_34, f_33, f_32, f_31, f_30, f_29, f_28, f_27, f_26, f_25, f_24, f_23, f_22, f_21, f_20, f_19, f_18, f_17, f_16, f_15, f_14, f_13, f_12, f_11, f_10, f_9, f_8, f_7, f_6, f_5, f_4, f_3, f_2, f_1, f_0]) := by
  dsimp only [nodesB, nodesBPre, nodesBPost, mkSqrtB, List.cons_append, List.nil_append]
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
  refine fold_step (f := f_140) rfl ?_
  rfl
noncomputable def targetMainB (x : Fin 4 → ℝ) : ℝ :=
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
  let t11 : ℝ := t5 + t6
  let t12 : ℝ := t11 + t7
  let t13 : ℝ := t8 + t9
  let t14 : ℝ := t13 + t10
  let t15 : ℝ := t12 + t14
  let t16 : ℝ := ((2 : ℝ) / ((1 : ℕ)))
  let t17 : ℝ := t5 * t8
  let t18 : ℝ := t5 + t8
  let t19 : ℝ := t16 * t18
  let t20 : ℝ := t15 - t19
  let t21 : ℝ := t17 * t20
  let t22 : ℝ := t6 * t9
  let t23 : ℝ := t6 + t9
  let t24 : ℝ := t16 * t23
  let t25 : ℝ := t15 - t24
  let t26 : ℝ := t22 * t25
  let t27 : ℝ := t7 * t10
  let t28 : ℝ := t7 + t10
  let t29 : ℝ := t16 * t28
  let t30 : ℝ := t15 - t29
  let t31 : ℝ := t27 * t30
  let t32 : ℝ := t6 * t7
  let t33 : ℝ := t32 * t8
  let t34 : ℝ := t5 * t7
  let t35 : ℝ := t34 * t9
  let t36 : ℝ := t5 * t6
  let t37 : ℝ := t36 * t10
  let t38 : ℝ := t8 * t9
  let t39 : ℝ := t38 * t10
  let t40 : ℝ := t21 + t26
  let t41 : ℝ := t40 + t31
  let t42 : ℝ := t33 + t35
  let t43 : ℝ := t37 + t39
  let t44 : ℝ := t42 + t43
  let t45 : ℝ := t41 - t44
  let t46 : ℝ := Real.sqrt t45
  let t47 : ℝ := t6 + t7
  let t48 : ℝ := t47 + t9
  let t49 : ℝ := t48 + t10
  let t50 : ℝ := t16 * t8
  let t51 : ℝ := t5 + t50
  let t52 : ℝ := t49 - t51
  let t53 : ℝ := t5 * t52
  let t54 : ℝ := t6 * t9
  let t55 : ℝ := t53 + t54
  let t56 : ℝ := t7 * t10
  let t57 : ℝ := t55 + t56
  let t58 : ℝ := t6 * t7
  let t59 : ℝ := t9 * t10
  let t60 : ℝ := t58 + t59
  let t61 : ℝ := t57 - t60
  let t62 : ℝ := t7 + t5
  let t63 : ℝ := t62 + t10
  let t64 : ℝ := t63 + t8
  let t65 : ℝ := t16 * t9
  let t66 : ℝ := t6 + t65
  let t67 : ℝ := t64 - t66
  let t68 : ℝ := t6 * t67
  let t69 : ℝ := t7 * t10
  let t70 : ℝ := t68 + t69
  let t71 : ℝ := t5 * t8
  let t72 : ℝ := t70 + t71
  let t73 : ℝ := t7 * t5
  let t74 : ℝ := t10 * t8
  let t75 : ℝ := t73 + t74
  let t76 : ℝ := t72 - t75
  let t77 : ℝ := t5 + t6
  let t78 : ℝ := t77 + t8
  let t79 : ℝ := t78 + t9
  let t80 : ℝ := t16 * t10
  let t81 : ℝ := t7 + t80
  let t82 : ℝ := t79 - t81
  let t83 : ℝ := t7 * t82
  let t84 : ℝ := t5 * t8
  let t85 : ℝ := t83 + t84
  let t86 : ℝ := t6 * t9
  let t87 : ℝ := t85 + t86
  let t88 : ℝ := t5 * t6
  let t89 : ℝ := t8 * t9
  let t90 : ℝ := t88 + t89
  let t91 : ℝ := t87 - t90
  let t92 : ℝ := val829 3
  let t93 : ℝ := val829 4
  let t94 : ℝ := ((1 : ℝ) / ((2 : ℕ)))
  let t95 : ℝ := t93 - t92
  let t96 : ℝ := t94 * t95
  let t97 : ℝ := t92 + t96
  let t98 : ℝ := t16 * t0
  let t99 : ℝ := t98 * t46
  let t100 : ℝ := ((0 : ℝ) / ((1 : ℕ)))
  let t101 : ℝ := t100 - t61
  let t102 : ℝ := (t99)⁻¹
  let t103 : ℝ := t101 * t102
  let t104 : ℝ := Real.arctan t103
  let t105 : ℝ := t16 * t1
  let t106 : ℝ := t105 * t46
  let t107 : ℝ := t100 - t76
  let t108 : ℝ := (t106)⁻¹
  let t109 : ℝ := t107 * t108
  let t110 : ℝ := Real.arctan t109
  let t111 : ℝ := t16 * t2
  let t112 : ℝ := t111 * t46
  let t113 : ℝ := t100 - t91
  let t114 : ℝ := (t112)⁻¹
  let t115 : ℝ := t113 * t114
  let t116 : ℝ := Real.arctan t115
  let t117 : ℝ := ((1 : ℝ) / ((1 : ℕ)))
  let t118 : ℝ := val829 5
  let t119 : ℝ := t0 - t16
  let t120 : ℝ := t118 * t119
  let t121 : ℝ := t117 + t120
  let t122 : ℝ := t1 - t16
  let t123 : ℝ := t118 * t122
  let t124 : ℝ := t117 + t123
  let t125 : ℝ := t2 - t16
  let t126 : ℝ := t118 * t125
  let t127 : ℝ := t117 + t126
  let t128 : ℝ := t121 + t124
  let t129 : ℝ := t128 + t127
  let t130 : ℝ := t129 * t97
  let t131 : ℝ := t121 * t104
  let t132 : ℝ := t124 * t110
  let t133 : ℝ := t131 + t132
  let t134 : ℝ := t127 * t116
  let t135 : ℝ := t133 + t134
  let t136 : ℝ := t130 + t135
  let t137 : ℝ := val829 6
  let t138 : ℝ := t136 - t137
  let t139 : ℝ := ((369 : ℝ) / ((500 : ℕ)))
  let t140 : ℝ := t138 - t139
  t140
private theorem f_root_eq (s0 s1 s2 s3 : QR) : f_140 = targetMainB := by
  funext x
  simp only [f_140, f_139, f_138, f_137, f_136, f_135, f_134, f_133, f_132, f_131, f_130, f_129, f_128, f_127, f_126, f_125, f_124, f_123, f_122, f_121, f_120, f_119, f_118, f_117, f_116, f_115, f_114, f_113, f_112, f_111, f_110, f_109, f_108, f_107, f_106, f_105, f_104, f_103, f_102, f_101, f_100, f_99, f_98, f_97, f_96, f_95, f_94, f_93, f_92, f_91, f_90, f_89, f_88, f_87, f_86, f_85, f_84, f_83, f_82, f_81, f_80, f_79, f_78, f_77, f_76, f_75, f_74, f_73, f_72, f_71, f_70, f_69, f_68, f_67, f_66, f_65, f_64, f_63, f_62, f_61, f_60, f_59, f_58, f_57, f_56, f_55, f_54, f_53, f_52, f_51, f_50, f_49, f_48, f_47, f_46, f_45, f_44, f_43, f_42, f_41, f_40, f_39, f_38, f_37, f_36, f_35, f_34, f_33, f_32, f_31, f_30, f_29, f_28, f_27, f_26, f_25, f_24, f_23, f_22, f_21, f_20, f_19, f_18, f_17, f_16, f_15, f_14, f_13, f_12, f_11, f_10, f_9, f_8, f_7, f_6, f_5, f_4, f_3, f_2, f_1, f_0, targetMainB, show (⟨0, by omega⟩ : Fin 4) = 0 from rfl, show (⟨1, by omega⟩ : Fin 4) = 1 from rfl, show (⟨2, by omega⟩ : Fin 4) = 2 from rfl, show (⟨3, by omega⟩ : Fin 4) = 3 from rfl]
  norm_num
theorem fold_B (s0 s1 s2 s3 : QR) :
    ∃ fs, Fold evalFun829 (nodesB s0 s1 s2 s3) [] = some (targetMainB :: fs) := by
  rw [← f_root_eq s0 s1 s2 s3]; exact ⟨_, fold_B_raw s0 s1 s2 s3⟩

theorem leafB (lo hi cq wq : Fin 4 → QR) (s0 s1 s2 s3 : QR)
    (hok : boxOkBN lo hi cq wq = true)
    (hpack : pCheckFuseSymK2 lit7P829 (wp829 ⟨lo, hi, cq, wq, nodesB s0 s1 s2 s3⟩)
      ⟨lo, hi, cq, wq, nodesB s0 s1 s2 s3⟩ = true) :
    ∀ x, (BoxN.mk lo hi).mem x → 0 < targetMainB x :=
  leaf829_of_packed lo hi cq wq (nodesB s0 s1 s2 s3)
    (nodesB_pre829 s0 s1 s2 s3) (fold_B s0 s1 s2 s3) hok hpack

#print axioms leafB

end Kepler.Text.TaylorSecond.NLI6.Has1Family
