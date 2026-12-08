/-
Kepler.Text.TaylorSecond.NLI6.Wkg2D.WkgBase2DAlign — lane `tsk-wkguesb-2d-close-w2`
(2026-12-09).  2D base-face certificate: 80-node DAG (1 sqrt at node 11, 6 tag-11 atans); mechanical mirror `fDAG2F` (per-leaf sqrt brackets via `mkSqrtNode`), `preW` proof, fold alignment.
Generated whole-file by `emit_aligns.py`; DAG from scout lane
`tsk-wkguesb-2d-mono-scout-w1` (WKGUESB-2D-GO), re-verified leaf-by-leaf
through the packed K2 mirror (330/330, `logs/verify_all_w2.log`).
Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/

import Kepler.Text.TaylorSecond.NLI6.Wkg2D.WkgKit
import Mathlib.Data.Fin.VecNotation

namespace Kepler.Text.TaylorSecond.NLI6.Wkg2D.WkgBase2DAlign

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero)
open Kepler.Text.TaylorSecond.NLI6.Wkg2D

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-! ## 1. The declarative root: mechanical let-chain mirror of the 80-node DAG -/

noncomputable def fDAG2F (x : Fin 2 → ℝ) : ℝ :=
  let v0 := x ⟨0, by omega⟩
  let v1 := x ⟨1, by omega⟩
  let v2 := v0 * v0
  let v3 := v1 * v1
  let v4 := v2 * v3
  let v5 := v2 + v3
  let v6 := (((((⟨(160401 : Int), 9999⟩ : QR).n : ℚ) / ((((⟨(160401 : Int), 9999⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
  let v7 := (((((⟨(160801 : Int), 24999999⟩ : QR).n : ℚ) / ((((⟨(160801 : Int), 24999999⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
  let v8 := v6 - v5
  let v9 := v4 * v8
  let v10 := v9 - v7
  let v11 := Real.sqrt (v10)
  let v12 := (((((⟨(2 : Int), 0⟩ : QR).n : ℚ) / ((((⟨(2 : Int), 0⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
  let v13 := v12 * v3
  let v14 := v2 + v13
  let v15 := v14 - v6
  let v16 := v2 * v15
  let v17 := v12 * v2
  let v18 := v17 + v3
  let v19 := v18 - v6
  let v20 := v3 * v19
  let v21 := (((((⟨(401 : Int), 9999⟩ : QR).n : ℚ) / ((((⟨(401 : Int), 9999⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
  let v22 := (((((⟨(-32240801 : Int), 99999999⟩ : QR).n : ℚ) / ((((⟨(-32240801 : Int), 99999999⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
  let v23 := v21 * v5
  let v24 := v4 + v23
  let v25 := v24 + v22
  let v26 := (((((⟨(-401 : Int), 1249⟩ : QR).n : ℚ) / ((((⟨(-401 : Int), 1249⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
  let v27 := v4 + v26
  let v28 := (((((⟨(401 : Int), 1249⟩ : QR).n : ℚ) / ((((⟨(401 : Int), 1249⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
  let v29 := v21 * v2
  let v30 := v4 - v29
  let v31 := v30 + v28
  let v32 := v21 * v3
  let v33 := v4 - v32
  let v34 := v33 + v28
  let v35 := v12 * v11
  let v36 := v0 * v35
  let v37 := v1 * v35
  let v38 := v16 - v36
  let v39 := v16 + v36
  let v40 := (v39)⁻¹
  let v41 := v38 * v40
  let v42 := Real.arctan (v41)
  let v43 := v20 - v37
  let v44 := v20 + v37
  let v45 := (v44)⁻¹
  let v46 := v43 * v45
  let v47 := Real.arctan (v46)
  let v48 := (((((⟨(201 : Int), 49⟩ : QR).n : ℚ) / ((((⟨(201 : Int), 49⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
  let v49 := (((((⟨(4 : Int), 0⟩ : QR).n : ℚ) / ((((⟨(4 : Int), 0⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
  let v50 := v48 * v11
  let v51 := v49 * v11
  let v52 := (v25)⁻¹
  let v53 := v50 * v52
  let v54 := Real.arctan (v53)
  let v55 := (v31)⁻¹
  let v56 := v51 * v55
  let v57 := Real.arctan (v56)
  let v58 := (v27)⁻¹
  let v59 := v51 * v58
  let v60 := Real.arctan (v59)
  let v61 := (v34)⁻¹
  let v62 := v51 * v61
  let v63 := Real.arctan (v62)
  let v64 := (((((⟨(1 : Int), 11⟩ : QR).n : ℚ) / ((((⟨(1 : Int), 11⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
  let v65 := v64 * v11
  let v66 := wVal 3
  let v67 := wVal 1
  let v68 := v42 + v47
  let v69 := v67 * v68
  let v70 := wVal 4
  let v71 := v70 * v54
  let v72 := wVal 5
  let v73 := v57 + v60
  let v74 := v73 + v63
  let v75 := v72 * v74
  let v76 := v65 + v66
  let v77 := v76 - v69
  let v78 := v77 - v71
  let v79 := v78 - v75
  v79

/-! ## 2. The shared DAG template -/

def nodesPre : List (NNode 2) := [
  ⟨1, 0, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 2⟩,
  ⟨1, 1, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 2⟩,
  ⟨4, 0, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 2⟩,
  ⟨4, 1, 1, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 2⟩,
  ⟨4, 2, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 2⟩,
  ⟨2, 2, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 2⟩,
  ⟨0, 0, 0, ⟨(160401 : Int), 9999⟩, dZero, dZero, dZero, 0, 0, dZeroJet 2⟩,
  ⟨0, 0, 0, ⟨(160801 : Int), 24999999⟩, dZero, dZero, dZero, 0, 0, dZeroJet 2⟩,
  ⟨3, 6, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 2⟩,
  ⟨4, 4, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 2⟩,
  ⟨3, 9, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 2⟩
]

def mkSqrtNode (s0 s1 s2 s3 : QR) : NNode 2 := ⟨6, 10, 0, s0, s1, s2, s3, 0, 0, dZeroJet 2⟩

def nodesPost : List (NNode 2) := [
  ⟨0, 0, 0, ⟨(2 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 2⟩,
  ⟨4, 12, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 2⟩,
  ⟨2, 2, 13, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 2⟩,
  ⟨3, 14, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 2⟩,
  ⟨4, 2, 15, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 2⟩,
  ⟨4, 12, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 2⟩,
  ⟨2, 17, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 2⟩,
  ⟨3, 18, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 2⟩,
  ⟨4, 3, 19, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 2⟩,
  ⟨0, 0, 0, ⟨(401 : Int), 9999⟩, dZero, dZero, dZero, 0, 0, dZeroJet 2⟩,
  ⟨0, 0, 0, ⟨(-32240801 : Int), 99999999⟩, dZero, dZero, dZero, 0, 0, dZeroJet 2⟩,
  ⟨4, 21, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 2⟩,
  ⟨2, 4, 23, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 2⟩,
  ⟨2, 24, 22, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 2⟩,
  ⟨0, 0, 0, ⟨(-401 : Int), 1249⟩, dZero, dZero, dZero, 0, 0, dZeroJet 2⟩,
  ⟨2, 4, 26, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 2⟩,
  ⟨0, 0, 0, ⟨(401 : Int), 1249⟩, dZero, dZero, dZero, 0, 0, dZeroJet 2⟩,
  ⟨4, 21, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 2⟩,
  ⟨3, 4, 29, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 2⟩,
  ⟨2, 30, 28, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 2⟩,
  ⟨4, 21, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 2⟩,
  ⟨3, 4, 32, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 2⟩,
  ⟨2, 33, 28, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 2⟩,
  ⟨4, 12, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 2⟩,
  ⟨4, 0, 35, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 2⟩,
  ⟨4, 1, 35, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 2⟩,
  ⟨3, 16, 36, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 2⟩,
  ⟨2, 16, 36, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 2⟩,
  ⟨5, 39, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 2⟩,
  ⟨4, 38, 40, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 2⟩,
  ⟨11, 41, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 2⟩,
  ⟨3, 20, 37, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 2⟩,
  ⟨2, 20, 37, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 2⟩,
  ⟨5, 44, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 2⟩,
  ⟨4, 43, 45, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 2⟩,
  ⟨11, 46, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 2⟩,
  ⟨0, 0, 0, ⟨(201 : Int), 49⟩, dZero, dZero, dZero, 0, 0, dZeroJet 2⟩,
  ⟨0, 0, 0, ⟨(4 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 2⟩,
  ⟨4, 48, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 2⟩,
  ⟨4, 49, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 2⟩,
  ⟨5, 25, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 2⟩,
  ⟨4, 50, 52, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 2⟩,
  ⟨11, 53, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 2⟩,
  ⟨5, 31, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 2⟩,
  ⟨4, 51, 55, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 2⟩,
  ⟨11, 56, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 2⟩,
  ⟨5, 27, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 2⟩,
  ⟨4, 51, 58, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 2⟩,
  ⟨11, 59, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 2⟩,
  ⟨5, 34, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 2⟩,
  ⟨4, 51, 61, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 2⟩,
  ⟨11, 62, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 2⟩,
  ⟨0, 0, 0, ⟨(1 : Int), 11⟩, dZero, dZero, dZero, 0, 0, dZeroJet 2⟩,
  ⟨4, 64, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 2⟩,
  ⟨7, 3, 0, dZero, dZero, dZero, dZero, 0, 0, (litW 3)⟩,
  ⟨7, 1, 0, dZero, dZero, dZero, dZero, 0, 0, (litW 1)⟩,
  ⟨2, 42, 47, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 2⟩,
  ⟨4, 67, 68, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 2⟩,
  ⟨7, 4, 0, dZero, dZero, dZero, dZero, 0, 0, (litW 4)⟩,
  ⟨4, 70, 54, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 2⟩,
  ⟨7, 5, 0, dZero, dZero, dZero, dZero, 0, 0, (litW 5)⟩,
  ⟨2, 57, 60, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 2⟩,
  ⟨2, 73, 63, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 2⟩,
  ⟨4, 72, 74, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 2⟩,
  ⟨2, 65, 66, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 2⟩,
  ⟨3, 76, 69, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 2⟩,
  ⟨3, 77, 71, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 2⟩,
  ⟨3, 78, 75, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 2⟩
]

def nodesW (s0 s1 s2 s3 : QR) : List (NNode 2) :=
  nodesPre ++ [mkSqrtNode s0 s1 s2 s3] ++ nodesPost

theorem nodesPre_preW : nodesPre.all preW = true := by decide +kernel

theorem nodesPost_preW : nodesPost.all preW = true := by decide +kernel

theorem sqrtNode_preW (s0 s1 s2 s3 : QR) : preW (mkSqrtNode s0 s1 s2 s3) = true := rfl

theorem nodesW_preW (s0 s1 s2 s3 : QR) : (nodesW s0 s1 s2 s3).all preW = true := by
  simp only [nodesW, List.all_append, List.all_cons, List.all_nil,
    nodesPre_preW, nodesPost_preW, sqrtNode_preW, Bool.and_true]

/-! ## 3. Positional function fold -/

private noncomputable def fW0 : (Fin 2 → ℝ) → ℝ := fun x => x ⟨0, by omega⟩
private noncomputable def fW1 : (Fin 2 → ℝ) → ℝ := fun x => x ⟨1, by omega⟩
private noncomputable def fW2 : (Fin 2 → ℝ) → ℝ := fun x => fW0 x * fW0 x
private noncomputable def fW3 : (Fin 2 → ℝ) → ℝ := fun x => fW1 x * fW1 x
private noncomputable def fW4 : (Fin 2 → ℝ) → ℝ := fun x => fW2 x * fW3 x
private noncomputable def fW5 : (Fin 2 → ℝ) → ℝ := fun x => fW2 x + fW3 x
private noncomputable def fW6 : (Fin 2 → ℝ) → ℝ := fun _ => (((((⟨(160401 : Int), 9999⟩ : QR).n : ℚ) / ((((⟨(160401 : Int), 9999⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def fW7 : (Fin 2 → ℝ) → ℝ := fun _ => (((((⟨(160801 : Int), 24999999⟩ : QR).n : ℚ) / ((((⟨(160801 : Int), 24999999⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def fW8 : (Fin 2 → ℝ) → ℝ := fun x => fW6 x - fW5 x
private noncomputable def fW9 : (Fin 2 → ℝ) → ℝ := fun x => fW4 x * fW8 x
private noncomputable def fW10 : (Fin 2 → ℝ) → ℝ := fun x => fW9 x - fW7 x
private noncomputable def fW11 : (Fin 2 → ℝ) → ℝ := fun x => Real.sqrt (fW10 x)
private noncomputable def fW12 : (Fin 2 → ℝ) → ℝ := fun _ => (((((⟨(2 : Int), 0⟩ : QR).n : ℚ) / ((((⟨(2 : Int), 0⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def fW13 : (Fin 2 → ℝ) → ℝ := fun x => fW12 x * fW3 x
private noncomputable def fW14 : (Fin 2 → ℝ) → ℝ := fun x => fW2 x + fW13 x
private noncomputable def fW15 : (Fin 2 → ℝ) → ℝ := fun x => fW14 x - fW6 x
private noncomputable def fW16 : (Fin 2 → ℝ) → ℝ := fun x => fW2 x * fW15 x
private noncomputable def fW17 : (Fin 2 → ℝ) → ℝ := fun x => fW12 x * fW2 x
private noncomputable def fW18 : (Fin 2 → ℝ) → ℝ := fun x => fW17 x + fW3 x
private noncomputable def fW19 : (Fin 2 → ℝ) → ℝ := fun x => fW18 x - fW6 x
private noncomputable def fW20 : (Fin 2 → ℝ) → ℝ := fun x => fW3 x * fW19 x
private noncomputable def fW21 : (Fin 2 → ℝ) → ℝ := fun _ => (((((⟨(401 : Int), 9999⟩ : QR).n : ℚ) / ((((⟨(401 : Int), 9999⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def fW22 : (Fin 2 → ℝ) → ℝ := fun _ => (((((⟨(-32240801 : Int), 99999999⟩ : QR).n : ℚ) / ((((⟨(-32240801 : Int), 99999999⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def fW23 : (Fin 2 → ℝ) → ℝ := fun x => fW21 x * fW5 x
private noncomputable def fW24 : (Fin 2 → ℝ) → ℝ := fun x => fW4 x + fW23 x
private noncomputable def fW25 : (Fin 2 → ℝ) → ℝ := fun x => fW24 x + fW22 x
private noncomputable def fW26 : (Fin 2 → ℝ) → ℝ := fun _ => (((((⟨(-401 : Int), 1249⟩ : QR).n : ℚ) / ((((⟨(-401 : Int), 1249⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def fW27 : (Fin 2 → ℝ) → ℝ := fun x => fW4 x + fW26 x
private noncomputable def fW28 : (Fin 2 → ℝ) → ℝ := fun _ => (((((⟨(401 : Int), 1249⟩ : QR).n : ℚ) / ((((⟨(401 : Int), 1249⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def fW29 : (Fin 2 → ℝ) → ℝ := fun x => fW21 x * fW2 x
private noncomputable def fW30 : (Fin 2 → ℝ) → ℝ := fun x => fW4 x - fW29 x
private noncomputable def fW31 : (Fin 2 → ℝ) → ℝ := fun x => fW30 x + fW28 x
private noncomputable def fW32 : (Fin 2 → ℝ) → ℝ := fun x => fW21 x * fW3 x
private noncomputable def fW33 : (Fin 2 → ℝ) → ℝ := fun x => fW4 x - fW32 x
private noncomputable def fW34 : (Fin 2 → ℝ) → ℝ := fun x => fW33 x + fW28 x
private noncomputable def fW35 : (Fin 2 → ℝ) → ℝ := fun x => fW12 x * fW11 x
private noncomputable def fW36 : (Fin 2 → ℝ) → ℝ := fun x => fW0 x * fW35 x
private noncomputable def fW37 : (Fin 2 → ℝ) → ℝ := fun x => fW1 x * fW35 x
private noncomputable def fW38 : (Fin 2 → ℝ) → ℝ := fun x => fW16 x - fW36 x
private noncomputable def fW39 : (Fin 2 → ℝ) → ℝ := fun x => fW16 x + fW36 x
private noncomputable def fW40 : (Fin 2 → ℝ) → ℝ := fun x => (fW39 x)⁻¹
private noncomputable def fW41 : (Fin 2 → ℝ) → ℝ := fun x => fW38 x * fW40 x
private noncomputable def fW42 : (Fin 2 → ℝ) → ℝ := fun x => Real.arctan (fW41 x)
private noncomputable def fW43 : (Fin 2 → ℝ) → ℝ := fun x => fW20 x - fW37 x
private noncomputable def fW44 : (Fin 2 → ℝ) → ℝ := fun x => fW20 x + fW37 x
private noncomputable def fW45 : (Fin 2 → ℝ) → ℝ := fun x => (fW44 x)⁻¹
private noncomputable def fW46 : (Fin 2 → ℝ) → ℝ := fun x => fW43 x * fW45 x
private noncomputable def fW47 : (Fin 2 → ℝ) → ℝ := fun x => Real.arctan (fW46 x)
private noncomputable def fW48 : (Fin 2 → ℝ) → ℝ := fun _ => (((((⟨(201 : Int), 49⟩ : QR).n : ℚ) / ((((⟨(201 : Int), 49⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def fW49 : (Fin 2 → ℝ) → ℝ := fun _ => (((((⟨(4 : Int), 0⟩ : QR).n : ℚ) / ((((⟨(4 : Int), 0⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def fW50 : (Fin 2 → ℝ) → ℝ := fun x => fW48 x * fW11 x
private noncomputable def fW51 : (Fin 2 → ℝ) → ℝ := fun x => fW49 x * fW11 x
private noncomputable def fW52 : (Fin 2 → ℝ) → ℝ := fun x => (fW25 x)⁻¹
private noncomputable def fW53 : (Fin 2 → ℝ) → ℝ := fun x => fW50 x * fW52 x
private noncomputable def fW54 : (Fin 2 → ℝ) → ℝ := fun x => Real.arctan (fW53 x)
private noncomputable def fW55 : (Fin 2 → ℝ) → ℝ := fun x => (fW31 x)⁻¹
private noncomputable def fW56 : (Fin 2 → ℝ) → ℝ := fun x => fW51 x * fW55 x
private noncomputable def fW57 : (Fin 2 → ℝ) → ℝ := fun x => Real.arctan (fW56 x)
private noncomputable def fW58 : (Fin 2 → ℝ) → ℝ := fun x => (fW27 x)⁻¹
private noncomputable def fW59 : (Fin 2 → ℝ) → ℝ := fun x => fW51 x * fW58 x
private noncomputable def fW60 : (Fin 2 → ℝ) → ℝ := fun x => Real.arctan (fW59 x)
private noncomputable def fW61 : (Fin 2 → ℝ) → ℝ := fun x => (fW34 x)⁻¹
private noncomputable def fW62 : (Fin 2 → ℝ) → ℝ := fun x => fW51 x * fW61 x
private noncomputable def fW63 : (Fin 2 → ℝ) → ℝ := fun x => Real.arctan (fW62 x)
private noncomputable def fW64 : (Fin 2 → ℝ) → ℝ := fun _ => (((((⟨(1 : Int), 11⟩ : QR).n : ℚ) / ((((⟨(1 : Int), 11⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def fW65 : (Fin 2 → ℝ) → ℝ := fun x => fW64 x * fW11 x
private noncomputable def fW66 : (Fin 2 → ℝ) → ℝ := fun _ => wVal 3
private noncomputable def fW67 : (Fin 2 → ℝ) → ℝ := fun _ => wVal 1
private noncomputable def fW68 : (Fin 2 → ℝ) → ℝ := fun x => fW42 x + fW47 x
private noncomputable def fW69 : (Fin 2 → ℝ) → ℝ := fun x => fW67 x * fW68 x
private noncomputable def fW70 : (Fin 2 → ℝ) → ℝ := fun _ => wVal 4
private noncomputable def fW71 : (Fin 2 → ℝ) → ℝ := fun x => fW70 x * fW54 x
private noncomputable def fW72 : (Fin 2 → ℝ) → ℝ := fun _ => wVal 5
private noncomputable def fW73 : (Fin 2 → ℝ) → ℝ := fun x => fW57 x + fW60 x
private noncomputable def fW74 : (Fin 2 → ℝ) → ℝ := fun x => fW73 x + fW63 x
private noncomputable def fW75 : (Fin 2 → ℝ) → ℝ := fun x => fW72 x * fW74 x
private noncomputable def fW76 : (Fin 2 → ℝ) → ℝ := fun x => fW65 x + fW66 x
private noncomputable def fW77 : (Fin 2 → ℝ) → ℝ := fun x => fW76 x - fW69 x
private noncomputable def fW78 : (Fin 2 → ℝ) → ℝ := fun x => fW77 x - fW71 x
private noncomputable def fW79 : (Fin 2 → ℝ) → ℝ := fun x => fW78 x - fW75 x

private theorem fold_step {acc : List ((Fin 2 → ℝ) → ℝ)} {nd : NNode 2}
    {rest : List (NNode 2)} {f : (Fin 2 → ℝ) → ℝ}
    {out : Option (List ((Fin 2 → ℝ) → ℝ))}
    (h1 : evalFunW acc nd = some f) (h2 : Fold evalFunW rest (f :: acc) = out) :
    Fold evalFunW (nd :: rest) acc = out := by simp only [Fold, h1, h2]

private theorem fold_nodesW_raw (s0 s1 s2 s3 : QR) : Fold evalFunW (nodesW s0 s1 s2 s3) [] =
    some (fW79 :: [fW78, fW77, fW76, fW75, fW74, fW73, fW72, fW71, fW70, fW69, fW68, fW67, fW66, fW65, fW64, fW63, fW62, fW61, fW60, fW59, fW58, fW57, fW56, fW55, fW54, fW53, fW52, fW51, fW50, fW49, fW48, fW47, fW46, fW45, fW44, fW43, fW42, fW41, fW40, fW39, fW38, fW37, fW36, fW35, fW34, fW33, fW32, fW31, fW30, fW29, fW28, fW27, fW26, fW25, fW24, fW23, fW22, fW21, fW20, fW19, fW18, fW17, fW16, fW15, fW14, fW13, fW12, fW11, fW10, fW9, fW8, fW7, fW6, fW5, fW4, fW3, fW2, fW1, fW0]) := by
  dsimp only [nodesW, nodesPre, nodesPost, mkSqrtNode, List.cons_append, List.nil_append]
  refine fold_step (f := fW0) rfl ?_
  refine fold_step (f := fW1) rfl ?_
  refine fold_step (f := fW2) rfl ?_
  refine fold_step (f := fW3) rfl ?_
  refine fold_step (f := fW4) rfl ?_
  refine fold_step (f := fW5) rfl ?_
  refine fold_step (f := fW6) rfl ?_
  refine fold_step (f := fW7) rfl ?_
  refine fold_step (f := fW8) rfl ?_
  refine fold_step (f := fW9) rfl ?_
  refine fold_step (f := fW10) rfl ?_
  refine fold_step (f := fW11) rfl ?_
  refine fold_step (f := fW12) rfl ?_
  refine fold_step (f := fW13) rfl ?_
  refine fold_step (f := fW14) rfl ?_
  refine fold_step (f := fW15) rfl ?_
  refine fold_step (f := fW16) rfl ?_
  refine fold_step (f := fW17) rfl ?_
  refine fold_step (f := fW18) rfl ?_
  refine fold_step (f := fW19) rfl ?_
  refine fold_step (f := fW20) rfl ?_
  refine fold_step (f := fW21) rfl ?_
  refine fold_step (f := fW22) rfl ?_
  refine fold_step (f := fW23) rfl ?_
  refine fold_step (f := fW24) rfl ?_
  refine fold_step (f := fW25) rfl ?_
  refine fold_step (f := fW26) rfl ?_
  refine fold_step (f := fW27) rfl ?_
  refine fold_step (f := fW28) rfl ?_
  refine fold_step (f := fW29) rfl ?_
  refine fold_step (f := fW30) rfl ?_
  refine fold_step (f := fW31) rfl ?_
  refine fold_step (f := fW32) rfl ?_
  refine fold_step (f := fW33) rfl ?_
  refine fold_step (f := fW34) rfl ?_
  refine fold_step (f := fW35) rfl ?_
  refine fold_step (f := fW36) rfl ?_
  refine fold_step (f := fW37) rfl ?_
  refine fold_step (f := fW38) rfl ?_
  refine fold_step (f := fW39) rfl ?_
  refine fold_step (f := fW40) rfl ?_
  refine fold_step (f := fW41) rfl ?_
  refine fold_step (f := fW42) rfl ?_
  refine fold_step (f := fW43) rfl ?_
  refine fold_step (f := fW44) rfl ?_
  refine fold_step (f := fW45) rfl ?_
  refine fold_step (f := fW46) rfl ?_
  refine fold_step (f := fW47) rfl ?_
  refine fold_step (f := fW48) rfl ?_
  refine fold_step (f := fW49) rfl ?_
  refine fold_step (f := fW50) rfl ?_
  refine fold_step (f := fW51) rfl ?_
  refine fold_step (f := fW52) rfl ?_
  refine fold_step (f := fW53) rfl ?_
  refine fold_step (f := fW54) rfl ?_
  refine fold_step (f := fW55) rfl ?_
  refine fold_step (f := fW56) rfl ?_
  refine fold_step (f := fW57) rfl ?_
  refine fold_step (f := fW58) rfl ?_
  refine fold_step (f := fW59) rfl ?_
  refine fold_step (f := fW60) rfl ?_
  refine fold_step (f := fW61) rfl ?_
  refine fold_step (f := fW62) rfl ?_
  refine fold_step (f := fW63) rfl ?_
  refine fold_step (f := fW64) rfl ?_
  refine fold_step (f := fW65) rfl ?_
  refine fold_step (f := fW66) rfl ?_
  refine fold_step (f := fW67) rfl ?_
  refine fold_step (f := fW68) rfl ?_
  refine fold_step (f := fW69) rfl ?_
  refine fold_step (f := fW70) rfl ?_
  refine fold_step (f := fW71) rfl ?_
  refine fold_step (f := fW72) rfl ?_
  refine fold_step (f := fW73) rfl ?_
  refine fold_step (f := fW74) rfl ?_
  refine fold_step (f := fW75) rfl ?_
  refine fold_step (f := fW76) rfl ?_
  refine fold_step (f := fW77) rfl ?_
  refine fold_step (f := fW78) rfl ?_
  refine fold_step (f := fW79) rfl ?_
  rfl

private theorem fW_root_eq : fW79 = fDAG2F := by
  funext x
  simp only [fDAG2F, fW79, fW78, fW77, fW76, fW75, fW74, fW73, fW72, fW71, fW70, fW69, fW68, fW67, fW66, fW65, fW64, fW63, fW62, fW61, fW60, fW59, fW58, fW57, fW56, fW55, fW54, fW53, fW52, fW51, fW50, fW49, fW48, fW47, fW46, fW45, fW44, fW43, fW42, fW41, fW40, fW39, fW38, fW37, fW36, fW35, fW34, fW33, fW32, fW31, fW30, fW29, fW28, fW27, fW26, fW25, fW24, fW23, fW22, fW21, fW20, fW19, fW18, fW17, fW16, fW15, fW14, fW13, fW12, fW11, fW10, fW9, fW8, fW7, fW6, fW5, fW4, fW3, fW2, fW1, fW0]

theorem fold_nodesW (s0 s1 s2 s3 : QR) : ∃ fs, Fold evalFunW (nodesW s0 s1 s2 s3) [] = some (fDAG2F :: fs) := by
  rw [← fW_root_eq]
  exact ⟨_, fold_nodesW_raw s0 s1 s2 s3⟩

#print axioms fold_nodesW

end Kepler.Text.TaylorSecond.NLI6.Wkg2D.WkgBase2DAlign
