/-
P2RT34 — lane `t11-222-land-w1` (2026-12-06).

Cell 34: 200 leaves (main:125, c126:60, s56:15).
Per-leaf disjunct dispatch + the cell cover through `CT755Cell34.coverTree`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.DeltaXTaylor
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Disj
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc126B5
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB125
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB126
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB127
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB128
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB129
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB130
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Ls56B4

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot755
namespace RT755Cell34

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero toQ_lt toQ_dZero)

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section

/-- Every cell leaf box has a strictly positive lower corner. -/
theorem leafLo_pos (j : Fin 200) (i : Fin 6) :
    (0 : ℚ) < ((CT755Cell34.leafLo j i).toQ) := by
  have h : (dZero.lt (CT755Cell34.leafLo j i)) = true := by
    revert j i
    decide +kernel
  have h2 := (toQ_lt dZero (CT755Cell34.leafLo j i)).mp h
  rwa [toQ_dZero] at h2

/-- Leaf 6095 (main, cell 34 pos 0): `deltaX > 0` on the leaf box. -/
theorem dxp_6095 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨0, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨0, by decide⟩ i)
      (CT755Cell34.leafHi ⟨0, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨0, by decide⟩ i)
      (CT755Cell34.leafHi ⟨0, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6097 (main, cell 34 pos 2): `deltaX > 0` on the leaf box. -/
theorem dxp_6097 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨2, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨2, by decide⟩ i)
      (CT755Cell34.leafHi ⟨2, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨2, by decide⟩ i)
      (CT755Cell34.leafHi ⟨2, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6099 (main, cell 34 pos 4): `deltaX > 0` on the leaf box. -/
theorem dxp_6099 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨4, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨4, by decide⟩ i)
      (CT755Cell34.leafHi ⟨4, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨4, by decide⟩ i)
      (CT755Cell34.leafHi ⟨4, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6101 (main, cell 34 pos 6): `deltaX > 0` on the leaf box. -/
theorem dxp_6101 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨6, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨6, by decide⟩ i)
      (CT755Cell34.leafHi ⟨6, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨6, by decide⟩ i)
      (CT755Cell34.leafHi ⟨6, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6103 (main, cell 34 pos 8): `deltaX > 0` on the leaf box. -/
theorem dxp_6103 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨8, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨8, by decide⟩ i)
      (CT755Cell34.leafHi ⟨8, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨8, by decide⟩ i)
      (CT755Cell34.leafHi ⟨8, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6104 (main, cell 34 pos 9): `deltaX > 0` on the leaf box. -/
theorem dxp_6104 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨9, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨9, by decide⟩ i)
      (CT755Cell34.leafHi ⟨9, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨9, by decide⟩ i)
      (CT755Cell34.leafHi ⟨9, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6105 (main, cell 34 pos 10): `deltaX > 0` on the leaf box. -/
theorem dxp_6105 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨10, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨10, by decide⟩ i)
      (CT755Cell34.leafHi ⟨10, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨10, by decide⟩ i)
      (CT755Cell34.leafHi ⟨10, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6106 (main, cell 34 pos 11): `deltaX > 0` on the leaf box. -/
theorem dxp_6106 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨11, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨11, by decide⟩ i)
      (CT755Cell34.leafHi ⟨11, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨11, by decide⟩ i)
      (CT755Cell34.leafHi ⟨11, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6107 (main, cell 34 pos 12): `deltaX > 0` on the leaf box. -/
theorem dxp_6107 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨12, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨12, by decide⟩ i)
      (CT755Cell34.leafHi ⟨12, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨12, by decide⟩ i)
      (CT755Cell34.leafHi ⟨12, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6108 (main, cell 34 pos 13): `deltaX > 0` on the leaf box. -/
theorem dxp_6108 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨13, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨13, by decide⟩ i)
      (CT755Cell34.leafHi ⟨13, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨13, by decide⟩ i)
      (CT755Cell34.leafHi ⟨13, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6109 (main, cell 34 pos 14): `deltaX > 0` on the leaf box. -/
theorem dxp_6109 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨14, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨14, by decide⟩ i)
      (CT755Cell34.leafHi ⟨14, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨14, by decide⟩ i)
      (CT755Cell34.leafHi ⟨14, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6110 (main, cell 34 pos 15): `deltaX > 0` on the leaf box. -/
theorem dxp_6110 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨15, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨15, by decide⟩ i)
      (CT755Cell34.leafHi ⟨15, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨15, by decide⟩ i)
      (CT755Cell34.leafHi ⟨15, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6111 (main, cell 34 pos 16): `deltaX > 0` on the leaf box. -/
theorem dxp_6111 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨16, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨16, by decide⟩ i)
      (CT755Cell34.leafHi ⟨16, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨16, by decide⟩ i)
      (CT755Cell34.leafHi ⟨16, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6112 (main, cell 34 pos 17): `deltaX > 0` on the leaf box. -/
theorem dxp_6112 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨17, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨17, by decide⟩ i)
      (CT755Cell34.leafHi ⟨17, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨17, by decide⟩ i)
      (CT755Cell34.leafHi ⟨17, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6113 (main, cell 34 pos 18): `deltaX > 0` on the leaf box. -/
theorem dxp_6113 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨18, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨18, by decide⟩ i)
      (CT755Cell34.leafHi ⟨18, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨18, by decide⟩ i)
      (CT755Cell34.leafHi ⟨18, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6116 (main, cell 34 pos 21): `deltaX > 0` on the leaf box. -/
theorem dxp_6116 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨21, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨21, by decide⟩ i)
      (CT755Cell34.leafHi ⟨21, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨21, by decide⟩ i)
      (CT755Cell34.leafHi ⟨21, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6119 (main, cell 34 pos 24): `deltaX > 0` on the leaf box. -/
theorem dxp_6119 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨24, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨24, by decide⟩ i)
      (CT755Cell34.leafHi ⟨24, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨24, by decide⟩ i)
      (CT755Cell34.leafHi ⟨24, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6121 (main, cell 34 pos 26): `deltaX > 0` on the leaf box. -/
theorem dxp_6121 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨26, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨26, by decide⟩ i)
      (CT755Cell34.leafHi ⟨26, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨26, by decide⟩ i)
      (CT755Cell34.leafHi ⟨26, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6122 (main, cell 34 pos 27): `deltaX > 0` on the leaf box. -/
theorem dxp_6122 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨27, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨27, by decide⟩ i)
      (CT755Cell34.leafHi ⟨27, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨27, by decide⟩ i)
      (CT755Cell34.leafHi ⟨27, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6124 (main, cell 34 pos 29): `deltaX > 0` on the leaf box. -/
theorem dxp_6124 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨29, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨29, by decide⟩ i)
      (CT755Cell34.leafHi ⟨29, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨29, by decide⟩ i)
      (CT755Cell34.leafHi ⟨29, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6126 (main, cell 34 pos 31): `deltaX > 0` on the leaf box. -/
theorem dxp_6126 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨31, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨31, by decide⟩ i)
      (CT755Cell34.leafHi ⟨31, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨31, by decide⟩ i)
      (CT755Cell34.leafHi ⟨31, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6128 (main, cell 34 pos 33): `deltaX > 0` on the leaf box. -/
theorem dxp_6128 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨33, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨33, by decide⟩ i)
      (CT755Cell34.leafHi ⟨33, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨33, by decide⟩ i)
      (CT755Cell34.leafHi ⟨33, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6129 (main, cell 34 pos 34): `deltaX > 0` on the leaf box. -/
theorem dxp_6129 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨34, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨34, by decide⟩ i)
      (CT755Cell34.leafHi ⟨34, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨34, by decide⟩ i)
      (CT755Cell34.leafHi ⟨34, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6130 (main, cell 34 pos 35): `deltaX > 0` on the leaf box. -/
theorem dxp_6130 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨35, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨35, by decide⟩ i)
      (CT755Cell34.leafHi ⟨35, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨35, by decide⟩ i)
      (CT755Cell34.leafHi ⟨35, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6131 (main, cell 34 pos 36): `deltaX > 0` on the leaf box. -/
theorem dxp_6131 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨36, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨36, by decide⟩ i)
      (CT755Cell34.leafHi ⟨36, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨36, by decide⟩ i)
      (CT755Cell34.leafHi ⟨36, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6133 (main, cell 34 pos 38): `deltaX > 0` on the leaf box. -/
theorem dxp_6133 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨38, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨38, by decide⟩ i)
      (CT755Cell34.leafHi ⟨38, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨38, by decide⟩ i)
      (CT755Cell34.leafHi ⟨38, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6136 (main, cell 34 pos 41): `deltaX > 0` on the leaf box. -/
theorem dxp_6136 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨41, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨41, by decide⟩ i)
      (CT755Cell34.leafHi ⟨41, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨41, by decide⟩ i)
      (CT755Cell34.leafHi ⟨41, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6139 (main, cell 34 pos 44): `deltaX > 0` on the leaf box. -/
theorem dxp_6139 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨44, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨44, by decide⟩ i)
      (CT755Cell34.leafHi ⟨44, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨44, by decide⟩ i)
      (CT755Cell34.leafHi ⟨44, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6142 (main, cell 34 pos 47): `deltaX > 0` on the leaf box. -/
theorem dxp_6142 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨47, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨47, by decide⟩ i)
      (CT755Cell34.leafHi ⟨47, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨47, by decide⟩ i)
      (CT755Cell34.leafHi ⟨47, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6144 (main, cell 34 pos 49): `deltaX > 0` on the leaf box. -/
theorem dxp_6144 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨49, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨49, by decide⟩ i)
      (CT755Cell34.leafHi ⟨49, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨49, by decide⟩ i)
      (CT755Cell34.leafHi ⟨49, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6146 (main, cell 34 pos 51): `deltaX > 0` on the leaf box. -/
theorem dxp_6146 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨51, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨51, by decide⟩ i)
      (CT755Cell34.leafHi ⟨51, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨51, by decide⟩ i)
      (CT755Cell34.leafHi ⟨51, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6148 (main, cell 34 pos 53): `deltaX > 0` on the leaf box. -/
theorem dxp_6148 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨53, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨53, by decide⟩ i)
      (CT755Cell34.leafHi ⟨53, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨53, by decide⟩ i)
      (CT755Cell34.leafHi ⟨53, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6150 (main, cell 34 pos 55): `deltaX > 0` on the leaf box. -/
theorem dxp_6150 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨55, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨55, by decide⟩ i)
      (CT755Cell34.leafHi ⟨55, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨55, by decide⟩ i)
      (CT755Cell34.leafHi ⟨55, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6152 (main, cell 34 pos 57): `deltaX > 0` on the leaf box. -/
theorem dxp_6152 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨57, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨57, by decide⟩ i)
      (CT755Cell34.leafHi ⟨57, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨57, by decide⟩ i)
      (CT755Cell34.leafHi ⟨57, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6153 (main, cell 34 pos 58): `deltaX > 0` on the leaf box. -/
theorem dxp_6153 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨58, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨58, by decide⟩ i)
      (CT755Cell34.leafHi ⟨58, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨58, by decide⟩ i)
      (CT755Cell34.leafHi ⟨58, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6154 (main, cell 34 pos 59): `deltaX > 0` on the leaf box. -/
theorem dxp_6154 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨59, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨59, by decide⟩ i)
      (CT755Cell34.leafHi ⟨59, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨59, by decide⟩ i)
      (CT755Cell34.leafHi ⟨59, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6155 (main, cell 34 pos 60): `deltaX > 0` on the leaf box. -/
theorem dxp_6155 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨60, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨60, by decide⟩ i)
      (CT755Cell34.leafHi ⟨60, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨60, by decide⟩ i)
      (CT755Cell34.leafHi ⟨60, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6156 (main, cell 34 pos 61): `deltaX > 0` on the leaf box. -/
theorem dxp_6156 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨61, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨61, by decide⟩ i)
      (CT755Cell34.leafHi ⟨61, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨61, by decide⟩ i)
      (CT755Cell34.leafHi ⟨61, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6157 (main, cell 34 pos 62): `deltaX > 0` on the leaf box. -/
theorem dxp_6157 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨62, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨62, by decide⟩ i)
      (CT755Cell34.leafHi ⟨62, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨62, by decide⟩ i)
      (CT755Cell34.leafHi ⟨62, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6158 (main, cell 34 pos 63): `deltaX > 0` on the leaf box. -/
theorem dxp_6158 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨63, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨63, by decide⟩ i)
      (CT755Cell34.leafHi ⟨63, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨63, by decide⟩ i)
      (CT755Cell34.leafHi ⟨63, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6159 (main, cell 34 pos 64): `deltaX > 0` on the leaf box. -/
theorem dxp_6159 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨64, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨64, by decide⟩ i)
      (CT755Cell34.leafHi ⟨64, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨64, by decide⟩ i)
      (CT755Cell34.leafHi ⟨64, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6160 (main, cell 34 pos 65): `deltaX > 0` on the leaf box. -/
theorem dxp_6160 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨65, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨65, by decide⟩ i)
      (CT755Cell34.leafHi ⟨65, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨65, by decide⟩ i)
      (CT755Cell34.leafHi ⟨65, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6161 (main, cell 34 pos 66): `deltaX > 0` on the leaf box. -/
theorem dxp_6161 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨66, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨66, by decide⟩ i)
      (CT755Cell34.leafHi ⟨66, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨66, by decide⟩ i)
      (CT755Cell34.leafHi ⟨66, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6163 (main, cell 34 pos 68): `deltaX > 0` on the leaf box. -/
theorem dxp_6163 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨68, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨68, by decide⟩ i)
      (CT755Cell34.leafHi ⟨68, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨68, by decide⟩ i)
      (CT755Cell34.leafHi ⟨68, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6165 (main, cell 34 pos 70): `deltaX > 0` on the leaf box. -/
theorem dxp_6165 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨70, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨70, by decide⟩ i)
      (CT755Cell34.leafHi ⟨70, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨70, by decide⟩ i)
      (CT755Cell34.leafHi ⟨70, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6167 (main, cell 34 pos 72): `deltaX > 0` on the leaf box. -/
theorem dxp_6167 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨72, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨72, by decide⟩ i)
      (CT755Cell34.leafHi ⟨72, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨72, by decide⟩ i)
      (CT755Cell34.leafHi ⟨72, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6169 (main, cell 34 pos 74): `deltaX > 0` on the leaf box. -/
theorem dxp_6169 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨74, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨74, by decide⟩ i)
      (CT755Cell34.leafHi ⟨74, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨74, by decide⟩ i)
      (CT755Cell34.leafHi ⟨74, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6171 (main, cell 34 pos 76): `deltaX > 0` on the leaf box. -/
theorem dxp_6171 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨76, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨76, by decide⟩ i)
      (CT755Cell34.leafHi ⟨76, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨76, by decide⟩ i)
      (CT755Cell34.leafHi ⟨76, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6172 (main, cell 34 pos 77): `deltaX > 0` on the leaf box. -/
theorem dxp_6172 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨77, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨77, by decide⟩ i)
      (CT755Cell34.leafHi ⟨77, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨77, by decide⟩ i)
      (CT755Cell34.leafHi ⟨77, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6173 (main, cell 34 pos 78): `deltaX > 0` on the leaf box. -/
theorem dxp_6173 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨78, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨78, by decide⟩ i)
      (CT755Cell34.leafHi ⟨78, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨78, by decide⟩ i)
      (CT755Cell34.leafHi ⟨78, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6174 (main, cell 34 pos 79): `deltaX > 0` on the leaf box. -/
theorem dxp_6174 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨79, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨79, by decide⟩ i)
      (CT755Cell34.leafHi ⟨79, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨79, by decide⟩ i)
      (CT755Cell34.leafHi ⟨79, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6175 (main, cell 34 pos 80): `deltaX > 0` on the leaf box. -/
theorem dxp_6175 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨80, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨80, by decide⟩ i)
      (CT755Cell34.leafHi ⟨80, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨80, by decide⟩ i)
      (CT755Cell34.leafHi ⟨80, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6177 (main, cell 34 pos 82): `deltaX > 0` on the leaf box. -/
theorem dxp_6177 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨82, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨82, by decide⟩ i)
      (CT755Cell34.leafHi ⟨82, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨82, by decide⟩ i)
      (CT755Cell34.leafHi ⟨82, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6179 (main, cell 34 pos 84): `deltaX > 0` on the leaf box. -/
theorem dxp_6179 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨84, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨84, by decide⟩ i)
      (CT755Cell34.leafHi ⟨84, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨84, by decide⟩ i)
      (CT755Cell34.leafHi ⟨84, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6181 (main, cell 34 pos 86): `deltaX > 0` on the leaf box. -/
theorem dxp_6181 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨86, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨86, by decide⟩ i)
      (CT755Cell34.leafHi ⟨86, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨86, by decide⟩ i)
      (CT755Cell34.leafHi ⟨86, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6183 (main, cell 34 pos 88): `deltaX > 0` on the leaf box. -/
theorem dxp_6183 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨88, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨88, by decide⟩ i)
      (CT755Cell34.leafHi ⟨88, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨88, by decide⟩ i)
      (CT755Cell34.leafHi ⟨88, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6184 (main, cell 34 pos 89): `deltaX > 0` on the leaf box. -/
theorem dxp_6184 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨89, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨89, by decide⟩ i)
      (CT755Cell34.leafHi ⟨89, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨89, by decide⟩ i)
      (CT755Cell34.leafHi ⟨89, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6185 (main, cell 34 pos 90): `deltaX > 0` on the leaf box. -/
theorem dxp_6185 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨90, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨90, by decide⟩ i)
      (CT755Cell34.leafHi ⟨90, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨90, by decide⟩ i)
      (CT755Cell34.leafHi ⟨90, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6186 (main, cell 34 pos 91): `deltaX > 0` on the leaf box. -/
theorem dxp_6186 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨91, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨91, by decide⟩ i)
      (CT755Cell34.leafHi ⟨91, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨91, by decide⟩ i)
      (CT755Cell34.leafHi ⟨91, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6187 (main, cell 34 pos 92): `deltaX > 0` on the leaf box. -/
theorem dxp_6187 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨92, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨92, by decide⟩ i)
      (CT755Cell34.leafHi ⟨92, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨92, by decide⟩ i)
      (CT755Cell34.leafHi ⟨92, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6190 (main, cell 34 pos 95): `deltaX > 0` on the leaf box. -/
theorem dxp_6190 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨95, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨95, by decide⟩ i)
      (CT755Cell34.leafHi ⟨95, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨95, by decide⟩ i)
      (CT755Cell34.leafHi ⟨95, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6193 (main, cell 34 pos 98): `deltaX > 0` on the leaf box. -/
theorem dxp_6193 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨98, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨98, by decide⟩ i)
      (CT755Cell34.leafHi ⟨98, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨98, by decide⟩ i)
      (CT755Cell34.leafHi ⟨98, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6196 (main, cell 34 pos 101): `deltaX > 0` on the leaf box. -/
theorem dxp_6196 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨101, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨101, by decide⟩ i)
      (CT755Cell34.leafHi ⟨101, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨101, by decide⟩ i)
      (CT755Cell34.leafHi ⟨101, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6198 (main, cell 34 pos 103): `deltaX > 0` on the leaf box. -/
theorem dxp_6198 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨103, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨103, by decide⟩ i)
      (CT755Cell34.leafHi ⟨103, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨103, by decide⟩ i)
      (CT755Cell34.leafHi ⟨103, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6199 (main, cell 34 pos 104): `deltaX > 0` on the leaf box. -/
theorem dxp_6199 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨104, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨104, by decide⟩ i)
      (CT755Cell34.leafHi ⟨104, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨104, by decide⟩ i)
      (CT755Cell34.leafHi ⟨104, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6200 (main, cell 34 pos 105): `deltaX > 0` on the leaf box. -/
theorem dxp_6200 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨105, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨105, by decide⟩ i)
      (CT755Cell34.leafHi ⟨105, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨105, by decide⟩ i)
      (CT755Cell34.leafHi ⟨105, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6201 (main, cell 34 pos 106): `deltaX > 0` on the leaf box. -/
theorem dxp_6201 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨106, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨106, by decide⟩ i)
      (CT755Cell34.leafHi ⟨106, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨106, by decide⟩ i)
      (CT755Cell34.leafHi ⟨106, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6203 (main, cell 34 pos 108): `deltaX > 0` on the leaf box. -/
theorem dxp_6203 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨108, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨108, by decide⟩ i)
      (CT755Cell34.leafHi ⟨108, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨108, by decide⟩ i)
      (CT755Cell34.leafHi ⟨108, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6204 (main, cell 34 pos 109): `deltaX > 0` on the leaf box. -/
theorem dxp_6204 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨109, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨109, by decide⟩ i)
      (CT755Cell34.leafHi ⟨109, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨109, by decide⟩ i)
      (CT755Cell34.leafHi ⟨109, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6205 (main, cell 34 pos 110): `deltaX > 0` on the leaf box. -/
theorem dxp_6205 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨110, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨110, by decide⟩ i)
      (CT755Cell34.leafHi ⟨110, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨110, by decide⟩ i)
      (CT755Cell34.leafHi ⟨110, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6206 (main, cell 34 pos 111): `deltaX > 0` on the leaf box. -/
theorem dxp_6206 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨111, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨111, by decide⟩ i)
      (CT755Cell34.leafHi ⟨111, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨111, by decide⟩ i)
      (CT755Cell34.leafHi ⟨111, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6207 (main, cell 34 pos 112): `deltaX > 0` on the leaf box. -/
theorem dxp_6207 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨112, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨112, by decide⟩ i)
      (CT755Cell34.leafHi ⟨112, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨112, by decide⟩ i)
      (CT755Cell34.leafHi ⟨112, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6208 (main, cell 34 pos 113): `deltaX > 0` on the leaf box. -/
theorem dxp_6208 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨113, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨113, by decide⟩ i)
      (CT755Cell34.leafHi ⟨113, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨113, by decide⟩ i)
      (CT755Cell34.leafHi ⟨113, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6209 (main, cell 34 pos 114): `deltaX > 0` on the leaf box. -/
theorem dxp_6209 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨114, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨114, by decide⟩ i)
      (CT755Cell34.leafHi ⟨114, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨114, by decide⟩ i)
      (CT755Cell34.leafHi ⟨114, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6210 (main, cell 34 pos 115): `deltaX > 0` on the leaf box. -/
theorem dxp_6210 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨115, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨115, by decide⟩ i)
      (CT755Cell34.leafHi ⟨115, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨115, by decide⟩ i)
      (CT755Cell34.leafHi ⟨115, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6213 (main, cell 34 pos 118): `deltaX > 0` on the leaf box. -/
theorem dxp_6213 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨118, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨118, by decide⟩ i)
      (CT755Cell34.leafHi ⟨118, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨118, by decide⟩ i)
      (CT755Cell34.leafHi ⟨118, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6216 (main, cell 34 pos 121): `deltaX > 0` on the leaf box. -/
theorem dxp_6216 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨121, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨121, by decide⟩ i)
      (CT755Cell34.leafHi ⟨121, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨121, by decide⟩ i)
      (CT755Cell34.leafHi ⟨121, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6218 (main, cell 34 pos 123): `deltaX > 0` on the leaf box. -/
theorem dxp_6218 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨123, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨123, by decide⟩ i)
      (CT755Cell34.leafHi ⟨123, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨123, by decide⟩ i)
      (CT755Cell34.leafHi ⟨123, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6219 (main, cell 34 pos 124): `deltaX > 0` on the leaf box. -/
theorem dxp_6219 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨124, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨124, by decide⟩ i)
      (CT755Cell34.leafHi ⟨124, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨124, by decide⟩ i)
      (CT755Cell34.leafHi ⟨124, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6221 (main, cell 34 pos 126): `deltaX > 0` on the leaf box. -/
theorem dxp_6221 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨126, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨126, by decide⟩ i)
      (CT755Cell34.leafHi ⟨126, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨126, by decide⟩ i)
      (CT755Cell34.leafHi ⟨126, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6224 (main, cell 34 pos 129): `deltaX > 0` on the leaf box. -/
theorem dxp_6224 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨129, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨129, by decide⟩ i)
      (CT755Cell34.leafHi ⟨129, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨129, by decide⟩ i)
      (CT755Cell34.leafHi ⟨129, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6226 (main, cell 34 pos 131): `deltaX > 0` on the leaf box. -/
theorem dxp_6226 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨131, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨131, by decide⟩ i)
      (CT755Cell34.leafHi ⟨131, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨131, by decide⟩ i)
      (CT755Cell34.leafHi ⟨131, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6227 (main, cell 34 pos 132): `deltaX > 0` on the leaf box. -/
theorem dxp_6227 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨132, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨132, by decide⟩ i)
      (CT755Cell34.leafHi ⟨132, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨132, by decide⟩ i)
      (CT755Cell34.leafHi ⟨132, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6228 (main, cell 34 pos 133): `deltaX > 0` on the leaf box. -/
theorem dxp_6228 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨133, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨133, by decide⟩ i)
      (CT755Cell34.leafHi ⟨133, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨133, by decide⟩ i)
      (CT755Cell34.leafHi ⟨133, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6229 (main, cell 34 pos 134): `deltaX > 0` on the leaf box. -/
theorem dxp_6229 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨134, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨134, by decide⟩ i)
      (CT755Cell34.leafHi ⟨134, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨134, by decide⟩ i)
      (CT755Cell34.leafHi ⟨134, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6231 (main, cell 34 pos 136): `deltaX > 0` on the leaf box. -/
theorem dxp_6231 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨136, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨136, by decide⟩ i)
      (CT755Cell34.leafHi ⟨136, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨136, by decide⟩ i)
      (CT755Cell34.leafHi ⟨136, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6234 (main, cell 34 pos 139): `deltaX > 0` on the leaf box. -/
theorem dxp_6234 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨139, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨139, by decide⟩ i)
      (CT755Cell34.leafHi ⟨139, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨139, by decide⟩ i)
      (CT755Cell34.leafHi ⟨139, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6237 (main, cell 34 pos 142): `deltaX > 0` on the leaf box. -/
theorem dxp_6237 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨142, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨142, by decide⟩ i)
      (CT755Cell34.leafHi ⟨142, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨142, by decide⟩ i)
      (CT755Cell34.leafHi ⟨142, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6240 (main, cell 34 pos 145): `deltaX > 0` on the leaf box. -/
theorem dxp_6240 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨145, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨145, by decide⟩ i)
      (CT755Cell34.leafHi ⟨145, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨145, by decide⟩ i)
      (CT755Cell34.leafHi ⟨145, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6242 (main, cell 34 pos 147): `deltaX > 0` on the leaf box. -/
theorem dxp_6242 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨147, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨147, by decide⟩ i)
      (CT755Cell34.leafHi ⟨147, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨147, by decide⟩ i)
      (CT755Cell34.leafHi ⟨147, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6244 (main, cell 34 pos 149): `deltaX > 0` on the leaf box. -/
theorem dxp_6244 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨149, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨149, by decide⟩ i)
      (CT755Cell34.leafHi ⟨149, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨149, by decide⟩ i)
      (CT755Cell34.leafHi ⟨149, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6246 (main, cell 34 pos 151): `deltaX > 0` on the leaf box. -/
theorem dxp_6246 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨151, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨151, by decide⟩ i)
      (CT755Cell34.leafHi ⟨151, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨151, by decide⟩ i)
      (CT755Cell34.leafHi ⟨151, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6248 (main, cell 34 pos 153): `deltaX > 0` on the leaf box. -/
theorem dxp_6248 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨153, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨153, by decide⟩ i)
      (CT755Cell34.leafHi ⟨153, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨153, by decide⟩ i)
      (CT755Cell34.leafHi ⟨153, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6250 (main, cell 34 pos 155): `deltaX > 0` on the leaf box. -/
theorem dxp_6250 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨155, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨155, by decide⟩ i)
      (CT755Cell34.leafHi ⟨155, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨155, by decide⟩ i)
      (CT755Cell34.leafHi ⟨155, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6251 (main, cell 34 pos 156): `deltaX > 0` on the leaf box. -/
theorem dxp_6251 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨156, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨156, by decide⟩ i)
      (CT755Cell34.leafHi ⟨156, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨156, by decide⟩ i)
      (CT755Cell34.leafHi ⟨156, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6252 (main, cell 34 pos 157): `deltaX > 0` on the leaf box. -/
theorem dxp_6252 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨157, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨157, by decide⟩ i)
      (CT755Cell34.leafHi ⟨157, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨157, by decide⟩ i)
      (CT755Cell34.leafHi ⟨157, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6253 (main, cell 34 pos 158): `deltaX > 0` on the leaf box. -/
theorem dxp_6253 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨158, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨158, by decide⟩ i)
      (CT755Cell34.leafHi ⟨158, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨158, by decide⟩ i)
      (CT755Cell34.leafHi ⟨158, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6254 (main, cell 34 pos 159): `deltaX > 0` on the leaf box. -/
theorem dxp_6254 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨159, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨159, by decide⟩ i)
      (CT755Cell34.leafHi ⟨159, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨159, by decide⟩ i)
      (CT755Cell34.leafHi ⟨159, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6255 (main, cell 34 pos 160): `deltaX > 0` on the leaf box. -/
theorem dxp_6255 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨160, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨160, by decide⟩ i)
      (CT755Cell34.leafHi ⟨160, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨160, by decide⟩ i)
      (CT755Cell34.leafHi ⟨160, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6256 (main, cell 34 pos 161): `deltaX > 0` on the leaf box. -/
theorem dxp_6256 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨161, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨161, by decide⟩ i)
      (CT755Cell34.leafHi ⟨161, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨161, by decide⟩ i)
      (CT755Cell34.leafHi ⟨161, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6257 (main, cell 34 pos 162): `deltaX > 0` on the leaf box. -/
theorem dxp_6257 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨162, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨162, by decide⟩ i)
      (CT755Cell34.leafHi ⟨162, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨162, by decide⟩ i)
      (CT755Cell34.leafHi ⟨162, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6258 (main, cell 34 pos 163): `deltaX > 0` on the leaf box. -/
theorem dxp_6258 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨163, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨163, by decide⟩ i)
      (CT755Cell34.leafHi ⟨163, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨163, by decide⟩ i)
      (CT755Cell34.leafHi ⟨163, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6259 (main, cell 34 pos 164): `deltaX > 0` on the leaf box. -/
theorem dxp_6259 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨164, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨164, by decide⟩ i)
      (CT755Cell34.leafHi ⟨164, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨164, by decide⟩ i)
      (CT755Cell34.leafHi ⟨164, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6260 (main, cell 34 pos 165): `deltaX > 0` on the leaf box. -/
theorem dxp_6260 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨165, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨165, by decide⟩ i)
      (CT755Cell34.leafHi ⟨165, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨165, by decide⟩ i)
      (CT755Cell34.leafHi ⟨165, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6261 (main, cell 34 pos 166): `deltaX > 0` on the leaf box. -/
theorem dxp_6261 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨166, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨166, by decide⟩ i)
      (CT755Cell34.leafHi ⟨166, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨166, by decide⟩ i)
      (CT755Cell34.leafHi ⟨166, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6262 (main, cell 34 pos 167): `deltaX > 0` on the leaf box. -/
theorem dxp_6262 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨167, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨167, by decide⟩ i)
      (CT755Cell34.leafHi ⟨167, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨167, by decide⟩ i)
      (CT755Cell34.leafHi ⟨167, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6263 (main, cell 34 pos 168): `deltaX > 0` on the leaf box. -/
theorem dxp_6263 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨168, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨168, by decide⟩ i)
      (CT755Cell34.leafHi ⟨168, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨168, by decide⟩ i)
      (CT755Cell34.leafHi ⟨168, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6264 (main, cell 34 pos 169): `deltaX > 0` on the leaf box. -/
theorem dxp_6264 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨169, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨169, by decide⟩ i)
      (CT755Cell34.leafHi ⟨169, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨169, by decide⟩ i)
      (CT755Cell34.leafHi ⟨169, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6266 (main, cell 34 pos 171): `deltaX > 0` on the leaf box. -/
theorem dxp_6266 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨171, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨171, by decide⟩ i)
      (CT755Cell34.leafHi ⟨171, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨171, by decide⟩ i)
      (CT755Cell34.leafHi ⟨171, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6269 (main, cell 34 pos 174): `deltaX > 0` on the leaf box. -/
theorem dxp_6269 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨174, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨174, by decide⟩ i)
      (CT755Cell34.leafHi ⟨174, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨174, by decide⟩ i)
      (CT755Cell34.leafHi ⟨174, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6271 (main, cell 34 pos 176): `deltaX > 0` on the leaf box. -/
theorem dxp_6271 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨176, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨176, by decide⟩ i)
      (CT755Cell34.leafHi ⟨176, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨176, by decide⟩ i)
      (CT755Cell34.leafHi ⟨176, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6274 (main, cell 34 pos 179): `deltaX > 0` on the leaf box. -/
theorem dxp_6274 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨179, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨179, by decide⟩ i)
      (CT755Cell34.leafHi ⟨179, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨179, by decide⟩ i)
      (CT755Cell34.leafHi ⟨179, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6276 (main, cell 34 pos 181): `deltaX > 0` on the leaf box. -/
theorem dxp_6276 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨181, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨181, by decide⟩ i)
      (CT755Cell34.leafHi ⟨181, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨181, by decide⟩ i)
      (CT755Cell34.leafHi ⟨181, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6277 (main, cell 34 pos 182): `deltaX > 0` on the leaf box. -/
theorem dxp_6277 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨182, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨182, by decide⟩ i)
      (CT755Cell34.leafHi ⟨182, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨182, by decide⟩ i)
      (CT755Cell34.leafHi ⟨182, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6278 (main, cell 34 pos 183): `deltaX > 0` on the leaf box. -/
theorem dxp_6278 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨183, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨183, by decide⟩ i)
      (CT755Cell34.leafHi ⟨183, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨183, by decide⟩ i)
      (CT755Cell34.leafHi ⟨183, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6279 (main, cell 34 pos 184): `deltaX > 0` on the leaf box. -/
theorem dxp_6279 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨184, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨184, by decide⟩ i)
      (CT755Cell34.leafHi ⟨184, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨184, by decide⟩ i)
      (CT755Cell34.leafHi ⟨184, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6281 (main, cell 34 pos 186): `deltaX > 0` on the leaf box. -/
theorem dxp_6281 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨186, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨186, by decide⟩ i)
      (CT755Cell34.leafHi ⟨186, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨186, by decide⟩ i)
      (CT755Cell34.leafHi ⟨186, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6283 (main, cell 34 pos 188): `deltaX > 0` on the leaf box. -/
theorem dxp_6283 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨188, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨188, by decide⟩ i)
      (CT755Cell34.leafHi ⟨188, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨188, by decide⟩ i)
      (CT755Cell34.leafHi ⟨188, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6285 (main, cell 34 pos 190): `deltaX > 0` on the leaf box. -/
theorem dxp_6285 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨190, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨190, by decide⟩ i)
      (CT755Cell34.leafHi ⟨190, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨190, by decide⟩ i)
      (CT755Cell34.leafHi ⟨190, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6288 (main, cell 34 pos 193): `deltaX > 0` on the leaf box. -/
theorem dxp_6288 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨193, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨193, by decide⟩ i)
      (CT755Cell34.leafHi ⟨193, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨193, by decide⟩ i)
      (CT755Cell34.leafHi ⟨193, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6290 (main, cell 34 pos 195): `deltaX > 0` on the leaf box. -/
theorem dxp_6290 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨195, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨195, by decide⟩ i)
      (CT755Cell34.leafHi ⟨195, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨195, by decide⟩ i)
      (CT755Cell34.leafHi ⟨195, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6291 (main, cell 34 pos 196): `deltaX > 0` on the leaf box. -/
theorem dxp_6291 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨196, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨196, by decide⟩ i)
      (CT755Cell34.leafHi ⟨196, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨196, by decide⟩ i)
      (CT755Cell34.leafHi ⟨196, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6292 (main, cell 34 pos 197): `deltaX > 0` on the leaf box. -/
theorem dxp_6292 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨197, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨197, by decide⟩ i)
      (CT755Cell34.leafHi ⟨197, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨197, by decide⟩ i)
      (CT755Cell34.leafHi ⟨197, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6293 (main, cell 34 pos 198): `deltaX > 0` on the leaf box. -/
theorem dxp_6293 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨198, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨198, by decide⟩ i)
      (CT755Cell34.leafHi ⟨198, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨198, by decide⟩ i)
      (CT755Cell34.leafHi ⟨198, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6294 (main, cell 34 pos 199): `deltaX > 0` on the leaf box. -/
theorem dxp_6294 (x : Fin 6 → ℝ)
    (hx : (CT755Cell34.leafB ⟨199, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell34.leafLo ⟨199, by decide⟩ i)
      (CT755Cell34.leafHi ⟨199, by decide⟩ i))
    (fun i => halfQ (CT755Cell34.leafLo ⟨199, by decide⟩ i)
      (CT755Cell34.leafHi ⟨199, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- The cell leaves as one dispatch. -/
theorem all_leaves (j : Fin 200) : ∀ x : Fin 6 → ℝ,
    (CT755Cell34.leafB j).mem x → SB755.P x := by
  intro x hx
  fin_cases j
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨0, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨0, by decide⟩ i)
        (hx i).1)
      (dxp_6095 x hx)
      (P2LmainB125.L6095.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨1, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨1, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L6096.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨2, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨2, by decide⟩ i)
        (hx i).1)
      (dxp_6097 x hx)
      (P2LmainB125.L6097.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨3, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨3, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L6098.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨4, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨4, by decide⟩ i)
        (hx i).1)
      (dxp_6099 x hx)
      (P2LmainB125.L6099.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨5, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨5, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L6100.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨6, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨6, by decide⟩ i)
        (hx i).1)
      (dxp_6101 x hx)
      (P2LmainB125.L6101.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨7, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨7, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L6102.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨8, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨8, by decide⟩ i)
        (hx i).1)
      (dxp_6103 x hx)
      (P2LmainB125.L6103.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨9, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨9, by decide⟩ i)
        (hx i).1)
      (dxp_6104 x hx)
      (P2LmainB125.L6104.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨10, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨10, by decide⟩ i)
        (hx i).1)
      (dxp_6105 x hx)
      (P2LmainB125.L6105.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨11, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨11, by decide⟩ i)
        (hx i).1)
      (dxp_6106 x hx)
      (P2LmainB125.L6106.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨12, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨12, by decide⟩ i)
        (hx i).1)
      (dxp_6107 x hx)
      (P2LmainB125.L6107.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨13, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨13, by decide⟩ i)
        (hx i).1)
      (dxp_6108 x hx)
      (P2LmainB126.L6108.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨14, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨14, by decide⟩ i)
        (hx i).1)
      (dxp_6109 x hx)
      (P2LmainB126.L6109.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨15, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨15, by decide⟩ i)
        (hx i).1)
      (dxp_6110 x hx)
      (P2LmainB126.L6110.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨16, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨16, by decide⟩ i)
        (hx i).1)
      (dxp_6111 x hx)
      (P2LmainB126.L6111.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨17, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨17, by decide⟩ i)
        (hx i).1)
      (dxp_6112 x hx)
      (P2LmainB126.L6112.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨18, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨18, by decide⟩ i)
        (hx i).1)
      (dxp_6113 x hx)
      (P2LmainB126.L6113.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨19, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨19, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L6114.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L6115.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨21, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨21, by decide⟩ i)
        (hx i).1)
      (dxp_6116 x hx)
      (P2LmainB126.L6116.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L6117.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L6118.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨24, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨24, by decide⟩ i)
        (hx i).1)
      (dxp_6119 x hx)
      (P2LmainB126.L6119.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L6120.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨26, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨26, by decide⟩ i)
        (hx i).1)
      (dxp_6121 x hx)
      (P2LmainB126.L6121.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨27, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨27, by decide⟩ i)
        (hx i).1)
      (dxp_6122 x hx)
      (P2LmainB126.L6122.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L6123.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨29, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨29, by decide⟩ i)
        (hx i).1)
      (dxp_6124 x hx)
      (P2LmainB126.L6124.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L6125.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨31, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨31, by decide⟩ i)
        (hx i).1)
      (dxp_6126 x hx)
      (P2LmainB126.L6126.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L6127.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨33, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨33, by decide⟩ i)
        (hx i).1)
      (dxp_6128 x hx)
      (P2LmainB126.L6128.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨34, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨34, by decide⟩ i)
        (hx i).1)
      (dxp_6129 x hx)
      (P2LmainB126.L6129.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨35, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨35, by decide⟩ i)
        (hx i).1)
      (dxp_6130 x hx)
      (P2LmainB126.L6130.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨36, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨36, by decide⟩ i)
        (hx i).1)
      (dxp_6131 x hx)
      (P2LmainB126.L6131.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨37, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨37, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L6132.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨38, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨38, by decide⟩ i)
        (hx i).1)
      (dxp_6133 x hx)
      (P2LmainB126.L6133.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨39, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨39, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L6134.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨40, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨40, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L6135.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨41, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨41, by decide⟩ i)
        (hx i).1)
      (dxp_6136 x hx)
      (P2LmainB126.L6136.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨42, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨42, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L6137.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨43, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨43, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L6138.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨44, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨44, by decide⟩ i)
        (hx i).1)
      (dxp_6139 x hx)
      (P2LmainB126.L6139.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨45, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨45, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L6140.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨46, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨46, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L6141.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨47, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨47, by decide⟩ i)
        (hx i).1)
      (dxp_6142 x hx)
      (P2LmainB126.L6142.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨48, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨48, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L6143.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨49, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨49, by decide⟩ i)
        (hx i).1)
      (dxp_6144 x hx)
      (P2LmainB126.L6144.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨50, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨50, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L6145.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨51, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨51, by decide⟩ i)
        (hx i).1)
      (dxp_6146 x hx)
      (P2LmainB126.L6146.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨52, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨52, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L6147.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨53, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨53, by decide⟩ i)
        (hx i).1)
      (dxp_6148 x hx)
      (P2LmainB126.L6148.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨54, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨54, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L6149.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨55, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨55, by decide⟩ i)
        (hx i).1)
      (dxp_6150 x hx)
      (P2LmainB126.L6150.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨56, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨56, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L6151.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨57, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨57, by decide⟩ i)
        (hx i).1)
      (dxp_6152 x hx)
      (P2LmainB126.L6152.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨58, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨58, by decide⟩ i)
        (hx i).1)
      (dxp_6153 x hx)
      (P2LmainB127.L6153.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨59, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨59, by decide⟩ i)
        (hx i).1)
      (dxp_6154 x hx)
      (P2LmainB127.L6154.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨60, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨60, by decide⟩ i)
        (hx i).1)
      (dxp_6155 x hx)
      (P2LmainB127.L6155.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨61, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨61, by decide⟩ i)
        (hx i).1)
      (dxp_6156 x hx)
      (P2LmainB127.L6156.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨62, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨62, by decide⟩ i)
        (hx i).1)
      (dxp_6157 x hx)
      (P2LmainB127.L6157.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨63, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨63, by decide⟩ i)
        (hx i).1)
      (dxp_6158 x hx)
      (P2LmainB127.L6158.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨64, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨64, by decide⟩ i)
        (hx i).1)
      (dxp_6159 x hx)
      (P2LmainB127.L6159.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨65, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨65, by decide⟩ i)
        (hx i).1)
      (dxp_6160 x hx)
      (P2LmainB127.L6160.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨66, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨66, by decide⟩ i)
        (hx i).1)
      (dxp_6161 x hx)
      (P2LmainB127.L6161.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨67, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨67, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L6162.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨68, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨68, by decide⟩ i)
        (hx i).1)
      (dxp_6163 x hx)
      (P2LmainB127.L6163.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨69, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨69, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L6164.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨70, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨70, by decide⟩ i)
        (hx i).1)
      (dxp_6165 x hx)
      (P2LmainB127.L6165.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨71, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨71, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L6166.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨72, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨72, by decide⟩ i)
        (hx i).1)
      (dxp_6167 x hx)
      (P2LmainB127.L6167.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨73, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨73, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L6168.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨74, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨74, by decide⟩ i)
        (hx i).1)
      (dxp_6169 x hx)
      (P2LmainB127.L6169.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨75, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨75, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L6170.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨76, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨76, by decide⟩ i)
        (hx i).1)
      (dxp_6171 x hx)
      (P2LmainB127.L6171.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨77, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨77, by decide⟩ i)
        (hx i).1)
      (dxp_6172 x hx)
      (P2LmainB127.L6172.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨78, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨78, by decide⟩ i)
        (hx i).1)
      (dxp_6173 x hx)
      (P2LmainB127.L6173.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨79, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨79, by decide⟩ i)
        (hx i).1)
      (dxp_6174 x hx)
      (P2LmainB127.L6174.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨80, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨80, by decide⟩ i)
        (hx i).1)
      (dxp_6175 x hx)
      (P2LmainB127.L6175.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨81, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨81, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L6176.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨82, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨82, by decide⟩ i)
        (hx i).1)
      (dxp_6177 x hx)
      (P2LmainB127.L6177.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨83, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨83, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L6178.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨84, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨84, by decide⟩ i)
        (hx i).1)
      (dxp_6179 x hx)
      (P2LmainB127.L6179.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨85, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨85, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L6180.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨86, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨86, by decide⟩ i)
        (hx i).1)
      (dxp_6181 x hx)
      (P2LmainB127.L6181.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨87, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨87, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L6182.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨88, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨88, by decide⟩ i)
        (hx i).1)
      (dxp_6183 x hx)
      (P2LmainB127.L6183.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨89, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨89, by decide⟩ i)
        (hx i).1)
      (dxp_6184 x hx)
      (P2LmainB127.L6184.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨90, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨90, by decide⟩ i)
        (hx i).1)
      (dxp_6185 x hx)
      (P2LmainB127.L6185.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨91, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨91, by decide⟩ i)
        (hx i).1)
      (dxp_6186 x hx)
      (P2LmainB127.L6186.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨92, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨92, by decide⟩ i)
        (hx i).1)
      (dxp_6187 x hx)
      (P2LmainB128.L6187.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨93, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨93, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L6188.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨94, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨94, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L6189.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨95, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨95, by decide⟩ i)
        (hx i).1)
      (dxp_6190 x hx)
      (P2LmainB128.L6190.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨96, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨96, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L6191.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨97, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨97, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L6192.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨98, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨98, by decide⟩ i)
        (hx i).1)
      (dxp_6193 x hx)
      (P2LmainB128.L6193.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨99, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨99, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L6194.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨100, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨100, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L6195.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨101, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨101, by decide⟩ i)
        (hx i).1)
      (dxp_6196 x hx)
      (P2LmainB128.L6196.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨102, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨102, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L6197.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨103, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨103, by decide⟩ i)
        (hx i).1)
      (dxp_6198 x hx)
      (P2LmainB128.L6198.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨104, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨104, by decide⟩ i)
        (hx i).1)
      (dxp_6199 x hx)
      (P2LmainB128.L6199.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨105, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨105, by decide⟩ i)
        (hx i).1)
      (dxp_6200 x hx)
      (P2LmainB128.L6200.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨106, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨106, by decide⟩ i)
        (hx i).1)
      (dxp_6201 x hx)
      (P2LmainB128.L6201.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨107, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨107, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L6202.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨108, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨108, by decide⟩ i)
        (hx i).1)
      (dxp_6203 x hx)
      (P2LmainB128.L6203.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨109, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨109, by decide⟩ i)
        (hx i).1)
      (dxp_6204 x hx)
      (P2LmainB128.L6204.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨110, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨110, by decide⟩ i)
        (hx i).1)
      (dxp_6205 x hx)
      (P2LmainB128.L6205.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨111, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨111, by decide⟩ i)
        (hx i).1)
      (dxp_6206 x hx)
      (P2LmainB128.L6206.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨112, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨112, by decide⟩ i)
        (hx i).1)
      (dxp_6207 x hx)
      (P2LmainB128.L6207.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨113, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨113, by decide⟩ i)
        (hx i).1)
      (dxp_6208 x hx)
      (P2LmainB128.L6208.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨114, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨114, by decide⟩ i)
        (hx i).1)
      (dxp_6209 x hx)
      (P2LmainB128.L6209.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨115, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨115, by decide⟩ i)
        (hx i).1)
      (dxp_6210 x hx)
      (P2LmainB128.L6210.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨116, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨116, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L6211.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L6212.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨118, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨118, by decide⟩ i)
        (hx i).1)
      (dxp_6213 x hx)
      (P2LmainB128.L6213.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L6214.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L6215.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨121, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨121, by decide⟩ i)
        (hx i).1)
      (dxp_6216 x hx)
      (P2LmainB128.L6216.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L6217.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨123, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨123, by decide⟩ i)
        (hx i).1)
      (dxp_6218 x hx)
      (P2LmainB128.L6218.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨124, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨124, by decide⟩ i)
        (hx i).1)
      (dxp_6219 x hx)
      (P2LmainB128.L6219.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L6220.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨126, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨126, by decide⟩ i)
        (hx i).1)
      (dxp_6221 x hx)
      (P2LmainB128.L6221.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L6222.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L6223.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨129, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨129, by decide⟩ i)
        (hx i).1)
      (dxp_6224 x hx)
      (P2LmainB128.L6224.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L6225.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨131, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨131, by decide⟩ i)
        (hx i).1)
      (dxp_6226 x hx)
      (P2LmainB128.L6226.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨132, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨132, by decide⟩ i)
        (hx i).1)
      (dxp_6227 x hx)
      (P2LmainB128.L6227.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨133, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨133, by decide⟩ i)
        (hx i).1)
      (dxp_6228 x hx)
      (P2LmainB128.L6228.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨134, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨134, by decide⟩ i)
        (hx i).1)
      (dxp_6229 x hx)
      (P2LmainB129.L6229.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨135, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨135, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L6230.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨136, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨136, by decide⟩ i)
        (hx i).1)
      (dxp_6231 x hx)
      (P2LmainB129.L6231.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨137, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨137, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L6232.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨138, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨138, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L6233.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨139, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨139, by decide⟩ i)
        (hx i).1)
      (dxp_6234 x hx)
      (P2LmainB129.L6234.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨140, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨140, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L6235.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨141, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨141, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L6236.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨142, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨142, by decide⟩ i)
        (hx i).1)
      (dxp_6237 x hx)
      (P2LmainB129.L6237.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨143, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨143, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L6238.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨144, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨144, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L6239.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨145, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨145, by decide⟩ i)
        (hx i).1)
      (dxp_6240 x hx)
      (P2LmainB129.L6240.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨146, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨146, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L6241.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨147, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨147, by decide⟩ i)
        (hx i).1)
      (dxp_6242 x hx)
      (P2LmainB129.L6242.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨148, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨148, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L6243.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨149, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨149, by decide⟩ i)
        (hx i).1)
      (dxp_6244 x hx)
      (P2LmainB129.L6244.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨150, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨150, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L6245.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨151, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨151, by decide⟩ i)
        (hx i).1)
      (dxp_6246 x hx)
      (P2LmainB129.L6246.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨152, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨152, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L6247.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨153, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨153, by decide⟩ i)
        (hx i).1)
      (dxp_6248 x hx)
      (P2LmainB129.L6248.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨154, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨154, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L6249.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨155, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨155, by decide⟩ i)
        (hx i).1)
      (dxp_6250 x hx)
      (P2LmainB129.L6250.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨156, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨156, by decide⟩ i)
        (hx i).1)
      (dxp_6251 x hx)
      (P2LmainB129.L6251.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨157, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨157, by decide⟩ i)
        (hx i).1)
      (dxp_6252 x hx)
      (P2LmainB129.L6252.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨158, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨158, by decide⟩ i)
        (hx i).1)
      (dxp_6253 x hx)
      (P2LmainB129.L6253.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨159, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨159, by decide⟩ i)
        (hx i).1)
      (dxp_6254 x hx)
      (P2LmainB129.L6254.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨160, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨160, by decide⟩ i)
        (hx i).1)
      (dxp_6255 x hx)
      (P2LmainB129.L6255.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨161, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨161, by decide⟩ i)
        (hx i).1)
      (dxp_6256 x hx)
      (P2LmainB129.L6256.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨162, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨162, by decide⟩ i)
        (hx i).1)
      (dxp_6257 x hx)
      (P2LmainB129.L6257.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨163, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨163, by decide⟩ i)
        (hx i).1)
      (dxp_6258 x hx)
      (P2LmainB129.L6258.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨164, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨164, by decide⟩ i)
        (hx i).1)
      (dxp_6259 x hx)
      (P2LmainB129.L6259.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨165, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨165, by decide⟩ i)
        (hx i).1)
      (dxp_6260 x hx)
      (P2LmainB129.L6260.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨166, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨166, by decide⟩ i)
        (hx i).1)
      (dxp_6261 x hx)
      (P2LmainB129.L6261.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨167, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨167, by decide⟩ i)
        (hx i).1)
      (dxp_6262 x hx)
      (P2LmainB129.L6262.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨168, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨168, by decide⟩ i)
        (hx i).1)
      (dxp_6263 x hx)
      (P2LmainB129.L6263.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨169, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨169, by decide⟩ i)
        (hx i).1)
      (dxp_6264 x hx)
      (P2LmainB129.L6264.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨170, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨170, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L6265.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨171, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨171, by decide⟩ i)
        (hx i).1)
      (dxp_6266 x hx)
      (P2LmainB129.L6266.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨172, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨172, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L6267.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨173, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨173, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L6268.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨174, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨174, by decide⟩ i)
        (hx i).1)
      (dxp_6269 x hx)
      (P2LmainB130.L6269.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨175, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨175, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L6270.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨176, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨176, by decide⟩ i)
        (hx i).1)
      (dxp_6271 x hx)
      (P2LmainB130.L6271.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨177, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨177, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L6272.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨178, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨178, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L6273.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨179, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨179, by decide⟩ i)
        (hx i).1)
      (dxp_6274 x hx)
      (P2LmainB130.L6274.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨180, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨180, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L6275.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨181, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨181, by decide⟩ i)
        (hx i).1)
      (dxp_6276 x hx)
      (P2LmainB130.L6276.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨182, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨182, by decide⟩ i)
        (hx i).1)
      (dxp_6277 x hx)
      (P2LmainB130.L6277.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨183, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨183, by decide⟩ i)
        (hx i).1)
      (dxp_6278 x hx)
      (P2LmainB130.L6278.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨184, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨184, by decide⟩ i)
        (hx i).1)
      (dxp_6279 x hx)
      (P2LmainB130.L6279.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨185, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨185, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L6280.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨186, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨186, by decide⟩ i)
        (hx i).1)
      (dxp_6281 x hx)
      (P2LmainB130.L6281.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨187, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨187, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L6282.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨188, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨188, by decide⟩ i)
        (hx i).1)
      (dxp_6283 x hx)
      (P2LmainB130.L6283.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨189, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨189, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L6284.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨190, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨190, by decide⟩ i)
        (hx i).1)
      (dxp_6285 x hx)
      (P2LmainB130.L6285.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨191, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨191, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L6286.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨192, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨192, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L6287.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨193, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨193, by decide⟩ i)
        (hx i).1)
      (dxp_6288 x hx)
      (P2LmainB130.L6288.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨194, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨194, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L6289.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨195, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨195, by decide⟩ i)
        (hx i).1)
      (dxp_6290 x hx)
      (P2LmainB130.L6290.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨196, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨196, by decide⟩ i)
        (hx i).1)
      (dxp_6291 x hx)
      (P2LmainB130.L6291.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨197, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨197, by decide⟩ i)
        (hx i).1)
      (dxp_6292 x hx)
      (P2LmainB130.L6292.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨198, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨198, by decide⟩ i)
        (hx i).1)
      (dxp_6293 x hx)
      (P2LmainB130.L6293.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell34.leafLo ⟨199, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨199, by decide⟩ i)
        (hx i).1)
      (dxp_6294 x hx)
      (P2LmainB130.L6294.target_pos x hx)

/-- **Cell cover**: the whole cell box satisfies the cover predicate. -/
theorem cell_cover (x : Fin 6 → ℝ) (hx : (SB755.cellBox 34).mem x) :
    SB755.P x :=
  CT755Cell34.coverTree_covers (fun j => all_leaves j) x hx

end

#print axioms cell_cover

end RT755Cell34
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
