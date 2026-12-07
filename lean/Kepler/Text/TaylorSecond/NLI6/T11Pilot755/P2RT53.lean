/-
P2RT53 — lane `t11-222-land-w1` (2026-12-06).

Cell 53: 46 leaves (main:36, s56:10).
Per-leaf disjunct dispatch + the cell cover through `CT755Cell53.coverTree`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.DeltaXTaylor
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Disj
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB191
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB192
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Ls56B5

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot755
namespace RT755Cell53

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero toQ_lt toQ_dZero)

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section

/-- Every cell leaf box has a strictly positive lower corner. -/
theorem leafLo_pos (j : Fin 46) (i : Fin 6) :
    (0 : ℚ) < ((CT755Cell53.leafLo j i).toQ) := by
  have h : (dZero.lt (CT755Cell53.leafLo j i)) = true := by
    revert j i
    decide +kernel
  have h2 := (toQ_lt dZero (CT755Cell53.leafLo j i)).mp h
  rwa [toQ_dZero] at h2

/-- Leaf 8396 (main, cell 53 pos 0): `deltaX > 0` on the leaf box. -/
theorem dxp_8396 (x : Fin 6 → ℝ)
    (hx : (CT755Cell53.leafB ⟨0, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell53.leafLo ⟨0, by decide⟩ i)
      (CT755Cell53.leafHi ⟨0, by decide⟩ i))
    (fun i => halfQ (CT755Cell53.leafLo ⟨0, by decide⟩ i)
      (CT755Cell53.leafHi ⟨0, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8397 (main, cell 53 pos 1): `deltaX > 0` on the leaf box. -/
theorem dxp_8397 (x : Fin 6 → ℝ)
    (hx : (CT755Cell53.leafB ⟨1, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell53.leafLo ⟨1, by decide⟩ i)
      (CT755Cell53.leafHi ⟨1, by decide⟩ i))
    (fun i => halfQ (CT755Cell53.leafLo ⟨1, by decide⟩ i)
      (CT755Cell53.leafHi ⟨1, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8398 (main, cell 53 pos 2): `deltaX > 0` on the leaf box. -/
theorem dxp_8398 (x : Fin 6 → ℝ)
    (hx : (CT755Cell53.leafB ⟨2, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell53.leafLo ⟨2, by decide⟩ i)
      (CT755Cell53.leafHi ⟨2, by decide⟩ i))
    (fun i => halfQ (CT755Cell53.leafLo ⟨2, by decide⟩ i)
      (CT755Cell53.leafHi ⟨2, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8399 (main, cell 53 pos 3): `deltaX > 0` on the leaf box. -/
theorem dxp_8399 (x : Fin 6 → ℝ)
    (hx : (CT755Cell53.leafB ⟨3, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell53.leafLo ⟨3, by decide⟩ i)
      (CT755Cell53.leafHi ⟨3, by decide⟩ i))
    (fun i => halfQ (CT755Cell53.leafLo ⟨3, by decide⟩ i)
      (CT755Cell53.leafHi ⟨3, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8400 (main, cell 53 pos 4): `deltaX > 0` on the leaf box. -/
theorem dxp_8400 (x : Fin 6 → ℝ)
    (hx : (CT755Cell53.leafB ⟨4, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell53.leafLo ⟨4, by decide⟩ i)
      (CT755Cell53.leafHi ⟨4, by decide⟩ i))
    (fun i => halfQ (CT755Cell53.leafLo ⟨4, by decide⟩ i)
      (CT755Cell53.leafHi ⟨4, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8401 (main, cell 53 pos 5): `deltaX > 0` on the leaf box. -/
theorem dxp_8401 (x : Fin 6 → ℝ)
    (hx : (CT755Cell53.leafB ⟨5, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell53.leafLo ⟨5, by decide⟩ i)
      (CT755Cell53.leafHi ⟨5, by decide⟩ i))
    (fun i => halfQ (CT755Cell53.leafLo ⟨5, by decide⟩ i)
      (CT755Cell53.leafHi ⟨5, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8402 (main, cell 53 pos 6): `deltaX > 0` on the leaf box. -/
theorem dxp_8402 (x : Fin 6 → ℝ)
    (hx : (CT755Cell53.leafB ⟨6, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell53.leafLo ⟨6, by decide⟩ i)
      (CT755Cell53.leafHi ⟨6, by decide⟩ i))
    (fun i => halfQ (CT755Cell53.leafLo ⟨6, by decide⟩ i)
      (CT755Cell53.leafHi ⟨6, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8403 (main, cell 53 pos 7): `deltaX > 0` on the leaf box. -/
theorem dxp_8403 (x : Fin 6 → ℝ)
    (hx : (CT755Cell53.leafB ⟨7, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell53.leafLo ⟨7, by decide⟩ i)
      (CT755Cell53.leafHi ⟨7, by decide⟩ i))
    (fun i => halfQ (CT755Cell53.leafLo ⟨7, by decide⟩ i)
      (CT755Cell53.leafHi ⟨7, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8404 (main, cell 53 pos 8): `deltaX > 0` on the leaf box. -/
theorem dxp_8404 (x : Fin 6 → ℝ)
    (hx : (CT755Cell53.leafB ⟨8, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell53.leafLo ⟨8, by decide⟩ i)
      (CT755Cell53.leafHi ⟨8, by decide⟩ i))
    (fun i => halfQ (CT755Cell53.leafLo ⟨8, by decide⟩ i)
      (CT755Cell53.leafHi ⟨8, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8405 (main, cell 53 pos 9): `deltaX > 0` on the leaf box. -/
theorem dxp_8405 (x : Fin 6 → ℝ)
    (hx : (CT755Cell53.leafB ⟨9, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell53.leafLo ⟨9, by decide⟩ i)
      (CT755Cell53.leafHi ⟨9, by decide⟩ i))
    (fun i => halfQ (CT755Cell53.leafLo ⟨9, by decide⟩ i)
      (CT755Cell53.leafHi ⟨9, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8406 (main, cell 53 pos 10): `deltaX > 0` on the leaf box. -/
theorem dxp_8406 (x : Fin 6 → ℝ)
    (hx : (CT755Cell53.leafB ⟨10, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell53.leafLo ⟨10, by decide⟩ i)
      (CT755Cell53.leafHi ⟨10, by decide⟩ i))
    (fun i => halfQ (CT755Cell53.leafLo ⟨10, by decide⟩ i)
      (CT755Cell53.leafHi ⟨10, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8407 (main, cell 53 pos 11): `deltaX > 0` on the leaf box. -/
theorem dxp_8407 (x : Fin 6 → ℝ)
    (hx : (CT755Cell53.leafB ⟨11, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell53.leafLo ⟨11, by decide⟩ i)
      (CT755Cell53.leafHi ⟨11, by decide⟩ i))
    (fun i => halfQ (CT755Cell53.leafLo ⟨11, by decide⟩ i)
      (CT755Cell53.leafHi ⟨11, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8408 (main, cell 53 pos 12): `deltaX > 0` on the leaf box. -/
theorem dxp_8408 (x : Fin 6 → ℝ)
    (hx : (CT755Cell53.leafB ⟨12, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell53.leafLo ⟨12, by decide⟩ i)
      (CT755Cell53.leafHi ⟨12, by decide⟩ i))
    (fun i => halfQ (CT755Cell53.leafLo ⟨12, by decide⟩ i)
      (CT755Cell53.leafHi ⟨12, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8409 (main, cell 53 pos 13): `deltaX > 0` on the leaf box. -/
theorem dxp_8409 (x : Fin 6 → ℝ)
    (hx : (CT755Cell53.leafB ⟨13, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell53.leafLo ⟨13, by decide⟩ i)
      (CT755Cell53.leafHi ⟨13, by decide⟩ i))
    (fun i => halfQ (CT755Cell53.leafLo ⟨13, by decide⟩ i)
      (CT755Cell53.leafHi ⟨13, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8410 (main, cell 53 pos 14): `deltaX > 0` on the leaf box. -/
theorem dxp_8410 (x : Fin 6 → ℝ)
    (hx : (CT755Cell53.leafB ⟨14, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell53.leafLo ⟨14, by decide⟩ i)
      (CT755Cell53.leafHi ⟨14, by decide⟩ i))
    (fun i => halfQ (CT755Cell53.leafLo ⟨14, by decide⟩ i)
      (CT755Cell53.leafHi ⟨14, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8411 (main, cell 53 pos 15): `deltaX > 0` on the leaf box. -/
theorem dxp_8411 (x : Fin 6 → ℝ)
    (hx : (CT755Cell53.leafB ⟨15, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell53.leafLo ⟨15, by decide⟩ i)
      (CT755Cell53.leafHi ⟨15, by decide⟩ i))
    (fun i => halfQ (CT755Cell53.leafLo ⟨15, by decide⟩ i)
      (CT755Cell53.leafHi ⟨15, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8412 (main, cell 53 pos 16): `deltaX > 0` on the leaf box. -/
theorem dxp_8412 (x : Fin 6 → ℝ)
    (hx : (CT755Cell53.leafB ⟨16, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell53.leafLo ⟨16, by decide⟩ i)
      (CT755Cell53.leafHi ⟨16, by decide⟩ i))
    (fun i => halfQ (CT755Cell53.leafLo ⟨16, by decide⟩ i)
      (CT755Cell53.leafHi ⟨16, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8413 (main, cell 53 pos 17): `deltaX > 0` on the leaf box. -/
theorem dxp_8413 (x : Fin 6 → ℝ)
    (hx : (CT755Cell53.leafB ⟨17, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell53.leafLo ⟨17, by decide⟩ i)
      (CT755Cell53.leafHi ⟨17, by decide⟩ i))
    (fun i => halfQ (CT755Cell53.leafLo ⟨17, by decide⟩ i)
      (CT755Cell53.leafHi ⟨17, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8414 (main, cell 53 pos 18): `deltaX > 0` on the leaf box. -/
theorem dxp_8414 (x : Fin 6 → ℝ)
    (hx : (CT755Cell53.leafB ⟨18, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell53.leafLo ⟨18, by decide⟩ i)
      (CT755Cell53.leafHi ⟨18, by decide⟩ i))
    (fun i => halfQ (CT755Cell53.leafLo ⟨18, by decide⟩ i)
      (CT755Cell53.leafHi ⟨18, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8415 (main, cell 53 pos 19): `deltaX > 0` on the leaf box. -/
theorem dxp_8415 (x : Fin 6 → ℝ)
    (hx : (CT755Cell53.leafB ⟨19, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell53.leafLo ⟨19, by decide⟩ i)
      (CT755Cell53.leafHi ⟨19, by decide⟩ i))
    (fun i => halfQ (CT755Cell53.leafLo ⟨19, by decide⟩ i)
      (CT755Cell53.leafHi ⟨19, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8416 (main, cell 53 pos 20): `deltaX > 0` on the leaf box. -/
theorem dxp_8416 (x : Fin 6 → ℝ)
    (hx : (CT755Cell53.leafB ⟨20, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell53.leafLo ⟨20, by decide⟩ i)
      (CT755Cell53.leafHi ⟨20, by decide⟩ i))
    (fun i => halfQ (CT755Cell53.leafLo ⟨20, by decide⟩ i)
      (CT755Cell53.leafHi ⟨20, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8417 (main, cell 53 pos 21): `deltaX > 0` on the leaf box. -/
theorem dxp_8417 (x : Fin 6 → ℝ)
    (hx : (CT755Cell53.leafB ⟨21, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell53.leafLo ⟨21, by decide⟩ i)
      (CT755Cell53.leafHi ⟨21, by decide⟩ i))
    (fun i => halfQ (CT755Cell53.leafLo ⟨21, by decide⟩ i)
      (CT755Cell53.leafHi ⟨21, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8419 (main, cell 53 pos 23): `deltaX > 0` on the leaf box. -/
theorem dxp_8419 (x : Fin 6 → ℝ)
    (hx : (CT755Cell53.leafB ⟨23, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell53.leafLo ⟨23, by decide⟩ i)
      (CT755Cell53.leafHi ⟨23, by decide⟩ i))
    (fun i => halfQ (CT755Cell53.leafLo ⟨23, by decide⟩ i)
      (CT755Cell53.leafHi ⟨23, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8420 (main, cell 53 pos 24): `deltaX > 0` on the leaf box. -/
theorem dxp_8420 (x : Fin 6 → ℝ)
    (hx : (CT755Cell53.leafB ⟨24, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell53.leafLo ⟨24, by decide⟩ i)
      (CT755Cell53.leafHi ⟨24, by decide⟩ i))
    (fun i => halfQ (CT755Cell53.leafLo ⟨24, by decide⟩ i)
      (CT755Cell53.leafHi ⟨24, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8423 (main, cell 53 pos 27): `deltaX > 0` on the leaf box. -/
theorem dxp_8423 (x : Fin 6 → ℝ)
    (hx : (CT755Cell53.leafB ⟨27, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell53.leafLo ⟨27, by decide⟩ i)
      (CT755Cell53.leafHi ⟨27, by decide⟩ i))
    (fun i => halfQ (CT755Cell53.leafLo ⟨27, by decide⟩ i)
      (CT755Cell53.leafHi ⟨27, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8424 (main, cell 53 pos 28): `deltaX > 0` on the leaf box. -/
theorem dxp_8424 (x : Fin 6 → ℝ)
    (hx : (CT755Cell53.leafB ⟨28, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell53.leafLo ⟨28, by decide⟩ i)
      (CT755Cell53.leafHi ⟨28, by decide⟩ i))
    (fun i => halfQ (CT755Cell53.leafLo ⟨28, by decide⟩ i)
      (CT755Cell53.leafHi ⟨28, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8427 (main, cell 53 pos 31): `deltaX > 0` on the leaf box. -/
theorem dxp_8427 (x : Fin 6 → ℝ)
    (hx : (CT755Cell53.leafB ⟨31, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell53.leafLo ⟨31, by decide⟩ i)
      (CT755Cell53.leafHi ⟨31, by decide⟩ i))
    (fun i => halfQ (CT755Cell53.leafLo ⟨31, by decide⟩ i)
      (CT755Cell53.leafHi ⟨31, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8429 (main, cell 53 pos 33): `deltaX > 0` on the leaf box. -/
theorem dxp_8429 (x : Fin 6 → ℝ)
    (hx : (CT755Cell53.leafB ⟨33, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell53.leafLo ⟨33, by decide⟩ i)
      (CT755Cell53.leafHi ⟨33, by decide⟩ i))
    (fun i => halfQ (CT755Cell53.leafLo ⟨33, by decide⟩ i)
      (CT755Cell53.leafHi ⟨33, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8432 (main, cell 53 pos 36): `deltaX > 0` on the leaf box. -/
theorem dxp_8432 (x : Fin 6 → ℝ)
    (hx : (CT755Cell53.leafB ⟨36, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell53.leafLo ⟨36, by decide⟩ i)
      (CT755Cell53.leafHi ⟨36, by decide⟩ i))
    (fun i => halfQ (CT755Cell53.leafLo ⟨36, by decide⟩ i)
      (CT755Cell53.leafHi ⟨36, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8434 (main, cell 53 pos 38): `deltaX > 0` on the leaf box. -/
theorem dxp_8434 (x : Fin 6 → ℝ)
    (hx : (CT755Cell53.leafB ⟨38, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell53.leafLo ⟨38, by decide⟩ i)
      (CT755Cell53.leafHi ⟨38, by decide⟩ i))
    (fun i => halfQ (CT755Cell53.leafLo ⟨38, by decide⟩ i)
      (CT755Cell53.leafHi ⟨38, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8435 (main, cell 53 pos 39): `deltaX > 0` on the leaf box. -/
theorem dxp_8435 (x : Fin 6 → ℝ)
    (hx : (CT755Cell53.leafB ⟨39, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell53.leafLo ⟨39, by decide⟩ i)
      (CT755Cell53.leafHi ⟨39, by decide⟩ i))
    (fun i => halfQ (CT755Cell53.leafLo ⟨39, by decide⟩ i)
      (CT755Cell53.leafHi ⟨39, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8436 (main, cell 53 pos 40): `deltaX > 0` on the leaf box. -/
theorem dxp_8436 (x : Fin 6 → ℝ)
    (hx : (CT755Cell53.leafB ⟨40, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell53.leafLo ⟨40, by decide⟩ i)
      (CT755Cell53.leafHi ⟨40, by decide⟩ i))
    (fun i => halfQ (CT755Cell53.leafLo ⟨40, by decide⟩ i)
      (CT755Cell53.leafHi ⟨40, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8438 (main, cell 53 pos 42): `deltaX > 0` on the leaf box. -/
theorem dxp_8438 (x : Fin 6 → ℝ)
    (hx : (CT755Cell53.leafB ⟨42, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell53.leafLo ⟨42, by decide⟩ i)
      (CT755Cell53.leafHi ⟨42, by decide⟩ i))
    (fun i => halfQ (CT755Cell53.leafLo ⟨42, by decide⟩ i)
      (CT755Cell53.leafHi ⟨42, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8439 (main, cell 53 pos 43): `deltaX > 0` on the leaf box. -/
theorem dxp_8439 (x : Fin 6 → ℝ)
    (hx : (CT755Cell53.leafB ⟨43, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell53.leafLo ⟨43, by decide⟩ i)
      (CT755Cell53.leafHi ⟨43, by decide⟩ i))
    (fun i => halfQ (CT755Cell53.leafLo ⟨43, by decide⟩ i)
      (CT755Cell53.leafHi ⟨43, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8440 (main, cell 53 pos 44): `deltaX > 0` on the leaf box. -/
theorem dxp_8440 (x : Fin 6 → ℝ)
    (hx : (CT755Cell53.leafB ⟨44, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell53.leafLo ⟨44, by decide⟩ i)
      (CT755Cell53.leafHi ⟨44, by decide⟩ i))
    (fun i => halfQ (CT755Cell53.leafLo ⟨44, by decide⟩ i)
      (CT755Cell53.leafHi ⟨44, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8441 (main, cell 53 pos 45): `deltaX > 0` on the leaf box. -/
theorem dxp_8441 (x : Fin 6 → ℝ)
    (hx : (CT755Cell53.leafB ⟨45, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell53.leafLo ⟨45, by decide⟩ i)
      (CT755Cell53.leafHi ⟨45, by decide⟩ i))
    (fun i => halfQ (CT755Cell53.leafLo ⟨45, by decide⟩ i)
      (CT755Cell53.leafHi ⟨45, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- The cell leaves as one dispatch. -/
theorem all_leaves (j : Fin 46) : ∀ x : Fin 6 → ℝ,
    (CT755Cell53.leafB j).mem x → SB755.P x := by
  intro x hx
  fin_cases j
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell53.leafLo ⟨0, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨0, by decide⟩ i)
        (hx i).1)
      (dxp_8396 x hx)
      (P2LmainB191.L8396.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell53.leafLo ⟨1, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨1, by decide⟩ i)
        (hx i).1)
      (dxp_8397 x hx)
      (P2LmainB191.L8397.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell53.leafLo ⟨2, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨2, by decide⟩ i)
        (hx i).1)
      (dxp_8398 x hx)
      (P2LmainB191.L8398.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell53.leafLo ⟨3, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨3, by decide⟩ i)
        (hx i).1)
      (dxp_8399 x hx)
      (P2LmainB191.L8399.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell53.leafLo ⟨4, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨4, by decide⟩ i)
        (hx i).1)
      (dxp_8400 x hx)
      (P2LmainB191.L8400.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell53.leafLo ⟨5, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨5, by decide⟩ i)
        (hx i).1)
      (dxp_8401 x hx)
      (P2LmainB191.L8401.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell53.leafLo ⟨6, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨6, by decide⟩ i)
        (hx i).1)
      (dxp_8402 x hx)
      (P2LmainB191.L8402.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell53.leafLo ⟨7, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨7, by decide⟩ i)
        (hx i).1)
      (dxp_8403 x hx)
      (P2LmainB191.L8403.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell53.leafLo ⟨8, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨8, by decide⟩ i)
        (hx i).1)
      (dxp_8404 x hx)
      (P2LmainB191.L8404.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell53.leafLo ⟨9, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨9, by decide⟩ i)
        (hx i).1)
      (dxp_8405 x hx)
      (P2LmainB191.L8405.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell53.leafLo ⟨10, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨10, by decide⟩ i)
        (hx i).1)
      (dxp_8406 x hx)
      (P2LmainB191.L8406.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell53.leafLo ⟨11, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨11, by decide⟩ i)
        (hx i).1)
      (dxp_8407 x hx)
      (P2LmainB191.L8407.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell53.leafLo ⟨12, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨12, by decide⟩ i)
        (hx i).1)
      (dxp_8408 x hx)
      (P2LmainB191.L8408.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell53.leafLo ⟨13, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨13, by decide⟩ i)
        (hx i).1)
      (dxp_8409 x hx)
      (P2LmainB191.L8409.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell53.leafLo ⟨14, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨14, by decide⟩ i)
        (hx i).1)
      (dxp_8410 x hx)
      (P2LmainB191.L8410.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell53.leafLo ⟨15, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨15, by decide⟩ i)
        (hx i).1)
      (dxp_8411 x hx)
      (P2LmainB191.L8411.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell53.leafLo ⟨16, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨16, by decide⟩ i)
        (hx i).1)
      (dxp_8412 x hx)
      (P2LmainB191.L8412.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell53.leafLo ⟨17, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨17, by decide⟩ i)
        (hx i).1)
      (dxp_8413 x hx)
      (P2LmainB191.L8413.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell53.leafLo ⟨18, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨18, by decide⟩ i)
        (hx i).1)
      (dxp_8414 x hx)
      (P2LmainB191.L8414.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell53.leafLo ⟨19, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨19, by decide⟩ i)
        (hx i).1)
      (dxp_8415 x hx)
      (P2LmainB191.L8415.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell53.leafLo ⟨20, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨20, by decide⟩ i)
        (hx i).1)
      (dxp_8416 x hx)
      (P2LmainB191.L8416.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell53.leafLo ⟨21, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨21, by decide⟩ i)
        (hx i).1)
      (dxp_8417 x hx)
      (P2LmainB191.L8417.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B5.L8418.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell53.leafLo ⟨23, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨23, by decide⟩ i)
        (hx i).1)
      (dxp_8419 x hx)
      (P2LmainB191.L8419.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell53.leafLo ⟨24, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨24, by decide⟩ i)
        (hx i).1)
      (dxp_8420 x hx)
      (P2LmainB192.L8420.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B5.L8421.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B5.L8422.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell53.leafLo ⟨27, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨27, by decide⟩ i)
        (hx i).1)
      (dxp_8423 x hx)
      (P2LmainB192.L8423.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell53.leafLo ⟨28, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨28, by decide⟩ i)
        (hx i).1)
      (dxp_8424 x hx)
      (P2LmainB192.L8424.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B5.L8425.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B5.L8426.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell53.leafLo ⟨31, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨31, by decide⟩ i)
        (hx i).1)
      (dxp_8427 x hx)
      (P2LmainB192.L8427.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B5.L8428.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell53.leafLo ⟨33, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨33, by decide⟩ i)
        (hx i).1)
      (dxp_8429 x hx)
      (P2LmainB192.L8429.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B5.L8430.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B5.L8431.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell53.leafLo ⟨36, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨36, by decide⟩ i)
        (hx i).1)
      (dxp_8432 x hx)
      (P2LmainB192.L8432.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B5.L8433.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell53.leafLo ⟨38, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨38, by decide⟩ i)
        (hx i).1)
      (dxp_8434 x hx)
      (P2LmainB192.L8434.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell53.leafLo ⟨39, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨39, by decide⟩ i)
        (hx i).1)
      (dxp_8435 x hx)
      (P2LmainB192.L8435.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell53.leafLo ⟨40, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨40, by decide⟩ i)
        (hx i).1)
      (dxp_8436 x hx)
      (P2LmainB192.L8436.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B5.L8437.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell53.leafLo ⟨42, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨42, by decide⟩ i)
        (hx i).1)
      (dxp_8438 x hx)
      (P2LmainB192.L8438.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell53.leafLo ⟨43, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨43, by decide⟩ i)
        (hx i).1)
      (dxp_8439 x hx)
      (P2LmainB192.L8439.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell53.leafLo ⟨44, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨44, by decide⟩ i)
        (hx i).1)
      (dxp_8440 x hx)
      (P2LmainB192.L8440.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell53.leafLo ⟨45, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨45, by decide⟩ i)
        (hx i).1)
      (dxp_8441 x hx)
      (P2LmainB192.L8441.target_pos x hx)

/-- **Cell cover**: the whole cell box satisfies the cover predicate. -/
theorem cell_cover (x : Fin 6 → ℝ) (hx : (SB755.cellBox 53).mem x) :
    SB755.P x :=
  CT755Cell53.coverTree_covers (fun j => all_leaves j) x hx

end

#print axioms cell_cover

end RT755Cell53
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
