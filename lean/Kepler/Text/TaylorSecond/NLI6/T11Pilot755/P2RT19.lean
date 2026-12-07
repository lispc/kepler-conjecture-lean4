/-
P2RT19 — lane `t11-222-land-w1` (2026-12-06).

Cell 19: 31 leaves (main:31).
Per-leaf disjunct dispatch + the cell cover through `CT755Cell19.coverTree`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.DeltaXTaylor
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Disj
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB62
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB63
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB64

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot755
namespace RT755Cell19

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero toQ_lt toQ_dZero)

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section

/-- Every cell leaf box has a strictly positive lower corner. -/
theorem leafLo_pos (j : Fin 31) (i : Fin 6) :
    (0 : ℚ) < ((CT755Cell19.leafLo j i).toQ) := by
  have h : (dZero.lt (CT755Cell19.leafLo j i)) = true := by
    revert j i
    decide +kernel
  have h2 := (toQ_lt dZero (CT755Cell19.leafLo j i)).mp h
  rwa [toQ_dZero] at h2

/-- Leaf 3544 (main, cell 19 pos 0): `deltaX > 0` on the leaf box. -/
theorem dxp_3544 (x : Fin 6 → ℝ)
    (hx : (CT755Cell19.leafB ⟨0, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell19.leafLo ⟨0, by decide⟩ i)
      (CT755Cell19.leafHi ⟨0, by decide⟩ i))
    (fun i => halfQ (CT755Cell19.leafLo ⟨0, by decide⟩ i)
      (CT755Cell19.leafHi ⟨0, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3545 (main, cell 19 pos 1): `deltaX > 0` on the leaf box. -/
theorem dxp_3545 (x : Fin 6 → ℝ)
    (hx : (CT755Cell19.leafB ⟨1, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell19.leafLo ⟨1, by decide⟩ i)
      (CT755Cell19.leafHi ⟨1, by decide⟩ i))
    (fun i => halfQ (CT755Cell19.leafLo ⟨1, by decide⟩ i)
      (CT755Cell19.leafHi ⟨1, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3546 (main, cell 19 pos 2): `deltaX > 0` on the leaf box. -/
theorem dxp_3546 (x : Fin 6 → ℝ)
    (hx : (CT755Cell19.leafB ⟨2, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell19.leafLo ⟨2, by decide⟩ i)
      (CT755Cell19.leafHi ⟨2, by decide⟩ i))
    (fun i => halfQ (CT755Cell19.leafLo ⟨2, by decide⟩ i)
      (CT755Cell19.leafHi ⟨2, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3547 (main, cell 19 pos 3): `deltaX > 0` on the leaf box. -/
theorem dxp_3547 (x : Fin 6 → ℝ)
    (hx : (CT755Cell19.leafB ⟨3, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell19.leafLo ⟨3, by decide⟩ i)
      (CT755Cell19.leafHi ⟨3, by decide⟩ i))
    (fun i => halfQ (CT755Cell19.leafLo ⟨3, by decide⟩ i)
      (CT755Cell19.leafHi ⟨3, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3548 (main, cell 19 pos 4): `deltaX > 0` on the leaf box. -/
theorem dxp_3548 (x : Fin 6 → ℝ)
    (hx : (CT755Cell19.leafB ⟨4, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell19.leafLo ⟨4, by decide⟩ i)
      (CT755Cell19.leafHi ⟨4, by decide⟩ i))
    (fun i => halfQ (CT755Cell19.leafLo ⟨4, by decide⟩ i)
      (CT755Cell19.leafHi ⟨4, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3549 (main, cell 19 pos 5): `deltaX > 0` on the leaf box. -/
theorem dxp_3549 (x : Fin 6 → ℝ)
    (hx : (CT755Cell19.leafB ⟨5, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell19.leafLo ⟨5, by decide⟩ i)
      (CT755Cell19.leafHi ⟨5, by decide⟩ i))
    (fun i => halfQ (CT755Cell19.leafLo ⟨5, by decide⟩ i)
      (CT755Cell19.leafHi ⟨5, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3550 (main, cell 19 pos 6): `deltaX > 0` on the leaf box. -/
theorem dxp_3550 (x : Fin 6 → ℝ)
    (hx : (CT755Cell19.leafB ⟨6, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell19.leafLo ⟨6, by decide⟩ i)
      (CT755Cell19.leafHi ⟨6, by decide⟩ i))
    (fun i => halfQ (CT755Cell19.leafLo ⟨6, by decide⟩ i)
      (CT755Cell19.leafHi ⟨6, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3551 (main, cell 19 pos 7): `deltaX > 0` on the leaf box. -/
theorem dxp_3551 (x : Fin 6 → ℝ)
    (hx : (CT755Cell19.leafB ⟨7, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell19.leafLo ⟨7, by decide⟩ i)
      (CT755Cell19.leafHi ⟨7, by decide⟩ i))
    (fun i => halfQ (CT755Cell19.leafLo ⟨7, by decide⟩ i)
      (CT755Cell19.leafHi ⟨7, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3552 (main, cell 19 pos 8): `deltaX > 0` on the leaf box. -/
theorem dxp_3552 (x : Fin 6 → ℝ)
    (hx : (CT755Cell19.leafB ⟨8, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell19.leafLo ⟨8, by decide⟩ i)
      (CT755Cell19.leafHi ⟨8, by decide⟩ i))
    (fun i => halfQ (CT755Cell19.leafLo ⟨8, by decide⟩ i)
      (CT755Cell19.leafHi ⟨8, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3553 (main, cell 19 pos 9): `deltaX > 0` on the leaf box. -/
theorem dxp_3553 (x : Fin 6 → ℝ)
    (hx : (CT755Cell19.leafB ⟨9, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell19.leafLo ⟨9, by decide⟩ i)
      (CT755Cell19.leafHi ⟨9, by decide⟩ i))
    (fun i => halfQ (CT755Cell19.leafLo ⟨9, by decide⟩ i)
      (CT755Cell19.leafHi ⟨9, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3554 (main, cell 19 pos 10): `deltaX > 0` on the leaf box. -/
theorem dxp_3554 (x : Fin 6 → ℝ)
    (hx : (CT755Cell19.leafB ⟨10, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell19.leafLo ⟨10, by decide⟩ i)
      (CT755Cell19.leafHi ⟨10, by decide⟩ i))
    (fun i => halfQ (CT755Cell19.leafLo ⟨10, by decide⟩ i)
      (CT755Cell19.leafHi ⟨10, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3555 (main, cell 19 pos 11): `deltaX > 0` on the leaf box. -/
theorem dxp_3555 (x : Fin 6 → ℝ)
    (hx : (CT755Cell19.leafB ⟨11, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell19.leafLo ⟨11, by decide⟩ i)
      (CT755Cell19.leafHi ⟨11, by decide⟩ i))
    (fun i => halfQ (CT755Cell19.leafLo ⟨11, by decide⟩ i)
      (CT755Cell19.leafHi ⟨11, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3556 (main, cell 19 pos 12): `deltaX > 0` on the leaf box. -/
theorem dxp_3556 (x : Fin 6 → ℝ)
    (hx : (CT755Cell19.leafB ⟨12, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell19.leafLo ⟨12, by decide⟩ i)
      (CT755Cell19.leafHi ⟨12, by decide⟩ i))
    (fun i => halfQ (CT755Cell19.leafLo ⟨12, by decide⟩ i)
      (CT755Cell19.leafHi ⟨12, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3557 (main, cell 19 pos 13): `deltaX > 0` on the leaf box. -/
theorem dxp_3557 (x : Fin 6 → ℝ)
    (hx : (CT755Cell19.leafB ⟨13, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell19.leafLo ⟨13, by decide⟩ i)
      (CT755Cell19.leafHi ⟨13, by decide⟩ i))
    (fun i => halfQ (CT755Cell19.leafLo ⟨13, by decide⟩ i)
      (CT755Cell19.leafHi ⟨13, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3558 (main, cell 19 pos 14): `deltaX > 0` on the leaf box. -/
theorem dxp_3558 (x : Fin 6 → ℝ)
    (hx : (CT755Cell19.leafB ⟨14, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell19.leafLo ⟨14, by decide⟩ i)
      (CT755Cell19.leafHi ⟨14, by decide⟩ i))
    (fun i => halfQ (CT755Cell19.leafLo ⟨14, by decide⟩ i)
      (CT755Cell19.leafHi ⟨14, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3559 (main, cell 19 pos 15): `deltaX > 0` on the leaf box. -/
theorem dxp_3559 (x : Fin 6 → ℝ)
    (hx : (CT755Cell19.leafB ⟨15, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell19.leafLo ⟨15, by decide⟩ i)
      (CT755Cell19.leafHi ⟨15, by decide⟩ i))
    (fun i => halfQ (CT755Cell19.leafLo ⟨15, by decide⟩ i)
      (CT755Cell19.leafHi ⟨15, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3560 (main, cell 19 pos 16): `deltaX > 0` on the leaf box. -/
theorem dxp_3560 (x : Fin 6 → ℝ)
    (hx : (CT755Cell19.leafB ⟨16, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell19.leafLo ⟨16, by decide⟩ i)
      (CT755Cell19.leafHi ⟨16, by decide⟩ i))
    (fun i => halfQ (CT755Cell19.leafLo ⟨16, by decide⟩ i)
      (CT755Cell19.leafHi ⟨16, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3561 (main, cell 19 pos 17): `deltaX > 0` on the leaf box. -/
theorem dxp_3561 (x : Fin 6 → ℝ)
    (hx : (CT755Cell19.leafB ⟨17, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell19.leafLo ⟨17, by decide⟩ i)
      (CT755Cell19.leafHi ⟨17, by decide⟩ i))
    (fun i => halfQ (CT755Cell19.leafLo ⟨17, by decide⟩ i)
      (CT755Cell19.leafHi ⟨17, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3562 (main, cell 19 pos 18): `deltaX > 0` on the leaf box. -/
theorem dxp_3562 (x : Fin 6 → ℝ)
    (hx : (CT755Cell19.leafB ⟨18, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell19.leafLo ⟨18, by decide⟩ i)
      (CT755Cell19.leafHi ⟨18, by decide⟩ i))
    (fun i => halfQ (CT755Cell19.leafLo ⟨18, by decide⟩ i)
      (CT755Cell19.leafHi ⟨18, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3563 (main, cell 19 pos 19): `deltaX > 0` on the leaf box. -/
theorem dxp_3563 (x : Fin 6 → ℝ)
    (hx : (CT755Cell19.leafB ⟨19, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell19.leafLo ⟨19, by decide⟩ i)
      (CT755Cell19.leafHi ⟨19, by decide⟩ i))
    (fun i => halfQ (CT755Cell19.leafLo ⟨19, by decide⟩ i)
      (CT755Cell19.leafHi ⟨19, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3564 (main, cell 19 pos 20): `deltaX > 0` on the leaf box. -/
theorem dxp_3564 (x : Fin 6 → ℝ)
    (hx : (CT755Cell19.leafB ⟨20, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell19.leafLo ⟨20, by decide⟩ i)
      (CT755Cell19.leafHi ⟨20, by decide⟩ i))
    (fun i => halfQ (CT755Cell19.leafLo ⟨20, by decide⟩ i)
      (CT755Cell19.leafHi ⟨20, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3565 (main, cell 19 pos 21): `deltaX > 0` on the leaf box. -/
theorem dxp_3565 (x : Fin 6 → ℝ)
    (hx : (CT755Cell19.leafB ⟨21, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell19.leafLo ⟨21, by decide⟩ i)
      (CT755Cell19.leafHi ⟨21, by decide⟩ i))
    (fun i => halfQ (CT755Cell19.leafLo ⟨21, by decide⟩ i)
      (CT755Cell19.leafHi ⟨21, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3566 (main, cell 19 pos 22): `deltaX > 0` on the leaf box. -/
theorem dxp_3566 (x : Fin 6 → ℝ)
    (hx : (CT755Cell19.leafB ⟨22, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell19.leafLo ⟨22, by decide⟩ i)
      (CT755Cell19.leafHi ⟨22, by decide⟩ i))
    (fun i => halfQ (CT755Cell19.leafLo ⟨22, by decide⟩ i)
      (CT755Cell19.leafHi ⟨22, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3567 (main, cell 19 pos 23): `deltaX > 0` on the leaf box. -/
theorem dxp_3567 (x : Fin 6 → ℝ)
    (hx : (CT755Cell19.leafB ⟨23, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell19.leafLo ⟨23, by decide⟩ i)
      (CT755Cell19.leafHi ⟨23, by decide⟩ i))
    (fun i => halfQ (CT755Cell19.leafLo ⟨23, by decide⟩ i)
      (CT755Cell19.leafHi ⟨23, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3568 (main, cell 19 pos 24): `deltaX > 0` on the leaf box. -/
theorem dxp_3568 (x : Fin 6 → ℝ)
    (hx : (CT755Cell19.leafB ⟨24, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell19.leafLo ⟨24, by decide⟩ i)
      (CT755Cell19.leafHi ⟨24, by decide⟩ i))
    (fun i => halfQ (CT755Cell19.leafLo ⟨24, by decide⟩ i)
      (CT755Cell19.leafHi ⟨24, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3569 (main, cell 19 pos 25): `deltaX > 0` on the leaf box. -/
theorem dxp_3569 (x : Fin 6 → ℝ)
    (hx : (CT755Cell19.leafB ⟨25, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell19.leafLo ⟨25, by decide⟩ i)
      (CT755Cell19.leafHi ⟨25, by decide⟩ i))
    (fun i => halfQ (CT755Cell19.leafLo ⟨25, by decide⟩ i)
      (CT755Cell19.leafHi ⟨25, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3570 (main, cell 19 pos 26): `deltaX > 0` on the leaf box. -/
theorem dxp_3570 (x : Fin 6 → ℝ)
    (hx : (CT755Cell19.leafB ⟨26, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell19.leafLo ⟨26, by decide⟩ i)
      (CT755Cell19.leafHi ⟨26, by decide⟩ i))
    (fun i => halfQ (CT755Cell19.leafLo ⟨26, by decide⟩ i)
      (CT755Cell19.leafHi ⟨26, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3571 (main, cell 19 pos 27): `deltaX > 0` on the leaf box. -/
theorem dxp_3571 (x : Fin 6 → ℝ)
    (hx : (CT755Cell19.leafB ⟨27, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell19.leafLo ⟨27, by decide⟩ i)
      (CT755Cell19.leafHi ⟨27, by decide⟩ i))
    (fun i => halfQ (CT755Cell19.leafLo ⟨27, by decide⟩ i)
      (CT755Cell19.leafHi ⟨27, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3572 (main, cell 19 pos 28): `deltaX > 0` on the leaf box. -/
theorem dxp_3572 (x : Fin 6 → ℝ)
    (hx : (CT755Cell19.leafB ⟨28, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell19.leafLo ⟨28, by decide⟩ i)
      (CT755Cell19.leafHi ⟨28, by decide⟩ i))
    (fun i => halfQ (CT755Cell19.leafLo ⟨28, by decide⟩ i)
      (CT755Cell19.leafHi ⟨28, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3573 (main, cell 19 pos 29): `deltaX > 0` on the leaf box. -/
theorem dxp_3573 (x : Fin 6 → ℝ)
    (hx : (CT755Cell19.leafB ⟨29, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell19.leafLo ⟨29, by decide⟩ i)
      (CT755Cell19.leafHi ⟨29, by decide⟩ i))
    (fun i => halfQ (CT755Cell19.leafLo ⟨29, by decide⟩ i)
      (CT755Cell19.leafHi ⟨29, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3574 (main, cell 19 pos 30): `deltaX > 0` on the leaf box. -/
theorem dxp_3574 (x : Fin 6 → ℝ)
    (hx : (CT755Cell19.leafB ⟨30, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell19.leafLo ⟨30, by decide⟩ i)
      (CT755Cell19.leafHi ⟨30, by decide⟩ i))
    (fun i => halfQ (CT755Cell19.leafLo ⟨30, by decide⟩ i)
      (CT755Cell19.leafHi ⟨30, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- The cell leaves as one dispatch. -/
theorem all_leaves (j : Fin 31) : ∀ x : Fin 6 → ℝ,
    (CT755Cell19.leafB j).mem x → SB755.P x := by
  intro x hx
  fin_cases j
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell19.leafLo ⟨0, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨0, by decide⟩ i)
        (hx i).1)
      (dxp_3544 x hx)
      (P2LmainB62.L3544.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell19.leafLo ⟨1, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨1, by decide⟩ i)
        (hx i).1)
      (dxp_3545 x hx)
      (P2LmainB63.L3545.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell19.leafLo ⟨2, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨2, by decide⟩ i)
        (hx i).1)
      (dxp_3546 x hx)
      (P2LmainB63.L3546.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell19.leafLo ⟨3, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨3, by decide⟩ i)
        (hx i).1)
      (dxp_3547 x hx)
      (P2LmainB63.L3547.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell19.leafLo ⟨4, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨4, by decide⟩ i)
        (hx i).1)
      (dxp_3548 x hx)
      (P2LmainB63.L3548.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell19.leafLo ⟨5, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨5, by decide⟩ i)
        (hx i).1)
      (dxp_3549 x hx)
      (P2LmainB63.L3549.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell19.leafLo ⟨6, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨6, by decide⟩ i)
        (hx i).1)
      (dxp_3550 x hx)
      (P2LmainB63.L3550.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell19.leafLo ⟨7, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨7, by decide⟩ i)
        (hx i).1)
      (dxp_3551 x hx)
      (P2LmainB63.L3551.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell19.leafLo ⟨8, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨8, by decide⟩ i)
        (hx i).1)
      (dxp_3552 x hx)
      (P2LmainB63.L3552.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell19.leafLo ⟨9, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨9, by decide⟩ i)
        (hx i).1)
      (dxp_3553 x hx)
      (P2LmainB63.L3553.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell19.leafLo ⟨10, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨10, by decide⟩ i)
        (hx i).1)
      (dxp_3554 x hx)
      (P2LmainB63.L3554.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell19.leafLo ⟨11, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨11, by decide⟩ i)
        (hx i).1)
      (dxp_3555 x hx)
      (P2LmainB63.L3555.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell19.leafLo ⟨12, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨12, by decide⟩ i)
        (hx i).1)
      (dxp_3556 x hx)
      (P2LmainB63.L3556.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell19.leafLo ⟨13, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨13, by decide⟩ i)
        (hx i).1)
      (dxp_3557 x hx)
      (P2LmainB63.L3557.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell19.leafLo ⟨14, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨14, by decide⟩ i)
        (hx i).1)
      (dxp_3558 x hx)
      (P2LmainB63.L3558.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell19.leafLo ⟨15, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨15, by decide⟩ i)
        (hx i).1)
      (dxp_3559 x hx)
      (P2LmainB63.L3559.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell19.leafLo ⟨16, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨16, by decide⟩ i)
        (hx i).1)
      (dxp_3560 x hx)
      (P2LmainB63.L3560.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell19.leafLo ⟨17, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨17, by decide⟩ i)
        (hx i).1)
      (dxp_3561 x hx)
      (P2LmainB63.L3561.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell19.leafLo ⟨18, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨18, by decide⟩ i)
        (hx i).1)
      (dxp_3562 x hx)
      (P2LmainB63.L3562.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell19.leafLo ⟨19, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨19, by decide⟩ i)
        (hx i).1)
      (dxp_3563 x hx)
      (P2LmainB63.L3563.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell19.leafLo ⟨20, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨20, by decide⟩ i)
        (hx i).1)
      (dxp_3564 x hx)
      (P2LmainB63.L3564.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell19.leafLo ⟨21, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨21, by decide⟩ i)
        (hx i).1)
      (dxp_3565 x hx)
      (P2LmainB63.L3565.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell19.leafLo ⟨22, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨22, by decide⟩ i)
        (hx i).1)
      (dxp_3566 x hx)
      (P2LmainB63.L3566.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell19.leafLo ⟨23, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨23, by decide⟩ i)
        (hx i).1)
      (dxp_3567 x hx)
      (P2LmainB63.L3567.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell19.leafLo ⟨24, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨24, by decide⟩ i)
        (hx i).1)
      (dxp_3568 x hx)
      (P2LmainB63.L3568.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell19.leafLo ⟨25, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨25, by decide⟩ i)
        (hx i).1)
      (dxp_3569 x hx)
      (P2LmainB63.L3569.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell19.leafLo ⟨26, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨26, by decide⟩ i)
        (hx i).1)
      (dxp_3570 x hx)
      (P2LmainB64.L3570.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell19.leafLo ⟨27, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨27, by decide⟩ i)
        (hx i).1)
      (dxp_3571 x hx)
      (P2LmainB64.L3571.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell19.leafLo ⟨28, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨28, by decide⟩ i)
        (hx i).1)
      (dxp_3572 x hx)
      (P2LmainB64.L3572.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell19.leafLo ⟨29, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨29, by decide⟩ i)
        (hx i).1)
      (dxp_3573 x hx)
      (P2LmainB64.L3573.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell19.leafLo ⟨30, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨30, by decide⟩ i)
        (hx i).1)
      (dxp_3574 x hx)
      (P2LmainB64.L3574.target_pos x hx)

/-- **Cell cover**: the whole cell box satisfies the cover predicate. -/
theorem cell_cover (x : Fin 6 → ℝ) (hx : (SB755.cellBox 19).mem x) :
    SB755.P x :=
  CT755Cell19.coverTree_covers (fun j => all_leaves j) x hx

end

#print axioms cell_cover

end RT755Cell19
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
