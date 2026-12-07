/-
P2RT29 — lane `t11-222-land-w1` (2026-12-06).

Cell 29: 85 leaves (main:85).
Per-leaf disjunct dispatch + the cell cover through `CT755Cell29.coverTree`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.DeltaXTaylor
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Disj
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB107
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB108
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB109
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB110

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot755
namespace RT755Cell29

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero toQ_lt toQ_dZero)

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section

/-- Every cell leaf box has a strictly positive lower corner. -/
theorem leafLo_pos (j : Fin 85) (i : Fin 6) :
    (0 : ℚ) < ((CT755Cell29.leafLo j i).toQ) := by
  have h : (dZero.lt (CT755Cell29.leafLo j i)) = true := by
    revert j i
    decide +kernel
  have h2 := (toQ_lt dZero (CT755Cell29.leafLo j i)).mp h
  rwa [toQ_dZero] at h2

/-- Leaf 5519 (main, cell 29 pos 0): `deltaX > 0` on the leaf box. -/
theorem dxp_5519 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨0, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨0, by decide⟩ i)
      (CT755Cell29.leafHi ⟨0, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨0, by decide⟩ i)
      (CT755Cell29.leafHi ⟨0, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5520 (main, cell 29 pos 1): `deltaX > 0` on the leaf box. -/
theorem dxp_5520 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨1, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨1, by decide⟩ i)
      (CT755Cell29.leafHi ⟨1, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨1, by decide⟩ i)
      (CT755Cell29.leafHi ⟨1, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5521 (main, cell 29 pos 2): `deltaX > 0` on the leaf box. -/
theorem dxp_5521 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨2, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨2, by decide⟩ i)
      (CT755Cell29.leafHi ⟨2, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨2, by decide⟩ i)
      (CT755Cell29.leafHi ⟨2, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5522 (main, cell 29 pos 3): `deltaX > 0` on the leaf box. -/
theorem dxp_5522 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨3, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨3, by decide⟩ i)
      (CT755Cell29.leafHi ⟨3, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨3, by decide⟩ i)
      (CT755Cell29.leafHi ⟨3, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5523 (main, cell 29 pos 4): `deltaX > 0` on the leaf box. -/
theorem dxp_5523 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨4, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨4, by decide⟩ i)
      (CT755Cell29.leafHi ⟨4, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨4, by decide⟩ i)
      (CT755Cell29.leafHi ⟨4, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5524 (main, cell 29 pos 5): `deltaX > 0` on the leaf box. -/
theorem dxp_5524 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨5, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨5, by decide⟩ i)
      (CT755Cell29.leafHi ⟨5, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨5, by decide⟩ i)
      (CT755Cell29.leafHi ⟨5, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5525 (main, cell 29 pos 6): `deltaX > 0` on the leaf box. -/
theorem dxp_5525 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨6, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨6, by decide⟩ i)
      (CT755Cell29.leafHi ⟨6, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨6, by decide⟩ i)
      (CT755Cell29.leafHi ⟨6, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5526 (main, cell 29 pos 7): `deltaX > 0` on the leaf box. -/
theorem dxp_5526 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨7, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨7, by decide⟩ i)
      (CT755Cell29.leafHi ⟨7, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨7, by decide⟩ i)
      (CT755Cell29.leafHi ⟨7, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5527 (main, cell 29 pos 8): `deltaX > 0` on the leaf box. -/
theorem dxp_5527 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨8, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨8, by decide⟩ i)
      (CT755Cell29.leafHi ⟨8, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨8, by decide⟩ i)
      (CT755Cell29.leafHi ⟨8, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5528 (main, cell 29 pos 9): `deltaX > 0` on the leaf box. -/
theorem dxp_5528 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨9, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨9, by decide⟩ i)
      (CT755Cell29.leafHi ⟨9, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨9, by decide⟩ i)
      (CT755Cell29.leafHi ⟨9, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5529 (main, cell 29 pos 10): `deltaX > 0` on the leaf box. -/
theorem dxp_5529 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨10, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨10, by decide⟩ i)
      (CT755Cell29.leafHi ⟨10, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨10, by decide⟩ i)
      (CT755Cell29.leafHi ⟨10, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5530 (main, cell 29 pos 11): `deltaX > 0` on the leaf box. -/
theorem dxp_5530 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨11, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨11, by decide⟩ i)
      (CT755Cell29.leafHi ⟨11, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨11, by decide⟩ i)
      (CT755Cell29.leafHi ⟨11, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5531 (main, cell 29 pos 12): `deltaX > 0` on the leaf box. -/
theorem dxp_5531 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨12, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨12, by decide⟩ i)
      (CT755Cell29.leafHi ⟨12, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨12, by decide⟩ i)
      (CT755Cell29.leafHi ⟨12, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5532 (main, cell 29 pos 13): `deltaX > 0` on the leaf box. -/
theorem dxp_5532 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨13, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨13, by decide⟩ i)
      (CT755Cell29.leafHi ⟨13, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨13, by decide⟩ i)
      (CT755Cell29.leafHi ⟨13, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5533 (main, cell 29 pos 14): `deltaX > 0` on the leaf box. -/
theorem dxp_5533 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨14, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨14, by decide⟩ i)
      (CT755Cell29.leafHi ⟨14, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨14, by decide⟩ i)
      (CT755Cell29.leafHi ⟨14, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5534 (main, cell 29 pos 15): `deltaX > 0` on the leaf box. -/
theorem dxp_5534 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨15, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨15, by decide⟩ i)
      (CT755Cell29.leafHi ⟨15, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨15, by decide⟩ i)
      (CT755Cell29.leafHi ⟨15, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5535 (main, cell 29 pos 16): `deltaX > 0` on the leaf box. -/
theorem dxp_5535 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨16, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨16, by decide⟩ i)
      (CT755Cell29.leafHi ⟨16, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨16, by decide⟩ i)
      (CT755Cell29.leafHi ⟨16, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5536 (main, cell 29 pos 17): `deltaX > 0` on the leaf box. -/
theorem dxp_5536 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨17, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨17, by decide⟩ i)
      (CT755Cell29.leafHi ⟨17, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨17, by decide⟩ i)
      (CT755Cell29.leafHi ⟨17, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5537 (main, cell 29 pos 18): `deltaX > 0` on the leaf box. -/
theorem dxp_5537 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨18, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨18, by decide⟩ i)
      (CT755Cell29.leafHi ⟨18, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨18, by decide⟩ i)
      (CT755Cell29.leafHi ⟨18, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5538 (main, cell 29 pos 19): `deltaX > 0` on the leaf box. -/
theorem dxp_5538 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨19, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨19, by decide⟩ i)
      (CT755Cell29.leafHi ⟨19, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨19, by decide⟩ i)
      (CT755Cell29.leafHi ⟨19, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5539 (main, cell 29 pos 20): `deltaX > 0` on the leaf box. -/
theorem dxp_5539 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨20, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨20, by decide⟩ i)
      (CT755Cell29.leafHi ⟨20, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨20, by decide⟩ i)
      (CT755Cell29.leafHi ⟨20, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5540 (main, cell 29 pos 21): `deltaX > 0` on the leaf box. -/
theorem dxp_5540 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨21, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨21, by decide⟩ i)
      (CT755Cell29.leafHi ⟨21, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨21, by decide⟩ i)
      (CT755Cell29.leafHi ⟨21, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5541 (main, cell 29 pos 22): `deltaX > 0` on the leaf box. -/
theorem dxp_5541 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨22, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨22, by decide⟩ i)
      (CT755Cell29.leafHi ⟨22, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨22, by decide⟩ i)
      (CT755Cell29.leafHi ⟨22, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5542 (main, cell 29 pos 23): `deltaX > 0` on the leaf box. -/
theorem dxp_5542 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨23, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨23, by decide⟩ i)
      (CT755Cell29.leafHi ⟨23, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨23, by decide⟩ i)
      (CT755Cell29.leafHi ⟨23, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5543 (main, cell 29 pos 24): `deltaX > 0` on the leaf box. -/
theorem dxp_5543 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨24, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨24, by decide⟩ i)
      (CT755Cell29.leafHi ⟨24, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨24, by decide⟩ i)
      (CT755Cell29.leafHi ⟨24, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5544 (main, cell 29 pos 25): `deltaX > 0` on the leaf box. -/
theorem dxp_5544 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨25, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨25, by decide⟩ i)
      (CT755Cell29.leafHi ⟨25, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨25, by decide⟩ i)
      (CT755Cell29.leafHi ⟨25, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5545 (main, cell 29 pos 26): `deltaX > 0` on the leaf box. -/
theorem dxp_5545 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨26, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨26, by decide⟩ i)
      (CT755Cell29.leafHi ⟨26, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨26, by decide⟩ i)
      (CT755Cell29.leafHi ⟨26, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5546 (main, cell 29 pos 27): `deltaX > 0` on the leaf box. -/
theorem dxp_5546 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨27, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨27, by decide⟩ i)
      (CT755Cell29.leafHi ⟨27, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨27, by decide⟩ i)
      (CT755Cell29.leafHi ⟨27, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5547 (main, cell 29 pos 28): `deltaX > 0` on the leaf box. -/
theorem dxp_5547 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨28, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨28, by decide⟩ i)
      (CT755Cell29.leafHi ⟨28, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨28, by decide⟩ i)
      (CT755Cell29.leafHi ⟨28, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5548 (main, cell 29 pos 29): `deltaX > 0` on the leaf box. -/
theorem dxp_5548 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨29, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨29, by decide⟩ i)
      (CT755Cell29.leafHi ⟨29, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨29, by decide⟩ i)
      (CT755Cell29.leafHi ⟨29, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5549 (main, cell 29 pos 30): `deltaX > 0` on the leaf box. -/
theorem dxp_5549 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨30, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨30, by decide⟩ i)
      (CT755Cell29.leafHi ⟨30, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨30, by decide⟩ i)
      (CT755Cell29.leafHi ⟨30, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5550 (main, cell 29 pos 31): `deltaX > 0` on the leaf box. -/
theorem dxp_5550 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨31, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨31, by decide⟩ i)
      (CT755Cell29.leafHi ⟨31, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨31, by decide⟩ i)
      (CT755Cell29.leafHi ⟨31, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5551 (main, cell 29 pos 32): `deltaX > 0` on the leaf box. -/
theorem dxp_5551 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨32, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨32, by decide⟩ i)
      (CT755Cell29.leafHi ⟨32, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨32, by decide⟩ i)
      (CT755Cell29.leafHi ⟨32, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5552 (main, cell 29 pos 33): `deltaX > 0` on the leaf box. -/
theorem dxp_5552 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨33, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨33, by decide⟩ i)
      (CT755Cell29.leafHi ⟨33, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨33, by decide⟩ i)
      (CT755Cell29.leafHi ⟨33, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5553 (main, cell 29 pos 34): `deltaX > 0` on the leaf box. -/
theorem dxp_5553 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨34, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨34, by decide⟩ i)
      (CT755Cell29.leafHi ⟨34, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨34, by decide⟩ i)
      (CT755Cell29.leafHi ⟨34, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5554 (main, cell 29 pos 35): `deltaX > 0` on the leaf box. -/
theorem dxp_5554 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨35, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨35, by decide⟩ i)
      (CT755Cell29.leafHi ⟨35, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨35, by decide⟩ i)
      (CT755Cell29.leafHi ⟨35, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5555 (main, cell 29 pos 36): `deltaX > 0` on the leaf box. -/
theorem dxp_5555 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨36, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨36, by decide⟩ i)
      (CT755Cell29.leafHi ⟨36, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨36, by decide⟩ i)
      (CT755Cell29.leafHi ⟨36, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5556 (main, cell 29 pos 37): `deltaX > 0` on the leaf box. -/
theorem dxp_5556 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨37, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨37, by decide⟩ i)
      (CT755Cell29.leafHi ⟨37, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨37, by decide⟩ i)
      (CT755Cell29.leafHi ⟨37, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5557 (main, cell 29 pos 38): `deltaX > 0` on the leaf box. -/
theorem dxp_5557 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨38, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨38, by decide⟩ i)
      (CT755Cell29.leafHi ⟨38, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨38, by decide⟩ i)
      (CT755Cell29.leafHi ⟨38, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5558 (main, cell 29 pos 39): `deltaX > 0` on the leaf box. -/
theorem dxp_5558 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨39, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨39, by decide⟩ i)
      (CT755Cell29.leafHi ⟨39, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨39, by decide⟩ i)
      (CT755Cell29.leafHi ⟨39, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5559 (main, cell 29 pos 40): `deltaX > 0` on the leaf box. -/
theorem dxp_5559 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨40, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨40, by decide⟩ i)
      (CT755Cell29.leafHi ⟨40, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨40, by decide⟩ i)
      (CT755Cell29.leafHi ⟨40, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5560 (main, cell 29 pos 41): `deltaX > 0` on the leaf box. -/
theorem dxp_5560 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨41, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨41, by decide⟩ i)
      (CT755Cell29.leafHi ⟨41, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨41, by decide⟩ i)
      (CT755Cell29.leafHi ⟨41, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5561 (main, cell 29 pos 42): `deltaX > 0` on the leaf box. -/
theorem dxp_5561 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨42, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨42, by decide⟩ i)
      (CT755Cell29.leafHi ⟨42, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨42, by decide⟩ i)
      (CT755Cell29.leafHi ⟨42, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5562 (main, cell 29 pos 43): `deltaX > 0` on the leaf box. -/
theorem dxp_5562 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨43, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨43, by decide⟩ i)
      (CT755Cell29.leafHi ⟨43, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨43, by decide⟩ i)
      (CT755Cell29.leafHi ⟨43, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5563 (main, cell 29 pos 44): `deltaX > 0` on the leaf box. -/
theorem dxp_5563 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨44, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨44, by decide⟩ i)
      (CT755Cell29.leafHi ⟨44, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨44, by decide⟩ i)
      (CT755Cell29.leafHi ⟨44, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5564 (main, cell 29 pos 45): `deltaX > 0` on the leaf box. -/
theorem dxp_5564 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨45, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨45, by decide⟩ i)
      (CT755Cell29.leafHi ⟨45, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨45, by decide⟩ i)
      (CT755Cell29.leafHi ⟨45, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5565 (main, cell 29 pos 46): `deltaX > 0` on the leaf box. -/
theorem dxp_5565 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨46, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨46, by decide⟩ i)
      (CT755Cell29.leafHi ⟨46, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨46, by decide⟩ i)
      (CT755Cell29.leafHi ⟨46, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5566 (main, cell 29 pos 47): `deltaX > 0` on the leaf box. -/
theorem dxp_5566 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨47, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨47, by decide⟩ i)
      (CT755Cell29.leafHi ⟨47, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨47, by decide⟩ i)
      (CT755Cell29.leafHi ⟨47, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5567 (main, cell 29 pos 48): `deltaX > 0` on the leaf box. -/
theorem dxp_5567 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨48, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨48, by decide⟩ i)
      (CT755Cell29.leafHi ⟨48, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨48, by decide⟩ i)
      (CT755Cell29.leafHi ⟨48, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5568 (main, cell 29 pos 49): `deltaX > 0` on the leaf box. -/
theorem dxp_5568 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨49, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨49, by decide⟩ i)
      (CT755Cell29.leafHi ⟨49, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨49, by decide⟩ i)
      (CT755Cell29.leafHi ⟨49, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5569 (main, cell 29 pos 50): `deltaX > 0` on the leaf box. -/
theorem dxp_5569 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨50, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨50, by decide⟩ i)
      (CT755Cell29.leafHi ⟨50, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨50, by decide⟩ i)
      (CT755Cell29.leafHi ⟨50, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5570 (main, cell 29 pos 51): `deltaX > 0` on the leaf box. -/
theorem dxp_5570 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨51, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨51, by decide⟩ i)
      (CT755Cell29.leafHi ⟨51, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨51, by decide⟩ i)
      (CT755Cell29.leafHi ⟨51, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5571 (main, cell 29 pos 52): `deltaX > 0` on the leaf box. -/
theorem dxp_5571 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨52, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨52, by decide⟩ i)
      (CT755Cell29.leafHi ⟨52, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨52, by decide⟩ i)
      (CT755Cell29.leafHi ⟨52, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5572 (main, cell 29 pos 53): `deltaX > 0` on the leaf box. -/
theorem dxp_5572 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨53, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨53, by decide⟩ i)
      (CT755Cell29.leafHi ⟨53, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨53, by decide⟩ i)
      (CT755Cell29.leafHi ⟨53, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5573 (main, cell 29 pos 54): `deltaX > 0` on the leaf box. -/
theorem dxp_5573 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨54, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨54, by decide⟩ i)
      (CT755Cell29.leafHi ⟨54, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨54, by decide⟩ i)
      (CT755Cell29.leafHi ⟨54, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5574 (main, cell 29 pos 55): `deltaX > 0` on the leaf box. -/
theorem dxp_5574 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨55, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨55, by decide⟩ i)
      (CT755Cell29.leafHi ⟨55, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨55, by decide⟩ i)
      (CT755Cell29.leafHi ⟨55, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5575 (main, cell 29 pos 56): `deltaX > 0` on the leaf box. -/
theorem dxp_5575 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨56, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨56, by decide⟩ i)
      (CT755Cell29.leafHi ⟨56, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨56, by decide⟩ i)
      (CT755Cell29.leafHi ⟨56, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5576 (main, cell 29 pos 57): `deltaX > 0` on the leaf box. -/
theorem dxp_5576 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨57, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨57, by decide⟩ i)
      (CT755Cell29.leafHi ⟨57, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨57, by decide⟩ i)
      (CT755Cell29.leafHi ⟨57, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5577 (main, cell 29 pos 58): `deltaX > 0` on the leaf box. -/
theorem dxp_5577 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨58, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨58, by decide⟩ i)
      (CT755Cell29.leafHi ⟨58, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨58, by decide⟩ i)
      (CT755Cell29.leafHi ⟨58, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5578 (main, cell 29 pos 59): `deltaX > 0` on the leaf box. -/
theorem dxp_5578 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨59, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨59, by decide⟩ i)
      (CT755Cell29.leafHi ⟨59, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨59, by decide⟩ i)
      (CT755Cell29.leafHi ⟨59, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5579 (main, cell 29 pos 60): `deltaX > 0` on the leaf box. -/
theorem dxp_5579 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨60, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨60, by decide⟩ i)
      (CT755Cell29.leafHi ⟨60, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨60, by decide⟩ i)
      (CT755Cell29.leafHi ⟨60, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5580 (main, cell 29 pos 61): `deltaX > 0` on the leaf box. -/
theorem dxp_5580 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨61, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨61, by decide⟩ i)
      (CT755Cell29.leafHi ⟨61, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨61, by decide⟩ i)
      (CT755Cell29.leafHi ⟨61, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5581 (main, cell 29 pos 62): `deltaX > 0` on the leaf box. -/
theorem dxp_5581 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨62, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨62, by decide⟩ i)
      (CT755Cell29.leafHi ⟨62, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨62, by decide⟩ i)
      (CT755Cell29.leafHi ⟨62, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5582 (main, cell 29 pos 63): `deltaX > 0` on the leaf box. -/
theorem dxp_5582 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨63, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨63, by decide⟩ i)
      (CT755Cell29.leafHi ⟨63, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨63, by decide⟩ i)
      (CT755Cell29.leafHi ⟨63, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5583 (main, cell 29 pos 64): `deltaX > 0` on the leaf box. -/
theorem dxp_5583 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨64, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨64, by decide⟩ i)
      (CT755Cell29.leafHi ⟨64, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨64, by decide⟩ i)
      (CT755Cell29.leafHi ⟨64, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5584 (main, cell 29 pos 65): `deltaX > 0` on the leaf box. -/
theorem dxp_5584 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨65, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨65, by decide⟩ i)
      (CT755Cell29.leafHi ⟨65, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨65, by decide⟩ i)
      (CT755Cell29.leafHi ⟨65, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5585 (main, cell 29 pos 66): `deltaX > 0` on the leaf box. -/
theorem dxp_5585 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨66, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨66, by decide⟩ i)
      (CT755Cell29.leafHi ⟨66, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨66, by decide⟩ i)
      (CT755Cell29.leafHi ⟨66, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5586 (main, cell 29 pos 67): `deltaX > 0` on the leaf box. -/
theorem dxp_5586 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨67, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨67, by decide⟩ i)
      (CT755Cell29.leafHi ⟨67, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨67, by decide⟩ i)
      (CT755Cell29.leafHi ⟨67, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5587 (main, cell 29 pos 68): `deltaX > 0` on the leaf box. -/
theorem dxp_5587 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨68, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨68, by decide⟩ i)
      (CT755Cell29.leafHi ⟨68, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨68, by decide⟩ i)
      (CT755Cell29.leafHi ⟨68, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5588 (main, cell 29 pos 69): `deltaX > 0` on the leaf box. -/
theorem dxp_5588 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨69, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨69, by decide⟩ i)
      (CT755Cell29.leafHi ⟨69, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨69, by decide⟩ i)
      (CT755Cell29.leafHi ⟨69, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5589 (main, cell 29 pos 70): `deltaX > 0` on the leaf box. -/
theorem dxp_5589 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨70, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨70, by decide⟩ i)
      (CT755Cell29.leafHi ⟨70, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨70, by decide⟩ i)
      (CT755Cell29.leafHi ⟨70, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5590 (main, cell 29 pos 71): `deltaX > 0` on the leaf box. -/
theorem dxp_5590 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨71, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨71, by decide⟩ i)
      (CT755Cell29.leafHi ⟨71, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨71, by decide⟩ i)
      (CT755Cell29.leafHi ⟨71, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5591 (main, cell 29 pos 72): `deltaX > 0` on the leaf box. -/
theorem dxp_5591 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨72, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨72, by decide⟩ i)
      (CT755Cell29.leafHi ⟨72, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨72, by decide⟩ i)
      (CT755Cell29.leafHi ⟨72, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5592 (main, cell 29 pos 73): `deltaX > 0` on the leaf box. -/
theorem dxp_5592 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨73, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨73, by decide⟩ i)
      (CT755Cell29.leafHi ⟨73, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨73, by decide⟩ i)
      (CT755Cell29.leafHi ⟨73, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5593 (main, cell 29 pos 74): `deltaX > 0` on the leaf box. -/
theorem dxp_5593 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨74, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨74, by decide⟩ i)
      (CT755Cell29.leafHi ⟨74, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨74, by decide⟩ i)
      (CT755Cell29.leafHi ⟨74, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5594 (main, cell 29 pos 75): `deltaX > 0` on the leaf box. -/
theorem dxp_5594 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨75, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨75, by decide⟩ i)
      (CT755Cell29.leafHi ⟨75, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨75, by decide⟩ i)
      (CT755Cell29.leafHi ⟨75, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5595 (main, cell 29 pos 76): `deltaX > 0` on the leaf box. -/
theorem dxp_5595 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨76, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨76, by decide⟩ i)
      (CT755Cell29.leafHi ⟨76, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨76, by decide⟩ i)
      (CT755Cell29.leafHi ⟨76, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5596 (main, cell 29 pos 77): `deltaX > 0` on the leaf box. -/
theorem dxp_5596 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨77, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨77, by decide⟩ i)
      (CT755Cell29.leafHi ⟨77, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨77, by decide⟩ i)
      (CT755Cell29.leafHi ⟨77, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5597 (main, cell 29 pos 78): `deltaX > 0` on the leaf box. -/
theorem dxp_5597 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨78, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨78, by decide⟩ i)
      (CT755Cell29.leafHi ⟨78, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨78, by decide⟩ i)
      (CT755Cell29.leafHi ⟨78, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5598 (main, cell 29 pos 79): `deltaX > 0` on the leaf box. -/
theorem dxp_5598 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨79, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨79, by decide⟩ i)
      (CT755Cell29.leafHi ⟨79, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨79, by decide⟩ i)
      (CT755Cell29.leafHi ⟨79, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5599 (main, cell 29 pos 80): `deltaX > 0` on the leaf box. -/
theorem dxp_5599 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨80, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨80, by decide⟩ i)
      (CT755Cell29.leafHi ⟨80, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨80, by decide⟩ i)
      (CT755Cell29.leafHi ⟨80, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5600 (main, cell 29 pos 81): `deltaX > 0` on the leaf box. -/
theorem dxp_5600 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨81, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨81, by decide⟩ i)
      (CT755Cell29.leafHi ⟨81, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨81, by decide⟩ i)
      (CT755Cell29.leafHi ⟨81, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5601 (main, cell 29 pos 82): `deltaX > 0` on the leaf box. -/
theorem dxp_5601 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨82, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨82, by decide⟩ i)
      (CT755Cell29.leafHi ⟨82, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨82, by decide⟩ i)
      (CT755Cell29.leafHi ⟨82, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5602 (main, cell 29 pos 83): `deltaX > 0` on the leaf box. -/
theorem dxp_5602 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨83, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨83, by decide⟩ i)
      (CT755Cell29.leafHi ⟨83, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨83, by decide⟩ i)
      (CT755Cell29.leafHi ⟨83, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5603 (main, cell 29 pos 84): `deltaX > 0` on the leaf box. -/
theorem dxp_5603 (x : Fin 6 → ℝ)
    (hx : (CT755Cell29.leafB ⟨84, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell29.leafLo ⟨84, by decide⟩ i)
      (CT755Cell29.leafHi ⟨84, by decide⟩ i))
    (fun i => halfQ (CT755Cell29.leafLo ⟨84, by decide⟩ i)
      (CT755Cell29.leafHi ⟨84, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- The cell leaves as one dispatch. -/
theorem all_leaves (j : Fin 85) : ∀ x : Fin 6 → ℝ,
    (CT755Cell29.leafB j).mem x → SB755.P x := by
  intro x hx
  fin_cases j
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨0, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨0, by decide⟩ i)
        (hx i).1)
      (dxp_5519 x hx)
      (P2LmainB107.L5519.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨1, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨1, by decide⟩ i)
        (hx i).1)
      (dxp_5520 x hx)
      (P2LmainB107.L5520.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨2, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨2, by decide⟩ i)
        (hx i).1)
      (dxp_5521 x hx)
      (P2LmainB107.L5521.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨3, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨3, by decide⟩ i)
        (hx i).1)
      (dxp_5522 x hx)
      (P2LmainB107.L5522.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨4, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨4, by decide⟩ i)
        (hx i).1)
      (dxp_5523 x hx)
      (P2LmainB107.L5523.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨5, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨5, by decide⟩ i)
        (hx i).1)
      (dxp_5524 x hx)
      (P2LmainB107.L5524.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨6, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨6, by decide⟩ i)
        (hx i).1)
      (dxp_5525 x hx)
      (P2LmainB107.L5525.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨7, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨7, by decide⟩ i)
        (hx i).1)
      (dxp_5526 x hx)
      (P2LmainB107.L5526.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨8, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨8, by decide⟩ i)
        (hx i).1)
      (dxp_5527 x hx)
      (P2LmainB107.L5527.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨9, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨9, by decide⟩ i)
        (hx i).1)
      (dxp_5528 x hx)
      (P2LmainB107.L5528.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨10, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨10, by decide⟩ i)
        (hx i).1)
      (dxp_5529 x hx)
      (P2LmainB107.L5529.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨11, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨11, by decide⟩ i)
        (hx i).1)
      (dxp_5530 x hx)
      (P2LmainB107.L5530.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨12, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨12, by decide⟩ i)
        (hx i).1)
      (dxp_5531 x hx)
      (P2LmainB107.L5531.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨13, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨13, by decide⟩ i)
        (hx i).1)
      (dxp_5532 x hx)
      (P2LmainB107.L5532.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨14, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨14, by decide⟩ i)
        (hx i).1)
      (dxp_5533 x hx)
      (P2LmainB107.L5533.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨15, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨15, by decide⟩ i)
        (hx i).1)
      (dxp_5534 x hx)
      (P2LmainB107.L5534.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨16, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨16, by decide⟩ i)
        (hx i).1)
      (dxp_5535 x hx)
      (P2LmainB107.L5535.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨17, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨17, by decide⟩ i)
        (hx i).1)
      (dxp_5536 x hx)
      (P2LmainB107.L5536.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨18, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨18, by decide⟩ i)
        (hx i).1)
      (dxp_5537 x hx)
      (P2LmainB107.L5537.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨19, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨19, by decide⟩ i)
        (hx i).1)
      (dxp_5538 x hx)
      (P2LmainB107.L5538.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨20, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨20, by decide⟩ i)
        (hx i).1)
      (dxp_5539 x hx)
      (P2LmainB108.L5539.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨21, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨21, by decide⟩ i)
        (hx i).1)
      (dxp_5540 x hx)
      (P2LmainB108.L5540.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨22, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨22, by decide⟩ i)
        (hx i).1)
      (dxp_5541 x hx)
      (P2LmainB108.L5541.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨23, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨23, by decide⟩ i)
        (hx i).1)
      (dxp_5542 x hx)
      (P2LmainB108.L5542.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨24, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨24, by decide⟩ i)
        (hx i).1)
      (dxp_5543 x hx)
      (P2LmainB108.L5543.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨25, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨25, by decide⟩ i)
        (hx i).1)
      (dxp_5544 x hx)
      (P2LmainB108.L5544.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨26, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨26, by decide⟩ i)
        (hx i).1)
      (dxp_5545 x hx)
      (P2LmainB108.L5545.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨27, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨27, by decide⟩ i)
        (hx i).1)
      (dxp_5546 x hx)
      (P2LmainB108.L5546.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨28, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨28, by decide⟩ i)
        (hx i).1)
      (dxp_5547 x hx)
      (P2LmainB108.L5547.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨29, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨29, by decide⟩ i)
        (hx i).1)
      (dxp_5548 x hx)
      (P2LmainB108.L5548.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨30, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨30, by decide⟩ i)
        (hx i).1)
      (dxp_5549 x hx)
      (P2LmainB108.L5549.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨31, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨31, by decide⟩ i)
        (hx i).1)
      (dxp_5550 x hx)
      (P2LmainB108.L5550.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨32, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨32, by decide⟩ i)
        (hx i).1)
      (dxp_5551 x hx)
      (P2LmainB108.L5551.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨33, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨33, by decide⟩ i)
        (hx i).1)
      (dxp_5552 x hx)
      (P2LmainB108.L5552.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨34, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨34, by decide⟩ i)
        (hx i).1)
      (dxp_5553 x hx)
      (P2LmainB108.L5553.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨35, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨35, by decide⟩ i)
        (hx i).1)
      (dxp_5554 x hx)
      (P2LmainB108.L5554.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨36, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨36, by decide⟩ i)
        (hx i).1)
      (dxp_5555 x hx)
      (P2LmainB108.L5555.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨37, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨37, by decide⟩ i)
        (hx i).1)
      (dxp_5556 x hx)
      (P2LmainB108.L5556.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨38, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨38, by decide⟩ i)
        (hx i).1)
      (dxp_5557 x hx)
      (P2LmainB108.L5557.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨39, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨39, by decide⟩ i)
        (hx i).1)
      (dxp_5558 x hx)
      (P2LmainB108.L5558.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨40, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨40, by decide⟩ i)
        (hx i).1)
      (dxp_5559 x hx)
      (P2LmainB108.L5559.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨41, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨41, by decide⟩ i)
        (hx i).1)
      (dxp_5560 x hx)
      (P2LmainB108.L5560.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨42, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨42, by decide⟩ i)
        (hx i).1)
      (dxp_5561 x hx)
      (P2LmainB108.L5561.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨43, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨43, by decide⟩ i)
        (hx i).1)
      (dxp_5562 x hx)
      (P2LmainB108.L5562.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨44, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨44, by decide⟩ i)
        (hx i).1)
      (dxp_5563 x hx)
      (P2LmainB108.L5563.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨45, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨45, by decide⟩ i)
        (hx i).1)
      (dxp_5564 x hx)
      (P2LmainB109.L5564.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨46, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨46, by decide⟩ i)
        (hx i).1)
      (dxp_5565 x hx)
      (P2LmainB109.L5565.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨47, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨47, by decide⟩ i)
        (hx i).1)
      (dxp_5566 x hx)
      (P2LmainB109.L5566.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨48, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨48, by decide⟩ i)
        (hx i).1)
      (dxp_5567 x hx)
      (P2LmainB109.L5567.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨49, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨49, by decide⟩ i)
        (hx i).1)
      (dxp_5568 x hx)
      (P2LmainB109.L5568.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨50, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨50, by decide⟩ i)
        (hx i).1)
      (dxp_5569 x hx)
      (P2LmainB109.L5569.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨51, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨51, by decide⟩ i)
        (hx i).1)
      (dxp_5570 x hx)
      (P2LmainB109.L5570.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨52, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨52, by decide⟩ i)
        (hx i).1)
      (dxp_5571 x hx)
      (P2LmainB109.L5571.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨53, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨53, by decide⟩ i)
        (hx i).1)
      (dxp_5572 x hx)
      (P2LmainB109.L5572.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨54, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨54, by decide⟩ i)
        (hx i).1)
      (dxp_5573 x hx)
      (P2LmainB109.L5573.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨55, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨55, by decide⟩ i)
        (hx i).1)
      (dxp_5574 x hx)
      (P2LmainB109.L5574.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨56, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨56, by decide⟩ i)
        (hx i).1)
      (dxp_5575 x hx)
      (P2LmainB109.L5575.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨57, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨57, by decide⟩ i)
        (hx i).1)
      (dxp_5576 x hx)
      (P2LmainB109.L5576.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨58, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨58, by decide⟩ i)
        (hx i).1)
      (dxp_5577 x hx)
      (P2LmainB109.L5577.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨59, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨59, by decide⟩ i)
        (hx i).1)
      (dxp_5578 x hx)
      (P2LmainB109.L5578.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨60, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨60, by decide⟩ i)
        (hx i).1)
      (dxp_5579 x hx)
      (P2LmainB109.L5579.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨61, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨61, by decide⟩ i)
        (hx i).1)
      (dxp_5580 x hx)
      (P2LmainB109.L5580.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨62, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨62, by decide⟩ i)
        (hx i).1)
      (dxp_5581 x hx)
      (P2LmainB109.L5581.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨63, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨63, by decide⟩ i)
        (hx i).1)
      (dxp_5582 x hx)
      (P2LmainB109.L5582.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨64, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨64, by decide⟩ i)
        (hx i).1)
      (dxp_5583 x hx)
      (P2LmainB109.L5583.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨65, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨65, by decide⟩ i)
        (hx i).1)
      (dxp_5584 x hx)
      (P2LmainB109.L5584.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨66, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨66, by decide⟩ i)
        (hx i).1)
      (dxp_5585 x hx)
      (P2LmainB109.L5585.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨67, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨67, by decide⟩ i)
        (hx i).1)
      (dxp_5586 x hx)
      (P2LmainB109.L5586.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨68, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨68, by decide⟩ i)
        (hx i).1)
      (dxp_5587 x hx)
      (P2LmainB109.L5587.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨69, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨69, by decide⟩ i)
        (hx i).1)
      (dxp_5588 x hx)
      (P2LmainB109.L5588.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨70, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨70, by decide⟩ i)
        (hx i).1)
      (dxp_5589 x hx)
      (P2LmainB110.L5589.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨71, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨71, by decide⟩ i)
        (hx i).1)
      (dxp_5590 x hx)
      (P2LmainB110.L5590.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨72, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨72, by decide⟩ i)
        (hx i).1)
      (dxp_5591 x hx)
      (P2LmainB110.L5591.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨73, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨73, by decide⟩ i)
        (hx i).1)
      (dxp_5592 x hx)
      (P2LmainB110.L5592.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨74, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨74, by decide⟩ i)
        (hx i).1)
      (dxp_5593 x hx)
      (P2LmainB110.L5593.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨75, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨75, by decide⟩ i)
        (hx i).1)
      (dxp_5594 x hx)
      (P2LmainB110.L5594.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨76, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨76, by decide⟩ i)
        (hx i).1)
      (dxp_5595 x hx)
      (P2LmainB110.L5595.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨77, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨77, by decide⟩ i)
        (hx i).1)
      (dxp_5596 x hx)
      (P2LmainB110.L5596.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨78, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨78, by decide⟩ i)
        (hx i).1)
      (dxp_5597 x hx)
      (P2LmainB110.L5597.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨79, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨79, by decide⟩ i)
        (hx i).1)
      (dxp_5598 x hx)
      (P2LmainB110.L5598.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨80, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨80, by decide⟩ i)
        (hx i).1)
      (dxp_5599 x hx)
      (P2LmainB110.L5599.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨81, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨81, by decide⟩ i)
        (hx i).1)
      (dxp_5600 x hx)
      (P2LmainB110.L5600.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨82, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨82, by decide⟩ i)
        (hx i).1)
      (dxp_5601 x hx)
      (P2LmainB110.L5601.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨83, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨83, by decide⟩ i)
        (hx i).1)
      (dxp_5602 x hx)
      (P2LmainB110.L5602.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell29.leafLo ⟨84, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨84, by decide⟩ i)
        (hx i).1)
      (dxp_5603 x hx)
      (P2LmainB110.L5603.target_pos x hx)

/-- **Cell cover**: the whole cell box satisfies the cover predicate. -/
theorem cell_cover (x : Fin 6 → ℝ) (hx : (SB755.cellBox 29).mem x) :
    SB755.P x :=
  CT755Cell29.coverTree_covers (fun j => all_leaves j) x hx

end

#print axioms cell_cover

end RT755Cell29
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
