/-
P2RT30 — lane `t11-222-land-w1` (2026-12-06).

Cell 30: 47 leaves (main:47).
Per-leaf disjunct dispatch + the cell cover through `CT755Cell30.coverTree`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.DeltaXTaylor
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Disj
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB110
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB111
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB112

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot755
namespace RT755Cell30

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero toQ_lt toQ_dZero)

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section

/-- Every cell leaf box has a strictly positive lower corner. -/
theorem leafLo_pos (j : Fin 47) (i : Fin 6) :
    (0 : ℚ) < ((CT755Cell30.leafLo j i).toQ) := by
  have h : (dZero.lt (CT755Cell30.leafLo j i)) = true := by
    revert j i
    decide +kernel
  have h2 := (toQ_lt dZero (CT755Cell30.leafLo j i)).mp h
  rwa [toQ_dZero] at h2

/-- Leaf 5604 (main, cell 30 pos 0): `deltaX > 0` on the leaf box. -/
theorem dxp_5604 (x : Fin 6 → ℝ)
    (hx : (CT755Cell30.leafB ⟨0, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell30.leafLo ⟨0, by decide⟩ i)
      (CT755Cell30.leafHi ⟨0, by decide⟩ i))
    (fun i => halfQ (CT755Cell30.leafLo ⟨0, by decide⟩ i)
      (CT755Cell30.leafHi ⟨0, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5605 (main, cell 30 pos 1): `deltaX > 0` on the leaf box. -/
theorem dxp_5605 (x : Fin 6 → ℝ)
    (hx : (CT755Cell30.leafB ⟨1, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell30.leafLo ⟨1, by decide⟩ i)
      (CT755Cell30.leafHi ⟨1, by decide⟩ i))
    (fun i => halfQ (CT755Cell30.leafLo ⟨1, by decide⟩ i)
      (CT755Cell30.leafHi ⟨1, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5606 (main, cell 30 pos 2): `deltaX > 0` on the leaf box. -/
theorem dxp_5606 (x : Fin 6 → ℝ)
    (hx : (CT755Cell30.leafB ⟨2, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell30.leafLo ⟨2, by decide⟩ i)
      (CT755Cell30.leafHi ⟨2, by decide⟩ i))
    (fun i => halfQ (CT755Cell30.leafLo ⟨2, by decide⟩ i)
      (CT755Cell30.leafHi ⟨2, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5607 (main, cell 30 pos 3): `deltaX > 0` on the leaf box. -/
theorem dxp_5607 (x : Fin 6 → ℝ)
    (hx : (CT755Cell30.leafB ⟨3, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell30.leafLo ⟨3, by decide⟩ i)
      (CT755Cell30.leafHi ⟨3, by decide⟩ i))
    (fun i => halfQ (CT755Cell30.leafLo ⟨3, by decide⟩ i)
      (CT755Cell30.leafHi ⟨3, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5608 (main, cell 30 pos 4): `deltaX > 0` on the leaf box. -/
theorem dxp_5608 (x : Fin 6 → ℝ)
    (hx : (CT755Cell30.leafB ⟨4, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell30.leafLo ⟨4, by decide⟩ i)
      (CT755Cell30.leafHi ⟨4, by decide⟩ i))
    (fun i => halfQ (CT755Cell30.leafLo ⟨4, by decide⟩ i)
      (CT755Cell30.leafHi ⟨4, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5609 (main, cell 30 pos 5): `deltaX > 0` on the leaf box. -/
theorem dxp_5609 (x : Fin 6 → ℝ)
    (hx : (CT755Cell30.leafB ⟨5, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell30.leafLo ⟨5, by decide⟩ i)
      (CT755Cell30.leafHi ⟨5, by decide⟩ i))
    (fun i => halfQ (CT755Cell30.leafLo ⟨5, by decide⟩ i)
      (CT755Cell30.leafHi ⟨5, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5610 (main, cell 30 pos 6): `deltaX > 0` on the leaf box. -/
theorem dxp_5610 (x : Fin 6 → ℝ)
    (hx : (CT755Cell30.leafB ⟨6, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell30.leafLo ⟨6, by decide⟩ i)
      (CT755Cell30.leafHi ⟨6, by decide⟩ i))
    (fun i => halfQ (CT755Cell30.leafLo ⟨6, by decide⟩ i)
      (CT755Cell30.leafHi ⟨6, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5611 (main, cell 30 pos 7): `deltaX > 0` on the leaf box. -/
theorem dxp_5611 (x : Fin 6 → ℝ)
    (hx : (CT755Cell30.leafB ⟨7, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell30.leafLo ⟨7, by decide⟩ i)
      (CT755Cell30.leafHi ⟨7, by decide⟩ i))
    (fun i => halfQ (CT755Cell30.leafLo ⟨7, by decide⟩ i)
      (CT755Cell30.leafHi ⟨7, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5612 (main, cell 30 pos 8): `deltaX > 0` on the leaf box. -/
theorem dxp_5612 (x : Fin 6 → ℝ)
    (hx : (CT755Cell30.leafB ⟨8, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell30.leafLo ⟨8, by decide⟩ i)
      (CT755Cell30.leafHi ⟨8, by decide⟩ i))
    (fun i => halfQ (CT755Cell30.leafLo ⟨8, by decide⟩ i)
      (CT755Cell30.leafHi ⟨8, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5613 (main, cell 30 pos 9): `deltaX > 0` on the leaf box. -/
theorem dxp_5613 (x : Fin 6 → ℝ)
    (hx : (CT755Cell30.leafB ⟨9, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell30.leafLo ⟨9, by decide⟩ i)
      (CT755Cell30.leafHi ⟨9, by decide⟩ i))
    (fun i => halfQ (CT755Cell30.leafLo ⟨9, by decide⟩ i)
      (CT755Cell30.leafHi ⟨9, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5614 (main, cell 30 pos 10): `deltaX > 0` on the leaf box. -/
theorem dxp_5614 (x : Fin 6 → ℝ)
    (hx : (CT755Cell30.leafB ⟨10, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell30.leafLo ⟨10, by decide⟩ i)
      (CT755Cell30.leafHi ⟨10, by decide⟩ i))
    (fun i => halfQ (CT755Cell30.leafLo ⟨10, by decide⟩ i)
      (CT755Cell30.leafHi ⟨10, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5615 (main, cell 30 pos 11): `deltaX > 0` on the leaf box. -/
theorem dxp_5615 (x : Fin 6 → ℝ)
    (hx : (CT755Cell30.leafB ⟨11, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell30.leafLo ⟨11, by decide⟩ i)
      (CT755Cell30.leafHi ⟨11, by decide⟩ i))
    (fun i => halfQ (CT755Cell30.leafLo ⟨11, by decide⟩ i)
      (CT755Cell30.leafHi ⟨11, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5616 (main, cell 30 pos 12): `deltaX > 0` on the leaf box. -/
theorem dxp_5616 (x : Fin 6 → ℝ)
    (hx : (CT755Cell30.leafB ⟨12, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell30.leafLo ⟨12, by decide⟩ i)
      (CT755Cell30.leafHi ⟨12, by decide⟩ i))
    (fun i => halfQ (CT755Cell30.leafLo ⟨12, by decide⟩ i)
      (CT755Cell30.leafHi ⟨12, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5617 (main, cell 30 pos 13): `deltaX > 0` on the leaf box. -/
theorem dxp_5617 (x : Fin 6 → ℝ)
    (hx : (CT755Cell30.leafB ⟨13, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell30.leafLo ⟨13, by decide⟩ i)
      (CT755Cell30.leafHi ⟨13, by decide⟩ i))
    (fun i => halfQ (CT755Cell30.leafLo ⟨13, by decide⟩ i)
      (CT755Cell30.leafHi ⟨13, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5618 (main, cell 30 pos 14): `deltaX > 0` on the leaf box. -/
theorem dxp_5618 (x : Fin 6 → ℝ)
    (hx : (CT755Cell30.leafB ⟨14, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell30.leafLo ⟨14, by decide⟩ i)
      (CT755Cell30.leafHi ⟨14, by decide⟩ i))
    (fun i => halfQ (CT755Cell30.leafLo ⟨14, by decide⟩ i)
      (CT755Cell30.leafHi ⟨14, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5619 (main, cell 30 pos 15): `deltaX > 0` on the leaf box. -/
theorem dxp_5619 (x : Fin 6 → ℝ)
    (hx : (CT755Cell30.leafB ⟨15, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell30.leafLo ⟨15, by decide⟩ i)
      (CT755Cell30.leafHi ⟨15, by decide⟩ i))
    (fun i => halfQ (CT755Cell30.leafLo ⟨15, by decide⟩ i)
      (CT755Cell30.leafHi ⟨15, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5620 (main, cell 30 pos 16): `deltaX > 0` on the leaf box. -/
theorem dxp_5620 (x : Fin 6 → ℝ)
    (hx : (CT755Cell30.leafB ⟨16, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell30.leafLo ⟨16, by decide⟩ i)
      (CT755Cell30.leafHi ⟨16, by decide⟩ i))
    (fun i => halfQ (CT755Cell30.leafLo ⟨16, by decide⟩ i)
      (CT755Cell30.leafHi ⟨16, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5621 (main, cell 30 pos 17): `deltaX > 0` on the leaf box. -/
theorem dxp_5621 (x : Fin 6 → ℝ)
    (hx : (CT755Cell30.leafB ⟨17, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell30.leafLo ⟨17, by decide⟩ i)
      (CT755Cell30.leafHi ⟨17, by decide⟩ i))
    (fun i => halfQ (CT755Cell30.leafLo ⟨17, by decide⟩ i)
      (CT755Cell30.leafHi ⟨17, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5622 (main, cell 30 pos 18): `deltaX > 0` on the leaf box. -/
theorem dxp_5622 (x : Fin 6 → ℝ)
    (hx : (CT755Cell30.leafB ⟨18, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell30.leafLo ⟨18, by decide⟩ i)
      (CT755Cell30.leafHi ⟨18, by decide⟩ i))
    (fun i => halfQ (CT755Cell30.leafLo ⟨18, by decide⟩ i)
      (CT755Cell30.leafHi ⟨18, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5623 (main, cell 30 pos 19): `deltaX > 0` on the leaf box. -/
theorem dxp_5623 (x : Fin 6 → ℝ)
    (hx : (CT755Cell30.leafB ⟨19, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell30.leafLo ⟨19, by decide⟩ i)
      (CT755Cell30.leafHi ⟨19, by decide⟩ i))
    (fun i => halfQ (CT755Cell30.leafLo ⟨19, by decide⟩ i)
      (CT755Cell30.leafHi ⟨19, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5624 (main, cell 30 pos 20): `deltaX > 0` on the leaf box. -/
theorem dxp_5624 (x : Fin 6 → ℝ)
    (hx : (CT755Cell30.leafB ⟨20, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell30.leafLo ⟨20, by decide⟩ i)
      (CT755Cell30.leafHi ⟨20, by decide⟩ i))
    (fun i => halfQ (CT755Cell30.leafLo ⟨20, by decide⟩ i)
      (CT755Cell30.leafHi ⟨20, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5625 (main, cell 30 pos 21): `deltaX > 0` on the leaf box. -/
theorem dxp_5625 (x : Fin 6 → ℝ)
    (hx : (CT755Cell30.leafB ⟨21, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell30.leafLo ⟨21, by decide⟩ i)
      (CT755Cell30.leafHi ⟨21, by decide⟩ i))
    (fun i => halfQ (CT755Cell30.leafLo ⟨21, by decide⟩ i)
      (CT755Cell30.leafHi ⟨21, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5626 (main, cell 30 pos 22): `deltaX > 0` on the leaf box. -/
theorem dxp_5626 (x : Fin 6 → ℝ)
    (hx : (CT755Cell30.leafB ⟨22, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell30.leafLo ⟨22, by decide⟩ i)
      (CT755Cell30.leafHi ⟨22, by decide⟩ i))
    (fun i => halfQ (CT755Cell30.leafLo ⟨22, by decide⟩ i)
      (CT755Cell30.leafHi ⟨22, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5627 (main, cell 30 pos 23): `deltaX > 0` on the leaf box. -/
theorem dxp_5627 (x : Fin 6 → ℝ)
    (hx : (CT755Cell30.leafB ⟨23, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell30.leafLo ⟨23, by decide⟩ i)
      (CT755Cell30.leafHi ⟨23, by decide⟩ i))
    (fun i => halfQ (CT755Cell30.leafLo ⟨23, by decide⟩ i)
      (CT755Cell30.leafHi ⟨23, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5628 (main, cell 30 pos 24): `deltaX > 0` on the leaf box. -/
theorem dxp_5628 (x : Fin 6 → ℝ)
    (hx : (CT755Cell30.leafB ⟨24, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell30.leafLo ⟨24, by decide⟩ i)
      (CT755Cell30.leafHi ⟨24, by decide⟩ i))
    (fun i => halfQ (CT755Cell30.leafLo ⟨24, by decide⟩ i)
      (CT755Cell30.leafHi ⟨24, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5629 (main, cell 30 pos 25): `deltaX > 0` on the leaf box. -/
theorem dxp_5629 (x : Fin 6 → ℝ)
    (hx : (CT755Cell30.leafB ⟨25, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell30.leafLo ⟨25, by decide⟩ i)
      (CT755Cell30.leafHi ⟨25, by decide⟩ i))
    (fun i => halfQ (CT755Cell30.leafLo ⟨25, by decide⟩ i)
      (CT755Cell30.leafHi ⟨25, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5630 (main, cell 30 pos 26): `deltaX > 0` on the leaf box. -/
theorem dxp_5630 (x : Fin 6 → ℝ)
    (hx : (CT755Cell30.leafB ⟨26, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell30.leafLo ⟨26, by decide⟩ i)
      (CT755Cell30.leafHi ⟨26, by decide⟩ i))
    (fun i => halfQ (CT755Cell30.leafLo ⟨26, by decide⟩ i)
      (CT755Cell30.leafHi ⟨26, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5631 (main, cell 30 pos 27): `deltaX > 0` on the leaf box. -/
theorem dxp_5631 (x : Fin 6 → ℝ)
    (hx : (CT755Cell30.leafB ⟨27, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell30.leafLo ⟨27, by decide⟩ i)
      (CT755Cell30.leafHi ⟨27, by decide⟩ i))
    (fun i => halfQ (CT755Cell30.leafLo ⟨27, by decide⟩ i)
      (CT755Cell30.leafHi ⟨27, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5632 (main, cell 30 pos 28): `deltaX > 0` on the leaf box. -/
theorem dxp_5632 (x : Fin 6 → ℝ)
    (hx : (CT755Cell30.leafB ⟨28, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell30.leafLo ⟨28, by decide⟩ i)
      (CT755Cell30.leafHi ⟨28, by decide⟩ i))
    (fun i => halfQ (CT755Cell30.leafLo ⟨28, by decide⟩ i)
      (CT755Cell30.leafHi ⟨28, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5633 (main, cell 30 pos 29): `deltaX > 0` on the leaf box. -/
theorem dxp_5633 (x : Fin 6 → ℝ)
    (hx : (CT755Cell30.leafB ⟨29, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell30.leafLo ⟨29, by decide⟩ i)
      (CT755Cell30.leafHi ⟨29, by decide⟩ i))
    (fun i => halfQ (CT755Cell30.leafLo ⟨29, by decide⟩ i)
      (CT755Cell30.leafHi ⟨29, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5634 (main, cell 30 pos 30): `deltaX > 0` on the leaf box. -/
theorem dxp_5634 (x : Fin 6 → ℝ)
    (hx : (CT755Cell30.leafB ⟨30, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell30.leafLo ⟨30, by decide⟩ i)
      (CT755Cell30.leafHi ⟨30, by decide⟩ i))
    (fun i => halfQ (CT755Cell30.leafLo ⟨30, by decide⟩ i)
      (CT755Cell30.leafHi ⟨30, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5635 (main, cell 30 pos 31): `deltaX > 0` on the leaf box. -/
theorem dxp_5635 (x : Fin 6 → ℝ)
    (hx : (CT755Cell30.leafB ⟨31, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell30.leafLo ⟨31, by decide⟩ i)
      (CT755Cell30.leafHi ⟨31, by decide⟩ i))
    (fun i => halfQ (CT755Cell30.leafLo ⟨31, by decide⟩ i)
      (CT755Cell30.leafHi ⟨31, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5636 (main, cell 30 pos 32): `deltaX > 0` on the leaf box. -/
theorem dxp_5636 (x : Fin 6 → ℝ)
    (hx : (CT755Cell30.leafB ⟨32, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell30.leafLo ⟨32, by decide⟩ i)
      (CT755Cell30.leafHi ⟨32, by decide⟩ i))
    (fun i => halfQ (CT755Cell30.leafLo ⟨32, by decide⟩ i)
      (CT755Cell30.leafHi ⟨32, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5637 (main, cell 30 pos 33): `deltaX > 0` on the leaf box. -/
theorem dxp_5637 (x : Fin 6 → ℝ)
    (hx : (CT755Cell30.leafB ⟨33, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell30.leafLo ⟨33, by decide⟩ i)
      (CT755Cell30.leafHi ⟨33, by decide⟩ i))
    (fun i => halfQ (CT755Cell30.leafLo ⟨33, by decide⟩ i)
      (CT755Cell30.leafHi ⟨33, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5638 (main, cell 30 pos 34): `deltaX > 0` on the leaf box. -/
theorem dxp_5638 (x : Fin 6 → ℝ)
    (hx : (CT755Cell30.leafB ⟨34, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell30.leafLo ⟨34, by decide⟩ i)
      (CT755Cell30.leafHi ⟨34, by decide⟩ i))
    (fun i => halfQ (CT755Cell30.leafLo ⟨34, by decide⟩ i)
      (CT755Cell30.leafHi ⟨34, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5639 (main, cell 30 pos 35): `deltaX > 0` on the leaf box. -/
theorem dxp_5639 (x : Fin 6 → ℝ)
    (hx : (CT755Cell30.leafB ⟨35, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell30.leafLo ⟨35, by decide⟩ i)
      (CT755Cell30.leafHi ⟨35, by decide⟩ i))
    (fun i => halfQ (CT755Cell30.leafLo ⟨35, by decide⟩ i)
      (CT755Cell30.leafHi ⟨35, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5640 (main, cell 30 pos 36): `deltaX > 0` on the leaf box. -/
theorem dxp_5640 (x : Fin 6 → ℝ)
    (hx : (CT755Cell30.leafB ⟨36, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell30.leafLo ⟨36, by decide⟩ i)
      (CT755Cell30.leafHi ⟨36, by decide⟩ i))
    (fun i => halfQ (CT755Cell30.leafLo ⟨36, by decide⟩ i)
      (CT755Cell30.leafHi ⟨36, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5641 (main, cell 30 pos 37): `deltaX > 0` on the leaf box. -/
theorem dxp_5641 (x : Fin 6 → ℝ)
    (hx : (CT755Cell30.leafB ⟨37, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell30.leafLo ⟨37, by decide⟩ i)
      (CT755Cell30.leafHi ⟨37, by decide⟩ i))
    (fun i => halfQ (CT755Cell30.leafLo ⟨37, by decide⟩ i)
      (CT755Cell30.leafHi ⟨37, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5642 (main, cell 30 pos 38): `deltaX > 0` on the leaf box. -/
theorem dxp_5642 (x : Fin 6 → ℝ)
    (hx : (CT755Cell30.leafB ⟨38, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell30.leafLo ⟨38, by decide⟩ i)
      (CT755Cell30.leafHi ⟨38, by decide⟩ i))
    (fun i => halfQ (CT755Cell30.leafLo ⟨38, by decide⟩ i)
      (CT755Cell30.leafHi ⟨38, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5643 (main, cell 30 pos 39): `deltaX > 0` on the leaf box. -/
theorem dxp_5643 (x : Fin 6 → ℝ)
    (hx : (CT755Cell30.leafB ⟨39, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell30.leafLo ⟨39, by decide⟩ i)
      (CT755Cell30.leafHi ⟨39, by decide⟩ i))
    (fun i => halfQ (CT755Cell30.leafLo ⟨39, by decide⟩ i)
      (CT755Cell30.leafHi ⟨39, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5644 (main, cell 30 pos 40): `deltaX > 0` on the leaf box. -/
theorem dxp_5644 (x : Fin 6 → ℝ)
    (hx : (CT755Cell30.leafB ⟨40, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell30.leafLo ⟨40, by decide⟩ i)
      (CT755Cell30.leafHi ⟨40, by decide⟩ i))
    (fun i => halfQ (CT755Cell30.leafLo ⟨40, by decide⟩ i)
      (CT755Cell30.leafHi ⟨40, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5645 (main, cell 30 pos 41): `deltaX > 0` on the leaf box. -/
theorem dxp_5645 (x : Fin 6 → ℝ)
    (hx : (CT755Cell30.leafB ⟨41, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell30.leafLo ⟨41, by decide⟩ i)
      (CT755Cell30.leafHi ⟨41, by decide⟩ i))
    (fun i => halfQ (CT755Cell30.leafLo ⟨41, by decide⟩ i)
      (CT755Cell30.leafHi ⟨41, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5646 (main, cell 30 pos 42): `deltaX > 0` on the leaf box. -/
theorem dxp_5646 (x : Fin 6 → ℝ)
    (hx : (CT755Cell30.leafB ⟨42, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell30.leafLo ⟨42, by decide⟩ i)
      (CT755Cell30.leafHi ⟨42, by decide⟩ i))
    (fun i => halfQ (CT755Cell30.leafLo ⟨42, by decide⟩ i)
      (CT755Cell30.leafHi ⟨42, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5647 (main, cell 30 pos 43): `deltaX > 0` on the leaf box. -/
theorem dxp_5647 (x : Fin 6 → ℝ)
    (hx : (CT755Cell30.leafB ⟨43, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell30.leafLo ⟨43, by decide⟩ i)
      (CT755Cell30.leafHi ⟨43, by decide⟩ i))
    (fun i => halfQ (CT755Cell30.leafLo ⟨43, by decide⟩ i)
      (CT755Cell30.leafHi ⟨43, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5648 (main, cell 30 pos 44): `deltaX > 0` on the leaf box. -/
theorem dxp_5648 (x : Fin 6 → ℝ)
    (hx : (CT755Cell30.leafB ⟨44, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell30.leafLo ⟨44, by decide⟩ i)
      (CT755Cell30.leafHi ⟨44, by decide⟩ i))
    (fun i => halfQ (CT755Cell30.leafLo ⟨44, by decide⟩ i)
      (CT755Cell30.leafHi ⟨44, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5649 (main, cell 30 pos 45): `deltaX > 0` on the leaf box. -/
theorem dxp_5649 (x : Fin 6 → ℝ)
    (hx : (CT755Cell30.leafB ⟨45, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell30.leafLo ⟨45, by decide⟩ i)
      (CT755Cell30.leafHi ⟨45, by decide⟩ i))
    (fun i => halfQ (CT755Cell30.leafLo ⟨45, by decide⟩ i)
      (CT755Cell30.leafHi ⟨45, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5650 (main, cell 30 pos 46): `deltaX > 0` on the leaf box. -/
theorem dxp_5650 (x : Fin 6 → ℝ)
    (hx : (CT755Cell30.leafB ⟨46, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell30.leafLo ⟨46, by decide⟩ i)
      (CT755Cell30.leafHi ⟨46, by decide⟩ i))
    (fun i => halfQ (CT755Cell30.leafLo ⟨46, by decide⟩ i)
      (CT755Cell30.leafHi ⟨46, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- The cell leaves as one dispatch. -/
theorem all_leaves (j : Fin 47) : ∀ x : Fin 6 → ℝ,
    (CT755Cell30.leafB j).mem x → SB755.P x := by
  intro x hx
  fin_cases j
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell30.leafLo ⟨0, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨0, by decide⟩ i)
        (hx i).1)
      (dxp_5604 x hx)
      (P2LmainB110.L5604.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell30.leafLo ⟨1, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨1, by decide⟩ i)
        (hx i).1)
      (dxp_5605 x hx)
      (P2LmainB110.L5605.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell30.leafLo ⟨2, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨2, by decide⟩ i)
        (hx i).1)
      (dxp_5606 x hx)
      (P2LmainB110.L5606.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell30.leafLo ⟨3, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨3, by decide⟩ i)
        (hx i).1)
      (dxp_5607 x hx)
      (P2LmainB110.L5607.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell30.leafLo ⟨4, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨4, by decide⟩ i)
        (hx i).1)
      (dxp_5608 x hx)
      (P2LmainB110.L5608.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell30.leafLo ⟨5, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨5, by decide⟩ i)
        (hx i).1)
      (dxp_5609 x hx)
      (P2LmainB110.L5609.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell30.leafLo ⟨6, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨6, by decide⟩ i)
        (hx i).1)
      (dxp_5610 x hx)
      (P2LmainB110.L5610.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell30.leafLo ⟨7, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨7, by decide⟩ i)
        (hx i).1)
      (dxp_5611 x hx)
      (P2LmainB110.L5611.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell30.leafLo ⟨8, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨8, by decide⟩ i)
        (hx i).1)
      (dxp_5612 x hx)
      (P2LmainB110.L5612.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell30.leafLo ⟨9, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨9, by decide⟩ i)
        (hx i).1)
      (dxp_5613 x hx)
      (P2LmainB110.L5613.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell30.leafLo ⟨10, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨10, by decide⟩ i)
        (hx i).1)
      (dxp_5614 x hx)
      (P2LmainB111.L5614.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell30.leafLo ⟨11, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨11, by decide⟩ i)
        (hx i).1)
      (dxp_5615 x hx)
      (P2LmainB111.L5615.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell30.leafLo ⟨12, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨12, by decide⟩ i)
        (hx i).1)
      (dxp_5616 x hx)
      (P2LmainB111.L5616.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell30.leafLo ⟨13, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨13, by decide⟩ i)
        (hx i).1)
      (dxp_5617 x hx)
      (P2LmainB111.L5617.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell30.leafLo ⟨14, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨14, by decide⟩ i)
        (hx i).1)
      (dxp_5618 x hx)
      (P2LmainB111.L5618.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell30.leafLo ⟨15, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨15, by decide⟩ i)
        (hx i).1)
      (dxp_5619 x hx)
      (P2LmainB111.L5619.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell30.leafLo ⟨16, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨16, by decide⟩ i)
        (hx i).1)
      (dxp_5620 x hx)
      (P2LmainB111.L5620.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell30.leafLo ⟨17, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨17, by decide⟩ i)
        (hx i).1)
      (dxp_5621 x hx)
      (P2LmainB111.L5621.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell30.leafLo ⟨18, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨18, by decide⟩ i)
        (hx i).1)
      (dxp_5622 x hx)
      (P2LmainB111.L5622.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell30.leafLo ⟨19, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨19, by decide⟩ i)
        (hx i).1)
      (dxp_5623 x hx)
      (P2LmainB111.L5623.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell30.leafLo ⟨20, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨20, by decide⟩ i)
        (hx i).1)
      (dxp_5624 x hx)
      (P2LmainB111.L5624.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell30.leafLo ⟨21, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨21, by decide⟩ i)
        (hx i).1)
      (dxp_5625 x hx)
      (P2LmainB111.L5625.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell30.leafLo ⟨22, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨22, by decide⟩ i)
        (hx i).1)
      (dxp_5626 x hx)
      (P2LmainB111.L5626.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell30.leafLo ⟨23, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨23, by decide⟩ i)
        (hx i).1)
      (dxp_5627 x hx)
      (P2LmainB111.L5627.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell30.leafLo ⟨24, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨24, by decide⟩ i)
        (hx i).1)
      (dxp_5628 x hx)
      (P2LmainB111.L5628.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell30.leafLo ⟨25, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨25, by decide⟩ i)
        (hx i).1)
      (dxp_5629 x hx)
      (P2LmainB111.L5629.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell30.leafLo ⟨26, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨26, by decide⟩ i)
        (hx i).1)
      (dxp_5630 x hx)
      (P2LmainB111.L5630.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell30.leafLo ⟨27, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨27, by decide⟩ i)
        (hx i).1)
      (dxp_5631 x hx)
      (P2LmainB111.L5631.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell30.leafLo ⟨28, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨28, by decide⟩ i)
        (hx i).1)
      (dxp_5632 x hx)
      (P2LmainB111.L5632.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell30.leafLo ⟨29, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨29, by decide⟩ i)
        (hx i).1)
      (dxp_5633 x hx)
      (P2LmainB111.L5633.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell30.leafLo ⟨30, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨30, by decide⟩ i)
        (hx i).1)
      (dxp_5634 x hx)
      (P2LmainB111.L5634.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell30.leafLo ⟨31, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨31, by decide⟩ i)
        (hx i).1)
      (dxp_5635 x hx)
      (P2LmainB111.L5635.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell30.leafLo ⟨32, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨32, by decide⟩ i)
        (hx i).1)
      (dxp_5636 x hx)
      (P2LmainB111.L5636.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell30.leafLo ⟨33, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨33, by decide⟩ i)
        (hx i).1)
      (dxp_5637 x hx)
      (P2LmainB111.L5637.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell30.leafLo ⟨34, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨34, by decide⟩ i)
        (hx i).1)
      (dxp_5638 x hx)
      (P2LmainB111.L5638.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell30.leafLo ⟨35, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨35, by decide⟩ i)
        (hx i).1)
      (dxp_5639 x hx)
      (P2LmainB112.L5639.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell30.leafLo ⟨36, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨36, by decide⟩ i)
        (hx i).1)
      (dxp_5640 x hx)
      (P2LmainB112.L5640.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell30.leafLo ⟨37, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨37, by decide⟩ i)
        (hx i).1)
      (dxp_5641 x hx)
      (P2LmainB112.L5641.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell30.leafLo ⟨38, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨38, by decide⟩ i)
        (hx i).1)
      (dxp_5642 x hx)
      (P2LmainB112.L5642.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell30.leafLo ⟨39, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨39, by decide⟩ i)
        (hx i).1)
      (dxp_5643 x hx)
      (P2LmainB112.L5643.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell30.leafLo ⟨40, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨40, by decide⟩ i)
        (hx i).1)
      (dxp_5644 x hx)
      (P2LmainB112.L5644.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell30.leafLo ⟨41, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨41, by decide⟩ i)
        (hx i).1)
      (dxp_5645 x hx)
      (P2LmainB112.L5645.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell30.leafLo ⟨42, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨42, by decide⟩ i)
        (hx i).1)
      (dxp_5646 x hx)
      (P2LmainB112.L5646.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell30.leafLo ⟨43, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨43, by decide⟩ i)
        (hx i).1)
      (dxp_5647 x hx)
      (P2LmainB112.L5647.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell30.leafLo ⟨44, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨44, by decide⟩ i)
        (hx i).1)
      (dxp_5648 x hx)
      (P2LmainB112.L5648.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell30.leafLo ⟨45, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨45, by decide⟩ i)
        (hx i).1)
      (dxp_5649 x hx)
      (P2LmainB112.L5649.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell30.leafLo ⟨46, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨46, by decide⟩ i)
        (hx i).1)
      (dxp_5650 x hx)
      (P2LmainB112.L5650.target_pos x hx)

/-- **Cell cover**: the whole cell box satisfies the cover predicate. -/
theorem cell_cover (x : Fin 6 → ℝ) (hx : (SB755.cellBox 30).mem x) :
    SB755.P x :=
  CT755Cell30.coverTree_covers (fun j => all_leaves j) x hx

end

#print axioms cell_cover

end RT755Cell30
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
