/-
P2RT21 — lane `t11-222-land-w1` (2026-12-06).

Cell 21: 71 leaves (main:65, c126:1, s45:2, s56:3).
Per-leaf disjunct dispatch + the cell cover through `CT755Cell21.coverTree`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.DeltaXTaylor
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Disj
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc126B2
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB67
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB68
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB69
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Ls45B1
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Ls56B2

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot755
namespace RT755Cell21

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero toQ_lt toQ_dZero)

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section

/-- Every cell leaf box has a strictly positive lower corner. -/
theorem leafLo_pos (j : Fin 71) (i : Fin 6) :
    (0 : ℚ) < ((CT755Cell21.leafLo j i).toQ) := by
  have h : (dZero.lt (CT755Cell21.leafLo j i)) = true := by
    revert j i
    decide +kernel
  have h2 := (toQ_lt dZero (CT755Cell21.leafLo j i)).mp h
  rwa [toQ_dZero] at h2

/-- Leaf 3652 (main, cell 21 pos 0): `deltaX > 0` on the leaf box. -/
theorem dxp_3652 (x : Fin 6 → ℝ)
    (hx : (CT755Cell21.leafB ⟨0, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell21.leafLo ⟨0, by decide⟩ i)
      (CT755Cell21.leafHi ⟨0, by decide⟩ i))
    (fun i => halfQ (CT755Cell21.leafLo ⟨0, by decide⟩ i)
      (CT755Cell21.leafHi ⟨0, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3653 (main, cell 21 pos 1): `deltaX > 0` on the leaf box. -/
theorem dxp_3653 (x : Fin 6 → ℝ)
    (hx : (CT755Cell21.leafB ⟨1, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell21.leafLo ⟨1, by decide⟩ i)
      (CT755Cell21.leafHi ⟨1, by decide⟩ i))
    (fun i => halfQ (CT755Cell21.leafLo ⟨1, by decide⟩ i)
      (CT755Cell21.leafHi ⟨1, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3654 (main, cell 21 pos 2): `deltaX > 0` on the leaf box. -/
theorem dxp_3654 (x : Fin 6 → ℝ)
    (hx : (CT755Cell21.leafB ⟨2, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell21.leafLo ⟨2, by decide⟩ i)
      (CT755Cell21.leafHi ⟨2, by decide⟩ i))
    (fun i => halfQ (CT755Cell21.leafLo ⟨2, by decide⟩ i)
      (CT755Cell21.leafHi ⟨2, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3655 (main, cell 21 pos 3): `deltaX > 0` on the leaf box. -/
theorem dxp_3655 (x : Fin 6 → ℝ)
    (hx : (CT755Cell21.leafB ⟨3, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell21.leafLo ⟨3, by decide⟩ i)
      (CT755Cell21.leafHi ⟨3, by decide⟩ i))
    (fun i => halfQ (CT755Cell21.leafLo ⟨3, by decide⟩ i)
      (CT755Cell21.leafHi ⟨3, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3656 (main, cell 21 pos 4): `deltaX > 0` on the leaf box. -/
theorem dxp_3656 (x : Fin 6 → ℝ)
    (hx : (CT755Cell21.leafB ⟨4, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell21.leafLo ⟨4, by decide⟩ i)
      (CT755Cell21.leafHi ⟨4, by decide⟩ i))
    (fun i => halfQ (CT755Cell21.leafLo ⟨4, by decide⟩ i)
      (CT755Cell21.leafHi ⟨4, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3657 (main, cell 21 pos 5): `deltaX > 0` on the leaf box. -/
theorem dxp_3657 (x : Fin 6 → ℝ)
    (hx : (CT755Cell21.leafB ⟨5, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell21.leafLo ⟨5, by decide⟩ i)
      (CT755Cell21.leafHi ⟨5, by decide⟩ i))
    (fun i => halfQ (CT755Cell21.leafLo ⟨5, by decide⟩ i)
      (CT755Cell21.leafHi ⟨5, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3658 (main, cell 21 pos 6): `deltaX > 0` on the leaf box. -/
theorem dxp_3658 (x : Fin 6 → ℝ)
    (hx : (CT755Cell21.leafB ⟨6, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell21.leafLo ⟨6, by decide⟩ i)
      (CT755Cell21.leafHi ⟨6, by decide⟩ i))
    (fun i => halfQ (CT755Cell21.leafLo ⟨6, by decide⟩ i)
      (CT755Cell21.leafHi ⟨6, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3659 (main, cell 21 pos 7): `deltaX > 0` on the leaf box. -/
theorem dxp_3659 (x : Fin 6 → ℝ)
    (hx : (CT755Cell21.leafB ⟨7, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell21.leafLo ⟨7, by decide⟩ i)
      (CT755Cell21.leafHi ⟨7, by decide⟩ i))
    (fun i => halfQ (CT755Cell21.leafLo ⟨7, by decide⟩ i)
      (CT755Cell21.leafHi ⟨7, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3660 (main, cell 21 pos 8): `deltaX > 0` on the leaf box. -/
theorem dxp_3660 (x : Fin 6 → ℝ)
    (hx : (CT755Cell21.leafB ⟨8, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell21.leafLo ⟨8, by decide⟩ i)
      (CT755Cell21.leafHi ⟨8, by decide⟩ i))
    (fun i => halfQ (CT755Cell21.leafLo ⟨8, by decide⟩ i)
      (CT755Cell21.leafHi ⟨8, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3661 (main, cell 21 pos 9): `deltaX > 0` on the leaf box. -/
theorem dxp_3661 (x : Fin 6 → ℝ)
    (hx : (CT755Cell21.leafB ⟨9, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell21.leafLo ⟨9, by decide⟩ i)
      (CT755Cell21.leafHi ⟨9, by decide⟩ i))
    (fun i => halfQ (CT755Cell21.leafLo ⟨9, by decide⟩ i)
      (CT755Cell21.leafHi ⟨9, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3662 (main, cell 21 pos 10): `deltaX > 0` on the leaf box. -/
theorem dxp_3662 (x : Fin 6 → ℝ)
    (hx : (CT755Cell21.leafB ⟨10, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell21.leafLo ⟨10, by decide⟩ i)
      (CT755Cell21.leafHi ⟨10, by decide⟩ i))
    (fun i => halfQ (CT755Cell21.leafLo ⟨10, by decide⟩ i)
      (CT755Cell21.leafHi ⟨10, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3663 (main, cell 21 pos 11): `deltaX > 0` on the leaf box. -/
theorem dxp_3663 (x : Fin 6 → ℝ)
    (hx : (CT755Cell21.leafB ⟨11, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell21.leafLo ⟨11, by decide⟩ i)
      (CT755Cell21.leafHi ⟨11, by decide⟩ i))
    (fun i => halfQ (CT755Cell21.leafLo ⟨11, by decide⟩ i)
      (CT755Cell21.leafHi ⟨11, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3664 (main, cell 21 pos 12): `deltaX > 0` on the leaf box. -/
theorem dxp_3664 (x : Fin 6 → ℝ)
    (hx : (CT755Cell21.leafB ⟨12, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell21.leafLo ⟨12, by decide⟩ i)
      (CT755Cell21.leafHi ⟨12, by decide⟩ i))
    (fun i => halfQ (CT755Cell21.leafLo ⟨12, by decide⟩ i)
      (CT755Cell21.leafHi ⟨12, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3665 (main, cell 21 pos 13): `deltaX > 0` on the leaf box. -/
theorem dxp_3665 (x : Fin 6 → ℝ)
    (hx : (CT755Cell21.leafB ⟨13, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell21.leafLo ⟨13, by decide⟩ i)
      (CT755Cell21.leafHi ⟨13, by decide⟩ i))
    (fun i => halfQ (CT755Cell21.leafLo ⟨13, by decide⟩ i)
      (CT755Cell21.leafHi ⟨13, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3666 (main, cell 21 pos 14): `deltaX > 0` on the leaf box. -/
theorem dxp_3666 (x : Fin 6 → ℝ)
    (hx : (CT755Cell21.leafB ⟨14, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell21.leafLo ⟨14, by decide⟩ i)
      (CT755Cell21.leafHi ⟨14, by decide⟩ i))
    (fun i => halfQ (CT755Cell21.leafLo ⟨14, by decide⟩ i)
      (CT755Cell21.leafHi ⟨14, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3667 (main, cell 21 pos 15): `deltaX > 0` on the leaf box. -/
theorem dxp_3667 (x : Fin 6 → ℝ)
    (hx : (CT755Cell21.leafB ⟨15, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell21.leafLo ⟨15, by decide⟩ i)
      (CT755Cell21.leafHi ⟨15, by decide⟩ i))
    (fun i => halfQ (CT755Cell21.leafLo ⟨15, by decide⟩ i)
      (CT755Cell21.leafHi ⟨15, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3668 (main, cell 21 pos 16): `deltaX > 0` on the leaf box. -/
theorem dxp_3668 (x : Fin 6 → ℝ)
    (hx : (CT755Cell21.leafB ⟨16, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell21.leafLo ⟨16, by decide⟩ i)
      (CT755Cell21.leafHi ⟨16, by decide⟩ i))
    (fun i => halfQ (CT755Cell21.leafLo ⟨16, by decide⟩ i)
      (CT755Cell21.leafHi ⟨16, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3669 (main, cell 21 pos 17): `deltaX > 0` on the leaf box. -/
theorem dxp_3669 (x : Fin 6 → ℝ)
    (hx : (CT755Cell21.leafB ⟨17, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell21.leafLo ⟨17, by decide⟩ i)
      (CT755Cell21.leafHi ⟨17, by decide⟩ i))
    (fun i => halfQ (CT755Cell21.leafLo ⟨17, by decide⟩ i)
      (CT755Cell21.leafHi ⟨17, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3670 (main, cell 21 pos 18): `deltaX > 0` on the leaf box. -/
theorem dxp_3670 (x : Fin 6 → ℝ)
    (hx : (CT755Cell21.leafB ⟨18, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell21.leafLo ⟨18, by decide⟩ i)
      (CT755Cell21.leafHi ⟨18, by decide⟩ i))
    (fun i => halfQ (CT755Cell21.leafLo ⟨18, by decide⟩ i)
      (CT755Cell21.leafHi ⟨18, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3671 (main, cell 21 pos 19): `deltaX > 0` on the leaf box. -/
theorem dxp_3671 (x : Fin 6 → ℝ)
    (hx : (CT755Cell21.leafB ⟨19, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell21.leafLo ⟨19, by decide⟩ i)
      (CT755Cell21.leafHi ⟨19, by decide⟩ i))
    (fun i => halfQ (CT755Cell21.leafLo ⟨19, by decide⟩ i)
      (CT755Cell21.leafHi ⟨19, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3672 (main, cell 21 pos 20): `deltaX > 0` on the leaf box. -/
theorem dxp_3672 (x : Fin 6 → ℝ)
    (hx : (CT755Cell21.leafB ⟨20, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell21.leafLo ⟨20, by decide⟩ i)
      (CT755Cell21.leafHi ⟨20, by decide⟩ i))
    (fun i => halfQ (CT755Cell21.leafLo ⟨20, by decide⟩ i)
      (CT755Cell21.leafHi ⟨20, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3673 (main, cell 21 pos 21): `deltaX > 0` on the leaf box. -/
theorem dxp_3673 (x : Fin 6 → ℝ)
    (hx : (CT755Cell21.leafB ⟨21, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell21.leafLo ⟨21, by decide⟩ i)
      (CT755Cell21.leafHi ⟨21, by decide⟩ i))
    (fun i => halfQ (CT755Cell21.leafLo ⟨21, by decide⟩ i)
      (CT755Cell21.leafHi ⟨21, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3674 (main, cell 21 pos 22): `deltaX > 0` on the leaf box. -/
theorem dxp_3674 (x : Fin 6 → ℝ)
    (hx : (CT755Cell21.leafB ⟨22, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell21.leafLo ⟨22, by decide⟩ i)
      (CT755Cell21.leafHi ⟨22, by decide⟩ i))
    (fun i => halfQ (CT755Cell21.leafLo ⟨22, by decide⟩ i)
      (CT755Cell21.leafHi ⟨22, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3675 (main, cell 21 pos 23): `deltaX > 0` on the leaf box. -/
theorem dxp_3675 (x : Fin 6 → ℝ)
    (hx : (CT755Cell21.leafB ⟨23, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell21.leafLo ⟨23, by decide⟩ i)
      (CT755Cell21.leafHi ⟨23, by decide⟩ i))
    (fun i => halfQ (CT755Cell21.leafLo ⟨23, by decide⟩ i)
      (CT755Cell21.leafHi ⟨23, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3676 (main, cell 21 pos 24): `deltaX > 0` on the leaf box. -/
theorem dxp_3676 (x : Fin 6 → ℝ)
    (hx : (CT755Cell21.leafB ⟨24, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell21.leafLo ⟨24, by decide⟩ i)
      (CT755Cell21.leafHi ⟨24, by decide⟩ i))
    (fun i => halfQ (CT755Cell21.leafLo ⟨24, by decide⟩ i)
      (CT755Cell21.leafHi ⟨24, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3677 (main, cell 21 pos 25): `deltaX > 0` on the leaf box. -/
theorem dxp_3677 (x : Fin 6 → ℝ)
    (hx : (CT755Cell21.leafB ⟨25, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell21.leafLo ⟨25, by decide⟩ i)
      (CT755Cell21.leafHi ⟨25, by decide⟩ i))
    (fun i => halfQ (CT755Cell21.leafLo ⟨25, by decide⟩ i)
      (CT755Cell21.leafHi ⟨25, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3678 (main, cell 21 pos 26): `deltaX > 0` on the leaf box. -/
theorem dxp_3678 (x : Fin 6 → ℝ)
    (hx : (CT755Cell21.leafB ⟨26, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell21.leafLo ⟨26, by decide⟩ i)
      (CT755Cell21.leafHi ⟨26, by decide⟩ i))
    (fun i => halfQ (CT755Cell21.leafLo ⟨26, by decide⟩ i)
      (CT755Cell21.leafHi ⟨26, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3679 (main, cell 21 pos 27): `deltaX > 0` on the leaf box. -/
theorem dxp_3679 (x : Fin 6 → ℝ)
    (hx : (CT755Cell21.leafB ⟨27, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell21.leafLo ⟨27, by decide⟩ i)
      (CT755Cell21.leafHi ⟨27, by decide⟩ i))
    (fun i => halfQ (CT755Cell21.leafLo ⟨27, by decide⟩ i)
      (CT755Cell21.leafHi ⟨27, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3680 (main, cell 21 pos 28): `deltaX > 0` on the leaf box. -/
theorem dxp_3680 (x : Fin 6 → ℝ)
    (hx : (CT755Cell21.leafB ⟨28, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell21.leafLo ⟨28, by decide⟩ i)
      (CT755Cell21.leafHi ⟨28, by decide⟩ i))
    (fun i => halfQ (CT755Cell21.leafLo ⟨28, by decide⟩ i)
      (CT755Cell21.leafHi ⟨28, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3681 (main, cell 21 pos 29): `deltaX > 0` on the leaf box. -/
theorem dxp_3681 (x : Fin 6 → ℝ)
    (hx : (CT755Cell21.leafB ⟨29, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell21.leafLo ⟨29, by decide⟩ i)
      (CT755Cell21.leafHi ⟨29, by decide⟩ i))
    (fun i => halfQ (CT755Cell21.leafLo ⟨29, by decide⟩ i)
      (CT755Cell21.leafHi ⟨29, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3682 (main, cell 21 pos 30): `deltaX > 0` on the leaf box. -/
theorem dxp_3682 (x : Fin 6 → ℝ)
    (hx : (CT755Cell21.leafB ⟨30, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell21.leafLo ⟨30, by decide⟩ i)
      (CT755Cell21.leafHi ⟨30, by decide⟩ i))
    (fun i => halfQ (CT755Cell21.leafLo ⟨30, by decide⟩ i)
      (CT755Cell21.leafHi ⟨30, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3684 (main, cell 21 pos 32): `deltaX > 0` on the leaf box. -/
theorem dxp_3684 (x : Fin 6 → ℝ)
    (hx : (CT755Cell21.leafB ⟨32, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell21.leafLo ⟨32, by decide⟩ i)
      (CT755Cell21.leafHi ⟨32, by decide⟩ i))
    (fun i => halfQ (CT755Cell21.leafLo ⟨32, by decide⟩ i)
      (CT755Cell21.leafHi ⟨32, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3685 (main, cell 21 pos 33): `deltaX > 0` on the leaf box. -/
theorem dxp_3685 (x : Fin 6 → ℝ)
    (hx : (CT755Cell21.leafB ⟨33, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell21.leafLo ⟨33, by decide⟩ i)
      (CT755Cell21.leafHi ⟨33, by decide⟩ i))
    (fun i => halfQ (CT755Cell21.leafLo ⟨33, by decide⟩ i)
      (CT755Cell21.leafHi ⟨33, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3686 (main, cell 21 pos 34): `deltaX > 0` on the leaf box. -/
theorem dxp_3686 (x : Fin 6 → ℝ)
    (hx : (CT755Cell21.leafB ⟨34, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell21.leafLo ⟨34, by decide⟩ i)
      (CT755Cell21.leafHi ⟨34, by decide⟩ i))
    (fun i => halfQ (CT755Cell21.leafLo ⟨34, by decide⟩ i)
      (CT755Cell21.leafHi ⟨34, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3687 (main, cell 21 pos 35): `deltaX > 0` on the leaf box. -/
theorem dxp_3687 (x : Fin 6 → ℝ)
    (hx : (CT755Cell21.leafB ⟨35, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell21.leafLo ⟨35, by decide⟩ i)
      (CT755Cell21.leafHi ⟨35, by decide⟩ i))
    (fun i => halfQ (CT755Cell21.leafLo ⟨35, by decide⟩ i)
      (CT755Cell21.leafHi ⟨35, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3688 (main, cell 21 pos 36): `deltaX > 0` on the leaf box. -/
theorem dxp_3688 (x : Fin 6 → ℝ)
    (hx : (CT755Cell21.leafB ⟨36, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell21.leafLo ⟨36, by decide⟩ i)
      (CT755Cell21.leafHi ⟨36, by decide⟩ i))
    (fun i => halfQ (CT755Cell21.leafLo ⟨36, by decide⟩ i)
      (CT755Cell21.leafHi ⟨36, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3689 (main, cell 21 pos 37): `deltaX > 0` on the leaf box. -/
theorem dxp_3689 (x : Fin 6 → ℝ)
    (hx : (CT755Cell21.leafB ⟨37, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell21.leafLo ⟨37, by decide⟩ i)
      (CT755Cell21.leafHi ⟨37, by decide⟩ i))
    (fun i => halfQ (CT755Cell21.leafLo ⟨37, by decide⟩ i)
      (CT755Cell21.leafHi ⟨37, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3691 (main, cell 21 pos 39): `deltaX > 0` on the leaf box. -/
theorem dxp_3691 (x : Fin 6 → ℝ)
    (hx : (CT755Cell21.leafB ⟨39, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell21.leafLo ⟨39, by decide⟩ i)
      (CT755Cell21.leafHi ⟨39, by decide⟩ i))
    (fun i => halfQ (CT755Cell21.leafLo ⟨39, by decide⟩ i)
      (CT755Cell21.leafHi ⟨39, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3693 (main, cell 21 pos 41): `deltaX > 0` on the leaf box. -/
theorem dxp_3693 (x : Fin 6 → ℝ)
    (hx : (CT755Cell21.leafB ⟨41, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell21.leafLo ⟨41, by decide⟩ i)
      (CT755Cell21.leafHi ⟨41, by decide⟩ i))
    (fun i => halfQ (CT755Cell21.leafLo ⟨41, by decide⟩ i)
      (CT755Cell21.leafHi ⟨41, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3695 (main, cell 21 pos 43): `deltaX > 0` on the leaf box. -/
theorem dxp_3695 (x : Fin 6 → ℝ)
    (hx : (CT755Cell21.leafB ⟨43, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell21.leafLo ⟨43, by decide⟩ i)
      (CT755Cell21.leafHi ⟨43, by decide⟩ i))
    (fun i => halfQ (CT755Cell21.leafLo ⟨43, by decide⟩ i)
      (CT755Cell21.leafHi ⟨43, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3696 (main, cell 21 pos 44): `deltaX > 0` on the leaf box. -/
theorem dxp_3696 (x : Fin 6 → ℝ)
    (hx : (CT755Cell21.leafB ⟨44, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell21.leafLo ⟨44, by decide⟩ i)
      (CT755Cell21.leafHi ⟨44, by decide⟩ i))
    (fun i => halfQ (CT755Cell21.leafLo ⟨44, by decide⟩ i)
      (CT755Cell21.leafHi ⟨44, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3697 (main, cell 21 pos 45): `deltaX > 0` on the leaf box. -/
theorem dxp_3697 (x : Fin 6 → ℝ)
    (hx : (CT755Cell21.leafB ⟨45, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell21.leafLo ⟨45, by decide⟩ i)
      (CT755Cell21.leafHi ⟨45, by decide⟩ i))
    (fun i => halfQ (CT755Cell21.leafLo ⟨45, by decide⟩ i)
      (CT755Cell21.leafHi ⟨45, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3698 (main, cell 21 pos 46): `deltaX > 0` on the leaf box. -/
theorem dxp_3698 (x : Fin 6 → ℝ)
    (hx : (CT755Cell21.leafB ⟨46, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell21.leafLo ⟨46, by decide⟩ i)
      (CT755Cell21.leafHi ⟨46, by decide⟩ i))
    (fun i => halfQ (CT755Cell21.leafLo ⟨46, by decide⟩ i)
      (CT755Cell21.leafHi ⟨46, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3699 (main, cell 21 pos 47): `deltaX > 0` on the leaf box. -/
theorem dxp_3699 (x : Fin 6 → ℝ)
    (hx : (CT755Cell21.leafB ⟨47, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell21.leafLo ⟨47, by decide⟩ i)
      (CT755Cell21.leafHi ⟨47, by decide⟩ i))
    (fun i => halfQ (CT755Cell21.leafLo ⟨47, by decide⟩ i)
      (CT755Cell21.leafHi ⟨47, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3700 (main, cell 21 pos 48): `deltaX > 0` on the leaf box. -/
theorem dxp_3700 (x : Fin 6 → ℝ)
    (hx : (CT755Cell21.leafB ⟨48, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell21.leafLo ⟨48, by decide⟩ i)
      (CT755Cell21.leafHi ⟨48, by decide⟩ i))
    (fun i => halfQ (CT755Cell21.leafLo ⟨48, by decide⟩ i)
      (CT755Cell21.leafHi ⟨48, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3701 (main, cell 21 pos 49): `deltaX > 0` on the leaf box. -/
theorem dxp_3701 (x : Fin 6 → ℝ)
    (hx : (CT755Cell21.leafB ⟨49, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell21.leafLo ⟨49, by decide⟩ i)
      (CT755Cell21.leafHi ⟨49, by decide⟩ i))
    (fun i => halfQ (CT755Cell21.leafLo ⟨49, by decide⟩ i)
      (CT755Cell21.leafHi ⟨49, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3703 (main, cell 21 pos 51): `deltaX > 0` on the leaf box. -/
theorem dxp_3703 (x : Fin 6 → ℝ)
    (hx : (CT755Cell21.leafB ⟨51, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell21.leafLo ⟨51, by decide⟩ i)
      (CT755Cell21.leafHi ⟨51, by decide⟩ i))
    (fun i => halfQ (CT755Cell21.leafLo ⟨51, by decide⟩ i)
      (CT755Cell21.leafHi ⟨51, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3704 (main, cell 21 pos 52): `deltaX > 0` on the leaf box. -/
theorem dxp_3704 (x : Fin 6 → ℝ)
    (hx : (CT755Cell21.leafB ⟨52, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell21.leafLo ⟨52, by decide⟩ i)
      (CT755Cell21.leafHi ⟨52, by decide⟩ i))
    (fun i => halfQ (CT755Cell21.leafLo ⟨52, by decide⟩ i)
      (CT755Cell21.leafHi ⟨52, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3705 (main, cell 21 pos 53): `deltaX > 0` on the leaf box. -/
theorem dxp_3705 (x : Fin 6 → ℝ)
    (hx : (CT755Cell21.leafB ⟨53, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell21.leafLo ⟨53, by decide⟩ i)
      (CT755Cell21.leafHi ⟨53, by decide⟩ i))
    (fun i => halfQ (CT755Cell21.leafLo ⟨53, by decide⟩ i)
      (CT755Cell21.leafHi ⟨53, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3706 (main, cell 21 pos 54): `deltaX > 0` on the leaf box. -/
theorem dxp_3706 (x : Fin 6 → ℝ)
    (hx : (CT755Cell21.leafB ⟨54, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell21.leafLo ⟨54, by decide⟩ i)
      (CT755Cell21.leafHi ⟨54, by decide⟩ i))
    (fun i => halfQ (CT755Cell21.leafLo ⟨54, by decide⟩ i)
      (CT755Cell21.leafHi ⟨54, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3707 (main, cell 21 pos 55): `deltaX > 0` on the leaf box. -/
theorem dxp_3707 (x : Fin 6 → ℝ)
    (hx : (CT755Cell21.leafB ⟨55, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell21.leafLo ⟨55, by decide⟩ i)
      (CT755Cell21.leafHi ⟨55, by decide⟩ i))
    (fun i => halfQ (CT755Cell21.leafLo ⟨55, by decide⟩ i)
      (CT755Cell21.leafHi ⟨55, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3708 (main, cell 21 pos 56): `deltaX > 0` on the leaf box. -/
theorem dxp_3708 (x : Fin 6 → ℝ)
    (hx : (CT755Cell21.leafB ⟨56, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell21.leafLo ⟨56, by decide⟩ i)
      (CT755Cell21.leafHi ⟨56, by decide⟩ i))
    (fun i => halfQ (CT755Cell21.leafLo ⟨56, by decide⟩ i)
      (CT755Cell21.leafHi ⟨56, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3709 (main, cell 21 pos 57): `deltaX > 0` on the leaf box. -/
theorem dxp_3709 (x : Fin 6 → ℝ)
    (hx : (CT755Cell21.leafB ⟨57, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell21.leafLo ⟨57, by decide⟩ i)
      (CT755Cell21.leafHi ⟨57, by decide⟩ i))
    (fun i => halfQ (CT755Cell21.leafLo ⟨57, by decide⟩ i)
      (CT755Cell21.leafHi ⟨57, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3710 (main, cell 21 pos 58): `deltaX > 0` on the leaf box. -/
theorem dxp_3710 (x : Fin 6 → ℝ)
    (hx : (CT755Cell21.leafB ⟨58, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell21.leafLo ⟨58, by decide⟩ i)
      (CT755Cell21.leafHi ⟨58, by decide⟩ i))
    (fun i => halfQ (CT755Cell21.leafLo ⟨58, by decide⟩ i)
      (CT755Cell21.leafHi ⟨58, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3711 (main, cell 21 pos 59): `deltaX > 0` on the leaf box. -/
theorem dxp_3711 (x : Fin 6 → ℝ)
    (hx : (CT755Cell21.leafB ⟨59, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell21.leafLo ⟨59, by decide⟩ i)
      (CT755Cell21.leafHi ⟨59, by decide⟩ i))
    (fun i => halfQ (CT755Cell21.leafLo ⟨59, by decide⟩ i)
      (CT755Cell21.leafHi ⟨59, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3712 (main, cell 21 pos 60): `deltaX > 0` on the leaf box. -/
theorem dxp_3712 (x : Fin 6 → ℝ)
    (hx : (CT755Cell21.leafB ⟨60, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell21.leafLo ⟨60, by decide⟩ i)
      (CT755Cell21.leafHi ⟨60, by decide⟩ i))
    (fun i => halfQ (CT755Cell21.leafLo ⟨60, by decide⟩ i)
      (CT755Cell21.leafHi ⟨60, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3713 (main, cell 21 pos 61): `deltaX > 0` on the leaf box. -/
theorem dxp_3713 (x : Fin 6 → ℝ)
    (hx : (CT755Cell21.leafB ⟨61, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell21.leafLo ⟨61, by decide⟩ i)
      (CT755Cell21.leafHi ⟨61, by decide⟩ i))
    (fun i => halfQ (CT755Cell21.leafLo ⟨61, by decide⟩ i)
      (CT755Cell21.leafHi ⟨61, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3714 (main, cell 21 pos 62): `deltaX > 0` on the leaf box. -/
theorem dxp_3714 (x : Fin 6 → ℝ)
    (hx : (CT755Cell21.leafB ⟨62, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell21.leafLo ⟨62, by decide⟩ i)
      (CT755Cell21.leafHi ⟨62, by decide⟩ i))
    (fun i => halfQ (CT755Cell21.leafLo ⟨62, by decide⟩ i)
      (CT755Cell21.leafHi ⟨62, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3716 (main, cell 21 pos 64): `deltaX > 0` on the leaf box. -/
theorem dxp_3716 (x : Fin 6 → ℝ)
    (hx : (CT755Cell21.leafB ⟨64, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell21.leafLo ⟨64, by decide⟩ i)
      (CT755Cell21.leafHi ⟨64, by decide⟩ i))
    (fun i => halfQ (CT755Cell21.leafLo ⟨64, by decide⟩ i)
      (CT755Cell21.leafHi ⟨64, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3717 (main, cell 21 pos 65): `deltaX > 0` on the leaf box. -/
theorem dxp_3717 (x : Fin 6 → ℝ)
    (hx : (CT755Cell21.leafB ⟨65, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell21.leafLo ⟨65, by decide⟩ i)
      (CT755Cell21.leafHi ⟨65, by decide⟩ i))
    (fun i => halfQ (CT755Cell21.leafLo ⟨65, by decide⟩ i)
      (CT755Cell21.leafHi ⟨65, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3718 (main, cell 21 pos 66): `deltaX > 0` on the leaf box. -/
theorem dxp_3718 (x : Fin 6 → ℝ)
    (hx : (CT755Cell21.leafB ⟨66, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell21.leafLo ⟨66, by decide⟩ i)
      (CT755Cell21.leafHi ⟨66, by decide⟩ i))
    (fun i => halfQ (CT755Cell21.leafLo ⟨66, by decide⟩ i)
      (CT755Cell21.leafHi ⟨66, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3719 (main, cell 21 pos 67): `deltaX > 0` on the leaf box. -/
theorem dxp_3719 (x : Fin 6 → ℝ)
    (hx : (CT755Cell21.leafB ⟨67, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell21.leafLo ⟨67, by decide⟩ i)
      (CT755Cell21.leafHi ⟨67, by decide⟩ i))
    (fun i => halfQ (CT755Cell21.leafLo ⟨67, by decide⟩ i)
      (CT755Cell21.leafHi ⟨67, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3720 (main, cell 21 pos 68): `deltaX > 0` on the leaf box. -/
theorem dxp_3720 (x : Fin 6 → ℝ)
    (hx : (CT755Cell21.leafB ⟨68, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell21.leafLo ⟨68, by decide⟩ i)
      (CT755Cell21.leafHi ⟨68, by decide⟩ i))
    (fun i => halfQ (CT755Cell21.leafLo ⟨68, by decide⟩ i)
      (CT755Cell21.leafHi ⟨68, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3721 (main, cell 21 pos 69): `deltaX > 0` on the leaf box. -/
theorem dxp_3721 (x : Fin 6 → ℝ)
    (hx : (CT755Cell21.leafB ⟨69, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell21.leafLo ⟨69, by decide⟩ i)
      (CT755Cell21.leafHi ⟨69, by decide⟩ i))
    (fun i => halfQ (CT755Cell21.leafLo ⟨69, by decide⟩ i)
      (CT755Cell21.leafHi ⟨69, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3722 (main, cell 21 pos 70): `deltaX > 0` on the leaf box. -/
theorem dxp_3722 (x : Fin 6 → ℝ)
    (hx : (CT755Cell21.leafB ⟨70, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell21.leafLo ⟨70, by decide⟩ i)
      (CT755Cell21.leafHi ⟨70, by decide⟩ i))
    (fun i => halfQ (CT755Cell21.leafLo ⟨70, by decide⟩ i)
      (CT755Cell21.leafHi ⟨70, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- The cell leaves as one dispatch. -/
theorem all_leaves (j : Fin 71) : ∀ x : Fin 6 → ℝ,
    (CT755Cell21.leafB j).mem x → SB755.P x := by
  intro x hx
  fin_cases j
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell21.leafLo ⟨0, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨0, by decide⟩ i)
        (hx i).1)
      (dxp_3652 x hx)
      (P2LmainB67.L3652.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell21.leafLo ⟨1, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨1, by decide⟩ i)
        (hx i).1)
      (dxp_3653 x hx)
      (P2LmainB67.L3653.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell21.leafLo ⟨2, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨2, by decide⟩ i)
        (hx i).1)
      (dxp_3654 x hx)
      (P2LmainB67.L3654.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell21.leafLo ⟨3, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨3, by decide⟩ i)
        (hx i).1)
      (dxp_3655 x hx)
      (P2LmainB67.L3655.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell21.leafLo ⟨4, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨4, by decide⟩ i)
        (hx i).1)
      (dxp_3656 x hx)
      (P2LmainB67.L3656.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell21.leafLo ⟨5, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨5, by decide⟩ i)
        (hx i).1)
      (dxp_3657 x hx)
      (P2LmainB67.L3657.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell21.leafLo ⟨6, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨6, by decide⟩ i)
        (hx i).1)
      (dxp_3658 x hx)
      (P2LmainB67.L3658.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell21.leafLo ⟨7, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨7, by decide⟩ i)
        (hx i).1)
      (dxp_3659 x hx)
      (P2LmainB67.L3659.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell21.leafLo ⟨8, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨8, by decide⟩ i)
        (hx i).1)
      (dxp_3660 x hx)
      (P2LmainB67.L3660.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell21.leafLo ⟨9, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨9, by decide⟩ i)
        (hx i).1)
      (dxp_3661 x hx)
      (P2LmainB67.L3661.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell21.leafLo ⟨10, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨10, by decide⟩ i)
        (hx i).1)
      (dxp_3662 x hx)
      (P2LmainB67.L3662.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell21.leafLo ⟨11, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨11, by decide⟩ i)
        (hx i).1)
      (dxp_3663 x hx)
      (P2LmainB67.L3663.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell21.leafLo ⟨12, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨12, by decide⟩ i)
        (hx i).1)
      (dxp_3664 x hx)
      (P2LmainB67.L3664.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell21.leafLo ⟨13, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨13, by decide⟩ i)
        (hx i).1)
      (dxp_3665 x hx)
      (P2LmainB67.L3665.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell21.leafLo ⟨14, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨14, by decide⟩ i)
        (hx i).1)
      (dxp_3666 x hx)
      (P2LmainB67.L3666.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell21.leafLo ⟨15, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨15, by decide⟩ i)
        (hx i).1)
      (dxp_3667 x hx)
      (P2LmainB67.L3667.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell21.leafLo ⟨16, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨16, by decide⟩ i)
        (hx i).1)
      (dxp_3668 x hx)
      (P2LmainB67.L3668.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell21.leafLo ⟨17, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨17, by decide⟩ i)
        (hx i).1)
      (dxp_3669 x hx)
      (P2LmainB67.L3669.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell21.leafLo ⟨18, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨18, by decide⟩ i)
        (hx i).1)
      (dxp_3670 x hx)
      (P2LmainB67.L3670.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell21.leafLo ⟨19, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨19, by decide⟩ i)
        (hx i).1)
      (dxp_3671 x hx)
      (P2LmainB67.L3671.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell21.leafLo ⟨20, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨20, by decide⟩ i)
        (hx i).1)
      (dxp_3672 x hx)
      (P2LmainB67.L3672.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell21.leafLo ⟨21, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨21, by decide⟩ i)
        (hx i).1)
      (dxp_3673 x hx)
      (P2LmainB67.L3673.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell21.leafLo ⟨22, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨22, by decide⟩ i)
        (hx i).1)
      (dxp_3674 x hx)
      (P2LmainB68.L3674.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell21.leafLo ⟨23, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨23, by decide⟩ i)
        (hx i).1)
      (dxp_3675 x hx)
      (P2LmainB68.L3675.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell21.leafLo ⟨24, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨24, by decide⟩ i)
        (hx i).1)
      (dxp_3676 x hx)
      (P2LmainB68.L3676.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell21.leafLo ⟨25, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨25, by decide⟩ i)
        (hx i).1)
      (dxp_3677 x hx)
      (P2LmainB68.L3677.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell21.leafLo ⟨26, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨26, by decide⟩ i)
        (hx i).1)
      (dxp_3678 x hx)
      (P2LmainB68.L3678.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell21.leafLo ⟨27, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨27, by decide⟩ i)
        (hx i).1)
      (dxp_3679 x hx)
      (P2LmainB68.L3679.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell21.leafLo ⟨28, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨28, by decide⟩ i)
        (hx i).1)
      (dxp_3680 x hx)
      (P2LmainB68.L3680.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell21.leafLo ⟨29, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨29, by decide⟩ i)
        (hx i).1)
      (dxp_3681 x hx)
      (P2LmainB68.L3681.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell21.leafLo ⟨30, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨30, by decide⟩ i)
        (hx i).1)
      (dxp_3682 x hx)
      (P2LmainB68.L3682.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3683.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell21.leafLo ⟨32, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨32, by decide⟩ i)
        (hx i).1)
      (dxp_3684 x hx)
      (P2LmainB68.L3684.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell21.leafLo ⟨33, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨33, by decide⟩ i)
        (hx i).1)
      (dxp_3685 x hx)
      (P2LmainB68.L3685.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell21.leafLo ⟨34, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨34, by decide⟩ i)
        (hx i).1)
      (dxp_3686 x hx)
      (P2LmainB68.L3686.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell21.leafLo ⟨35, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨35, by decide⟩ i)
        (hx i).1)
      (dxp_3687 x hx)
      (P2LmainB68.L3687.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell21.leafLo ⟨36, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨36, by decide⟩ i)
        (hx i).1)
      (dxp_3688 x hx)
      (P2LmainB68.L3688.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell21.leafLo ⟨37, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨37, by decide⟩ i)
        (hx i).1)
      (dxp_3689 x hx)
      (P2LmainB68.L3689.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3690.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell21.leafLo ⟨39, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨39, by decide⟩ i)
        (hx i).1)
      (dxp_3691 x hx)
      (P2LmainB68.L3691.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3692.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell21.leafLo ⟨41, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨41, by decide⟩ i)
        (hx i).1)
      (dxp_3693 x hx)
      (P2LmainB68.L3693.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3694.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell21.leafLo ⟨43, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨43, by decide⟩ i)
        (hx i).1)
      (dxp_3695 x hx)
      (P2LmainB68.L3695.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell21.leafLo ⟨44, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨44, by decide⟩ i)
        (hx i).1)
      (dxp_3696 x hx)
      (P2LmainB68.L3696.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell21.leafLo ⟨45, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨45, by decide⟩ i)
        (hx i).1)
      (dxp_3697 x hx)
      (P2LmainB68.L3697.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell21.leafLo ⟨46, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨46, by decide⟩ i)
        (hx i).1)
      (dxp_3698 x hx)
      (P2LmainB68.L3698.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell21.leafLo ⟨47, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨47, by decide⟩ i)
        (hx i).1)
      (dxp_3699 x hx)
      (P2LmainB68.L3699.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell21.leafLo ⟨48, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨48, by decide⟩ i)
        (hx i).1)
      (dxp_3700 x hx)
      (P2LmainB68.L3700.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell21.leafLo ⟨49, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨49, by decide⟩ i)
        (hx i).1)
      (dxp_3701 x hx)
      (P2LmainB68.L3701.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3702.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell21.leafLo ⟨51, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨51, by decide⟩ i)
        (hx i).1)
      (dxp_3703 x hx)
      (P2LmainB68.L3703.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell21.leafLo ⟨52, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨52, by decide⟩ i)
        (hx i).1)
      (dxp_3704 x hx)
      (P2LmainB69.L3704.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell21.leafLo ⟨53, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨53, by decide⟩ i)
        (hx i).1)
      (dxp_3705 x hx)
      (P2LmainB69.L3705.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell21.leafLo ⟨54, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨54, by decide⟩ i)
        (hx i).1)
      (dxp_3706 x hx)
      (P2LmainB69.L3706.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell21.leafLo ⟨55, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨55, by decide⟩ i)
        (hx i).1)
      (dxp_3707 x hx)
      (P2LmainB69.L3707.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell21.leafLo ⟨56, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨56, by decide⟩ i)
        (hx i).1)
      (dxp_3708 x hx)
      (P2LmainB69.L3708.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell21.leafLo ⟨57, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨57, by decide⟩ i)
        (hx i).1)
      (dxp_3709 x hx)
      (P2LmainB69.L3709.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell21.leafLo ⟨58, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨58, by decide⟩ i)
        (hx i).1)
      (dxp_3710 x hx)
      (P2LmainB69.L3710.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell21.leafLo ⟨59, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨59, by decide⟩ i)
        (hx i).1)
      (dxp_3711 x hx)
      (P2LmainB69.L3711.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell21.leafLo ⟨60, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨60, by decide⟩ i)
        (hx i).1)
      (dxp_3712 x hx)
      (P2LmainB69.L3712.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell21.leafLo ⟨61, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨61, by decide⟩ i)
        (hx i).1)
      (dxp_3713 x hx)
      (P2LmainB69.L3713.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell21.leafLo ⟨62, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨62, by decide⟩ i)
        (hx i).1)
      (dxp_3714 x hx)
      (P2LmainB69.L3714.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell21.leafLo ⟨63, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨63, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L3715.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell21.leafLo ⟨64, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨64, by decide⟩ i)
        (hx i).1)
      (dxp_3716 x hx)
      (P2LmainB69.L3716.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell21.leafLo ⟨65, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨65, by decide⟩ i)
        (hx i).1)
      (dxp_3717 x hx)
      (P2LmainB69.L3717.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell21.leafLo ⟨66, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨66, by decide⟩ i)
        (hx i).1)
      (dxp_3718 x hx)
      (P2LmainB69.L3718.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell21.leafLo ⟨67, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨67, by decide⟩ i)
        (hx i).1)
      (dxp_3719 x hx)
      (P2LmainB69.L3719.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell21.leafLo ⟨68, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨68, by decide⟩ i)
        (hx i).1)
      (dxp_3720 x hx)
      (P2LmainB69.L3720.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell21.leafLo ⟨69, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨69, by decide⟩ i)
        (hx i).1)
      (dxp_3721 x hx)
      (P2LmainB69.L3721.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell21.leafLo ⟨70, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨70, by decide⟩ i)
        (hx i).1)
      (dxp_3722 x hx)
      (P2LmainB69.L3722.target_pos x hx)

/-- **Cell cover**: the whole cell box satisfies the cover predicate. -/
theorem cell_cover (x : Fin 6 → ℝ) (hx : (SB755.cellBox 21).mem x) :
    SB755.P x :=
  CT755Cell21.coverTree_covers (fun j => all_leaves j) x hx

end

#print axioms cell_cover

end RT755Cell21
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
