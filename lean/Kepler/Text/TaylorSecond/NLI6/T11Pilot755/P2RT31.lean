/-
P2RT31 — lane `t11-222-land-w1` (2026-12-06).

Cell 31: 87 leaves (main:73, c126:4, c135:6, s56:4).
Per-leaf disjunct dispatch + the cell cover through `CT755Cell31.coverTree`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.DeltaXTaylor
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Disj
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc126B5
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc135B10
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB112
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB113
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB114
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB115
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Ls56B4

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot755
namespace RT755Cell31

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero toQ_lt toQ_dZero)

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section

/-- Every cell leaf box has a strictly positive lower corner. -/
theorem leafLo_pos (j : Fin 87) (i : Fin 6) :
    (0 : ℚ) < ((CT755Cell31.leafLo j i).toQ) := by
  have h : (dZero.lt (CT755Cell31.leafLo j i)) = true := by
    revert j i
    decide +kernel
  have h2 := (toQ_lt dZero (CT755Cell31.leafLo j i)).mp h
  rwa [toQ_dZero] at h2

/-- Leaf 5651 (main, cell 31 pos 0): `deltaX > 0` on the leaf box. -/
theorem dxp_5651 (x : Fin 6 → ℝ)
    (hx : (CT755Cell31.leafB ⟨0, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell31.leafLo ⟨0, by decide⟩ i)
      (CT755Cell31.leafHi ⟨0, by decide⟩ i))
    (fun i => halfQ (CT755Cell31.leafLo ⟨0, by decide⟩ i)
      (CT755Cell31.leafHi ⟨0, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5652 (main, cell 31 pos 1): `deltaX > 0` on the leaf box. -/
theorem dxp_5652 (x : Fin 6 → ℝ)
    (hx : (CT755Cell31.leafB ⟨1, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell31.leafLo ⟨1, by decide⟩ i)
      (CT755Cell31.leafHi ⟨1, by decide⟩ i))
    (fun i => halfQ (CT755Cell31.leafLo ⟨1, by decide⟩ i)
      (CT755Cell31.leafHi ⟨1, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5653 (main, cell 31 pos 2): `deltaX > 0` on the leaf box. -/
theorem dxp_5653 (x : Fin 6 → ℝ)
    (hx : (CT755Cell31.leafB ⟨2, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell31.leafLo ⟨2, by decide⟩ i)
      (CT755Cell31.leafHi ⟨2, by decide⟩ i))
    (fun i => halfQ (CT755Cell31.leafLo ⟨2, by decide⟩ i)
      (CT755Cell31.leafHi ⟨2, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5654 (main, cell 31 pos 3): `deltaX > 0` on the leaf box. -/
theorem dxp_5654 (x : Fin 6 → ℝ)
    (hx : (CT755Cell31.leafB ⟨3, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell31.leafLo ⟨3, by decide⟩ i)
      (CT755Cell31.leafHi ⟨3, by decide⟩ i))
    (fun i => halfQ (CT755Cell31.leafLo ⟨3, by decide⟩ i)
      (CT755Cell31.leafHi ⟨3, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5655 (main, cell 31 pos 4): `deltaX > 0` on the leaf box. -/
theorem dxp_5655 (x : Fin 6 → ℝ)
    (hx : (CT755Cell31.leafB ⟨4, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell31.leafLo ⟨4, by decide⟩ i)
      (CT755Cell31.leafHi ⟨4, by decide⟩ i))
    (fun i => halfQ (CT755Cell31.leafLo ⟨4, by decide⟩ i)
      (CT755Cell31.leafHi ⟨4, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5656 (main, cell 31 pos 5): `deltaX > 0` on the leaf box. -/
theorem dxp_5656 (x : Fin 6 → ℝ)
    (hx : (CT755Cell31.leafB ⟨5, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell31.leafLo ⟨5, by decide⟩ i)
      (CT755Cell31.leafHi ⟨5, by decide⟩ i))
    (fun i => halfQ (CT755Cell31.leafLo ⟨5, by decide⟩ i)
      (CT755Cell31.leafHi ⟨5, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5657 (main, cell 31 pos 6): `deltaX > 0` on the leaf box. -/
theorem dxp_5657 (x : Fin 6 → ℝ)
    (hx : (CT755Cell31.leafB ⟨6, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell31.leafLo ⟨6, by decide⟩ i)
      (CT755Cell31.leafHi ⟨6, by decide⟩ i))
    (fun i => halfQ (CT755Cell31.leafLo ⟨6, by decide⟩ i)
      (CT755Cell31.leafHi ⟨6, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5658 (main, cell 31 pos 7): `deltaX > 0` on the leaf box. -/
theorem dxp_5658 (x : Fin 6 → ℝ)
    (hx : (CT755Cell31.leafB ⟨7, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell31.leafLo ⟨7, by decide⟩ i)
      (CT755Cell31.leafHi ⟨7, by decide⟩ i))
    (fun i => halfQ (CT755Cell31.leafLo ⟨7, by decide⟩ i)
      (CT755Cell31.leafHi ⟨7, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5659 (main, cell 31 pos 8): `deltaX > 0` on the leaf box. -/
theorem dxp_5659 (x : Fin 6 → ℝ)
    (hx : (CT755Cell31.leafB ⟨8, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell31.leafLo ⟨8, by decide⟩ i)
      (CT755Cell31.leafHi ⟨8, by decide⟩ i))
    (fun i => halfQ (CT755Cell31.leafLo ⟨8, by decide⟩ i)
      (CT755Cell31.leafHi ⟨8, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5660 (main, cell 31 pos 9): `deltaX > 0` on the leaf box. -/
theorem dxp_5660 (x : Fin 6 → ℝ)
    (hx : (CT755Cell31.leafB ⟨9, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell31.leafLo ⟨9, by decide⟩ i)
      (CT755Cell31.leafHi ⟨9, by decide⟩ i))
    (fun i => halfQ (CT755Cell31.leafLo ⟨9, by decide⟩ i)
      (CT755Cell31.leafHi ⟨9, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5661 (main, cell 31 pos 10): `deltaX > 0` on the leaf box. -/
theorem dxp_5661 (x : Fin 6 → ℝ)
    (hx : (CT755Cell31.leafB ⟨10, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell31.leafLo ⟨10, by decide⟩ i)
      (CT755Cell31.leafHi ⟨10, by decide⟩ i))
    (fun i => halfQ (CT755Cell31.leafLo ⟨10, by decide⟩ i)
      (CT755Cell31.leafHi ⟨10, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5662 (main, cell 31 pos 11): `deltaX > 0` on the leaf box. -/
theorem dxp_5662 (x : Fin 6 → ℝ)
    (hx : (CT755Cell31.leafB ⟨11, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell31.leafLo ⟨11, by decide⟩ i)
      (CT755Cell31.leafHi ⟨11, by decide⟩ i))
    (fun i => halfQ (CT755Cell31.leafLo ⟨11, by decide⟩ i)
      (CT755Cell31.leafHi ⟨11, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5664 (main, cell 31 pos 13): `deltaX > 0` on the leaf box. -/
theorem dxp_5664 (x : Fin 6 → ℝ)
    (hx : (CT755Cell31.leafB ⟨13, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell31.leafLo ⟨13, by decide⟩ i)
      (CT755Cell31.leafHi ⟨13, by decide⟩ i))
    (fun i => halfQ (CT755Cell31.leafLo ⟨13, by decide⟩ i)
      (CT755Cell31.leafHi ⟨13, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5667 (main, cell 31 pos 16): `deltaX > 0` on the leaf box. -/
theorem dxp_5667 (x : Fin 6 → ℝ)
    (hx : (CT755Cell31.leafB ⟨16, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell31.leafLo ⟨16, by decide⟩ i)
      (CT755Cell31.leafHi ⟨16, by decide⟩ i))
    (fun i => halfQ (CT755Cell31.leafLo ⟨16, by decide⟩ i)
      (CT755Cell31.leafHi ⟨16, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5668 (main, cell 31 pos 17): `deltaX > 0` on the leaf box. -/
theorem dxp_5668 (x : Fin 6 → ℝ)
    (hx : (CT755Cell31.leafB ⟨17, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell31.leafLo ⟨17, by decide⟩ i)
      (CT755Cell31.leafHi ⟨17, by decide⟩ i))
    (fun i => halfQ (CT755Cell31.leafLo ⟨17, by decide⟩ i)
      (CT755Cell31.leafHi ⟨17, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5670 (main, cell 31 pos 19): `deltaX > 0` on the leaf box. -/
theorem dxp_5670 (x : Fin 6 → ℝ)
    (hx : (CT755Cell31.leafB ⟨19, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell31.leafLo ⟨19, by decide⟩ i)
      (CT755Cell31.leafHi ⟨19, by decide⟩ i))
    (fun i => halfQ (CT755Cell31.leafLo ⟨19, by decide⟩ i)
      (CT755Cell31.leafHi ⟨19, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5671 (main, cell 31 pos 20): `deltaX > 0` on the leaf box. -/
theorem dxp_5671 (x : Fin 6 → ℝ)
    (hx : (CT755Cell31.leafB ⟨20, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell31.leafLo ⟨20, by decide⟩ i)
      (CT755Cell31.leafHi ⟨20, by decide⟩ i))
    (fun i => halfQ (CT755Cell31.leafLo ⟨20, by decide⟩ i)
      (CT755Cell31.leafHi ⟨20, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5672 (main, cell 31 pos 21): `deltaX > 0` on the leaf box. -/
theorem dxp_5672 (x : Fin 6 → ℝ)
    (hx : (CT755Cell31.leafB ⟨21, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell31.leafLo ⟨21, by decide⟩ i)
      (CT755Cell31.leafHi ⟨21, by decide⟩ i))
    (fun i => halfQ (CT755Cell31.leafLo ⟨21, by decide⟩ i)
      (CT755Cell31.leafHi ⟨21, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5673 (main, cell 31 pos 22): `deltaX > 0` on the leaf box. -/
theorem dxp_5673 (x : Fin 6 → ℝ)
    (hx : (CT755Cell31.leafB ⟨22, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell31.leafLo ⟨22, by decide⟩ i)
      (CT755Cell31.leafHi ⟨22, by decide⟩ i))
    (fun i => halfQ (CT755Cell31.leafLo ⟨22, by decide⟩ i)
      (CT755Cell31.leafHi ⟨22, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5674 (main, cell 31 pos 23): `deltaX > 0` on the leaf box. -/
theorem dxp_5674 (x : Fin 6 → ℝ)
    (hx : (CT755Cell31.leafB ⟨23, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell31.leafLo ⟨23, by decide⟩ i)
      (CT755Cell31.leafHi ⟨23, by decide⟩ i))
    (fun i => halfQ (CT755Cell31.leafLo ⟨23, by decide⟩ i)
      (CT755Cell31.leafHi ⟨23, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5675 (main, cell 31 pos 24): `deltaX > 0` on the leaf box. -/
theorem dxp_5675 (x : Fin 6 → ℝ)
    (hx : (CT755Cell31.leafB ⟨24, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell31.leafLo ⟨24, by decide⟩ i)
      (CT755Cell31.leafHi ⟨24, by decide⟩ i))
    (fun i => halfQ (CT755Cell31.leafLo ⟨24, by decide⟩ i)
      (CT755Cell31.leafHi ⟨24, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5676 (main, cell 31 pos 25): `deltaX > 0` on the leaf box. -/
theorem dxp_5676 (x : Fin 6 → ℝ)
    (hx : (CT755Cell31.leafB ⟨25, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell31.leafLo ⟨25, by decide⟩ i)
      (CT755Cell31.leafHi ⟨25, by decide⟩ i))
    (fun i => halfQ (CT755Cell31.leafLo ⟨25, by decide⟩ i)
      (CT755Cell31.leafHi ⟨25, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5677 (main, cell 31 pos 26): `deltaX > 0` on the leaf box. -/
theorem dxp_5677 (x : Fin 6 → ℝ)
    (hx : (CT755Cell31.leafB ⟨26, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell31.leafLo ⟨26, by decide⟩ i)
      (CT755Cell31.leafHi ⟨26, by decide⟩ i))
    (fun i => halfQ (CT755Cell31.leafLo ⟨26, by decide⟩ i)
      (CT755Cell31.leafHi ⟨26, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5678 (main, cell 31 pos 27): `deltaX > 0` on the leaf box. -/
theorem dxp_5678 (x : Fin 6 → ℝ)
    (hx : (CT755Cell31.leafB ⟨27, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell31.leafLo ⟨27, by decide⟩ i)
      (CT755Cell31.leafHi ⟨27, by decide⟩ i))
    (fun i => halfQ (CT755Cell31.leafLo ⟨27, by decide⟩ i)
      (CT755Cell31.leafHi ⟨27, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5679 (main, cell 31 pos 28): `deltaX > 0` on the leaf box. -/
theorem dxp_5679 (x : Fin 6 → ℝ)
    (hx : (CT755Cell31.leafB ⟨28, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell31.leafLo ⟨28, by decide⟩ i)
      (CT755Cell31.leafHi ⟨28, by decide⟩ i))
    (fun i => halfQ (CT755Cell31.leafLo ⟨28, by decide⟩ i)
      (CT755Cell31.leafHi ⟨28, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5680 (main, cell 31 pos 29): `deltaX > 0` on the leaf box. -/
theorem dxp_5680 (x : Fin 6 → ℝ)
    (hx : (CT755Cell31.leafB ⟨29, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell31.leafLo ⟨29, by decide⟩ i)
      (CT755Cell31.leafHi ⟨29, by decide⟩ i))
    (fun i => halfQ (CT755Cell31.leafLo ⟨29, by decide⟩ i)
      (CT755Cell31.leafHi ⟨29, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5681 (main, cell 31 pos 30): `deltaX > 0` on the leaf box. -/
theorem dxp_5681 (x : Fin 6 → ℝ)
    (hx : (CT755Cell31.leafB ⟨30, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell31.leafLo ⟨30, by decide⟩ i)
      (CT755Cell31.leafHi ⟨30, by decide⟩ i))
    (fun i => halfQ (CT755Cell31.leafLo ⟨30, by decide⟩ i)
      (CT755Cell31.leafHi ⟨30, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5683 (main, cell 31 pos 32): `deltaX > 0` on the leaf box. -/
theorem dxp_5683 (x : Fin 6 → ℝ)
    (hx : (CT755Cell31.leafB ⟨32, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell31.leafLo ⟨32, by decide⟩ i)
      (CT755Cell31.leafHi ⟨32, by decide⟩ i))
    (fun i => halfQ (CT755Cell31.leafLo ⟨32, by decide⟩ i)
      (CT755Cell31.leafHi ⟨32, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5685 (main, cell 31 pos 34): `deltaX > 0` on the leaf box. -/
theorem dxp_5685 (x : Fin 6 → ℝ)
    (hx : (CT755Cell31.leafB ⟨34, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell31.leafLo ⟨34, by decide⟩ i)
      (CT755Cell31.leafHi ⟨34, by decide⟩ i))
    (fun i => halfQ (CT755Cell31.leafLo ⟨34, by decide⟩ i)
      (CT755Cell31.leafHi ⟨34, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5686 (main, cell 31 pos 35): `deltaX > 0` on the leaf box. -/
theorem dxp_5686 (x : Fin 6 → ℝ)
    (hx : (CT755Cell31.leafB ⟨35, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell31.leafLo ⟨35, by decide⟩ i)
      (CT755Cell31.leafHi ⟨35, by decide⟩ i))
    (fun i => halfQ (CT755Cell31.leafLo ⟨35, by decide⟩ i)
      (CT755Cell31.leafHi ⟨35, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5687 (main, cell 31 pos 36): `deltaX > 0` on the leaf box. -/
theorem dxp_5687 (x : Fin 6 → ℝ)
    (hx : (CT755Cell31.leafB ⟨36, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell31.leafLo ⟨36, by decide⟩ i)
      (CT755Cell31.leafHi ⟨36, by decide⟩ i))
    (fun i => halfQ (CT755Cell31.leafLo ⟨36, by decide⟩ i)
      (CT755Cell31.leafHi ⟨36, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5688 (main, cell 31 pos 37): `deltaX > 0` on the leaf box. -/
theorem dxp_5688 (x : Fin 6 → ℝ)
    (hx : (CT755Cell31.leafB ⟨37, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell31.leafLo ⟨37, by decide⟩ i)
      (CT755Cell31.leafHi ⟨37, by decide⟩ i))
    (fun i => halfQ (CT755Cell31.leafLo ⟨37, by decide⟩ i)
      (CT755Cell31.leafHi ⟨37, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5690 (main, cell 31 pos 39): `deltaX > 0` on the leaf box. -/
theorem dxp_5690 (x : Fin 6 → ℝ)
    (hx : (CT755Cell31.leafB ⟨39, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell31.leafLo ⟨39, by decide⟩ i)
      (CT755Cell31.leafHi ⟨39, by decide⟩ i))
    (fun i => halfQ (CT755Cell31.leafLo ⟨39, by decide⟩ i)
      (CT755Cell31.leafHi ⟨39, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5692 (main, cell 31 pos 41): `deltaX > 0` on the leaf box. -/
theorem dxp_5692 (x : Fin 6 → ℝ)
    (hx : (CT755Cell31.leafB ⟨41, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell31.leafLo ⟨41, by decide⟩ i)
      (CT755Cell31.leafHi ⟨41, by decide⟩ i))
    (fun i => halfQ (CT755Cell31.leafLo ⟨41, by decide⟩ i)
      (CT755Cell31.leafHi ⟨41, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5693 (main, cell 31 pos 42): `deltaX > 0` on the leaf box. -/
theorem dxp_5693 (x : Fin 6 → ℝ)
    (hx : (CT755Cell31.leafB ⟨42, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell31.leafLo ⟨42, by decide⟩ i)
      (CT755Cell31.leafHi ⟨42, by decide⟩ i))
    (fun i => halfQ (CT755Cell31.leafLo ⟨42, by decide⟩ i)
      (CT755Cell31.leafHi ⟨42, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5694 (main, cell 31 pos 43): `deltaX > 0` on the leaf box. -/
theorem dxp_5694 (x : Fin 6 → ℝ)
    (hx : (CT755Cell31.leafB ⟨43, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell31.leafLo ⟨43, by decide⟩ i)
      (CT755Cell31.leafHi ⟨43, by decide⟩ i))
    (fun i => halfQ (CT755Cell31.leafLo ⟨43, by decide⟩ i)
      (CT755Cell31.leafHi ⟨43, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5695 (main, cell 31 pos 44): `deltaX > 0` on the leaf box. -/
theorem dxp_5695 (x : Fin 6 → ℝ)
    (hx : (CT755Cell31.leafB ⟨44, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell31.leafLo ⟨44, by decide⟩ i)
      (CT755Cell31.leafHi ⟨44, by decide⟩ i))
    (fun i => halfQ (CT755Cell31.leafLo ⟨44, by decide⟩ i)
      (CT755Cell31.leafHi ⟨44, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5696 (main, cell 31 pos 45): `deltaX > 0` on the leaf box. -/
theorem dxp_5696 (x : Fin 6 → ℝ)
    (hx : (CT755Cell31.leafB ⟨45, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell31.leafLo ⟨45, by decide⟩ i)
      (CT755Cell31.leafHi ⟨45, by decide⟩ i))
    (fun i => halfQ (CT755Cell31.leafLo ⟨45, by decide⟩ i)
      (CT755Cell31.leafHi ⟨45, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5697 (main, cell 31 pos 46): `deltaX > 0` on the leaf box. -/
theorem dxp_5697 (x : Fin 6 → ℝ)
    (hx : (CT755Cell31.leafB ⟨46, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell31.leafLo ⟨46, by decide⟩ i)
      (CT755Cell31.leafHi ⟨46, by decide⟩ i))
    (fun i => halfQ (CT755Cell31.leafLo ⟨46, by decide⟩ i)
      (CT755Cell31.leafHi ⟨46, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5698 (main, cell 31 pos 47): `deltaX > 0` on the leaf box. -/
theorem dxp_5698 (x : Fin 6 → ℝ)
    (hx : (CT755Cell31.leafB ⟨47, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell31.leafLo ⟨47, by decide⟩ i)
      (CT755Cell31.leafHi ⟨47, by decide⟩ i))
    (fun i => halfQ (CT755Cell31.leafLo ⟨47, by decide⟩ i)
      (CT755Cell31.leafHi ⟨47, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5699 (main, cell 31 pos 48): `deltaX > 0` on the leaf box. -/
theorem dxp_5699 (x : Fin 6 → ℝ)
    (hx : (CT755Cell31.leafB ⟨48, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell31.leafLo ⟨48, by decide⟩ i)
      (CT755Cell31.leafHi ⟨48, by decide⟩ i))
    (fun i => halfQ (CT755Cell31.leafLo ⟨48, by decide⟩ i)
      (CT755Cell31.leafHi ⟨48, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5700 (main, cell 31 pos 49): `deltaX > 0` on the leaf box. -/
theorem dxp_5700 (x : Fin 6 → ℝ)
    (hx : (CT755Cell31.leafB ⟨49, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell31.leafLo ⟨49, by decide⟩ i)
      (CT755Cell31.leafHi ⟨49, by decide⟩ i))
    (fun i => halfQ (CT755Cell31.leafLo ⟨49, by decide⟩ i)
      (CT755Cell31.leafHi ⟨49, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5701 (main, cell 31 pos 50): `deltaX > 0` on the leaf box. -/
theorem dxp_5701 (x : Fin 6 → ℝ)
    (hx : (CT755Cell31.leafB ⟨50, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell31.leafLo ⟨50, by decide⟩ i)
      (CT755Cell31.leafHi ⟨50, by decide⟩ i))
    (fun i => halfQ (CT755Cell31.leafLo ⟨50, by decide⟩ i)
      (CT755Cell31.leafHi ⟨50, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5702 (main, cell 31 pos 51): `deltaX > 0` on the leaf box. -/
theorem dxp_5702 (x : Fin 6 → ℝ)
    (hx : (CT755Cell31.leafB ⟨51, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell31.leafLo ⟨51, by decide⟩ i)
      (CT755Cell31.leafHi ⟨51, by decide⟩ i))
    (fun i => halfQ (CT755Cell31.leafLo ⟨51, by decide⟩ i)
      (CT755Cell31.leafHi ⟨51, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5703 (main, cell 31 pos 52): `deltaX > 0` on the leaf box. -/
theorem dxp_5703 (x : Fin 6 → ℝ)
    (hx : (CT755Cell31.leafB ⟨52, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell31.leafLo ⟨52, by decide⟩ i)
      (CT755Cell31.leafHi ⟨52, by decide⟩ i))
    (fun i => halfQ (CT755Cell31.leafLo ⟨52, by decide⟩ i)
      (CT755Cell31.leafHi ⟨52, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5704 (main, cell 31 pos 53): `deltaX > 0` on the leaf box. -/
theorem dxp_5704 (x : Fin 6 → ℝ)
    (hx : (CT755Cell31.leafB ⟨53, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell31.leafLo ⟨53, by decide⟩ i)
      (CT755Cell31.leafHi ⟨53, by decide⟩ i))
    (fun i => halfQ (CT755Cell31.leafLo ⟨53, by decide⟩ i)
      (CT755Cell31.leafHi ⟨53, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5706 (main, cell 31 pos 55): `deltaX > 0` on the leaf box. -/
theorem dxp_5706 (x : Fin 6 → ℝ)
    (hx : (CT755Cell31.leafB ⟨55, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell31.leafLo ⟨55, by decide⟩ i)
      (CT755Cell31.leafHi ⟨55, by decide⟩ i))
    (fun i => halfQ (CT755Cell31.leafLo ⟨55, by decide⟩ i)
      (CT755Cell31.leafHi ⟨55, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5708 (main, cell 31 pos 57): `deltaX > 0` on the leaf box. -/
theorem dxp_5708 (x : Fin 6 → ℝ)
    (hx : (CT755Cell31.leafB ⟨57, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell31.leafLo ⟨57, by decide⟩ i)
      (CT755Cell31.leafHi ⟨57, by decide⟩ i))
    (fun i => halfQ (CT755Cell31.leafLo ⟨57, by decide⟩ i)
      (CT755Cell31.leafHi ⟨57, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5710 (main, cell 31 pos 59): `deltaX > 0` on the leaf box. -/
theorem dxp_5710 (x : Fin 6 → ℝ)
    (hx : (CT755Cell31.leafB ⟨59, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell31.leafLo ⟨59, by decide⟩ i)
      (CT755Cell31.leafHi ⟨59, by decide⟩ i))
    (fun i => halfQ (CT755Cell31.leafLo ⟨59, by decide⟩ i)
      (CT755Cell31.leafHi ⟨59, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5711 (main, cell 31 pos 60): `deltaX > 0` on the leaf box. -/
theorem dxp_5711 (x : Fin 6 → ℝ)
    (hx : (CT755Cell31.leafB ⟨60, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell31.leafLo ⟨60, by decide⟩ i)
      (CT755Cell31.leafHi ⟨60, by decide⟩ i))
    (fun i => halfQ (CT755Cell31.leafLo ⟨60, by decide⟩ i)
      (CT755Cell31.leafHi ⟨60, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5712 (main, cell 31 pos 61): `deltaX > 0` on the leaf box. -/
theorem dxp_5712 (x : Fin 6 → ℝ)
    (hx : (CT755Cell31.leafB ⟨61, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell31.leafLo ⟨61, by decide⟩ i)
      (CT755Cell31.leafHi ⟨61, by decide⟩ i))
    (fun i => halfQ (CT755Cell31.leafLo ⟨61, by decide⟩ i)
      (CT755Cell31.leafHi ⟨61, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5714 (main, cell 31 pos 63): `deltaX > 0` on the leaf box. -/
theorem dxp_5714 (x : Fin 6 → ℝ)
    (hx : (CT755Cell31.leafB ⟨63, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell31.leafLo ⟨63, by decide⟩ i)
      (CT755Cell31.leafHi ⟨63, by decide⟩ i))
    (fun i => halfQ (CT755Cell31.leafLo ⟨63, by decide⟩ i)
      (CT755Cell31.leafHi ⟨63, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5716 (main, cell 31 pos 65): `deltaX > 0` on the leaf box. -/
theorem dxp_5716 (x : Fin 6 → ℝ)
    (hx : (CT755Cell31.leafB ⟨65, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell31.leafLo ⟨65, by decide⟩ i)
      (CT755Cell31.leafHi ⟨65, by decide⟩ i))
    (fun i => halfQ (CT755Cell31.leafLo ⟨65, by decide⟩ i)
      (CT755Cell31.leafHi ⟨65, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5718 (main, cell 31 pos 67): `deltaX > 0` on the leaf box. -/
theorem dxp_5718 (x : Fin 6 → ℝ)
    (hx : (CT755Cell31.leafB ⟨67, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell31.leafLo ⟨67, by decide⟩ i)
      (CT755Cell31.leafHi ⟨67, by decide⟩ i))
    (fun i => halfQ (CT755Cell31.leafLo ⟨67, by decide⟩ i)
      (CT755Cell31.leafHi ⟨67, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5719 (main, cell 31 pos 68): `deltaX > 0` on the leaf box. -/
theorem dxp_5719 (x : Fin 6 → ℝ)
    (hx : (CT755Cell31.leafB ⟨68, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell31.leafLo ⟨68, by decide⟩ i)
      (CT755Cell31.leafHi ⟨68, by decide⟩ i))
    (fun i => halfQ (CT755Cell31.leafLo ⟨68, by decide⟩ i)
      (CT755Cell31.leafHi ⟨68, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5720 (main, cell 31 pos 69): `deltaX > 0` on the leaf box. -/
theorem dxp_5720 (x : Fin 6 → ℝ)
    (hx : (CT755Cell31.leafB ⟨69, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell31.leafLo ⟨69, by decide⟩ i)
      (CT755Cell31.leafHi ⟨69, by decide⟩ i))
    (fun i => halfQ (CT755Cell31.leafLo ⟨69, by decide⟩ i)
      (CT755Cell31.leafHi ⟨69, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5721 (main, cell 31 pos 70): `deltaX > 0` on the leaf box. -/
theorem dxp_5721 (x : Fin 6 → ℝ)
    (hx : (CT755Cell31.leafB ⟨70, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell31.leafLo ⟨70, by decide⟩ i)
      (CT755Cell31.leafHi ⟨70, by decide⟩ i))
    (fun i => halfQ (CT755Cell31.leafLo ⟨70, by decide⟩ i)
      (CT755Cell31.leafHi ⟨70, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5722 (main, cell 31 pos 71): `deltaX > 0` on the leaf box. -/
theorem dxp_5722 (x : Fin 6 → ℝ)
    (hx : (CT755Cell31.leafB ⟨71, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell31.leafLo ⟨71, by decide⟩ i)
      (CT755Cell31.leafHi ⟨71, by decide⟩ i))
    (fun i => halfQ (CT755Cell31.leafLo ⟨71, by decide⟩ i)
      (CT755Cell31.leafHi ⟨71, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5723 (main, cell 31 pos 72): `deltaX > 0` on the leaf box. -/
theorem dxp_5723 (x : Fin 6 → ℝ)
    (hx : (CT755Cell31.leafB ⟨72, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell31.leafLo ⟨72, by decide⟩ i)
      (CT755Cell31.leafHi ⟨72, by decide⟩ i))
    (fun i => halfQ (CT755Cell31.leafLo ⟨72, by decide⟩ i)
      (CT755Cell31.leafHi ⟨72, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5724 (main, cell 31 pos 73): `deltaX > 0` on the leaf box. -/
theorem dxp_5724 (x : Fin 6 → ℝ)
    (hx : (CT755Cell31.leafB ⟨73, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell31.leafLo ⟨73, by decide⟩ i)
      (CT755Cell31.leafHi ⟨73, by decide⟩ i))
    (fun i => halfQ (CT755Cell31.leafLo ⟨73, by decide⟩ i)
      (CT755Cell31.leafHi ⟨73, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5725 (main, cell 31 pos 74): `deltaX > 0` on the leaf box. -/
theorem dxp_5725 (x : Fin 6 → ℝ)
    (hx : (CT755Cell31.leafB ⟨74, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell31.leafLo ⟨74, by decide⟩ i)
      (CT755Cell31.leafHi ⟨74, by decide⟩ i))
    (fun i => halfQ (CT755Cell31.leafLo ⟨74, by decide⟩ i)
      (CT755Cell31.leafHi ⟨74, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5726 (main, cell 31 pos 75): `deltaX > 0` on the leaf box. -/
theorem dxp_5726 (x : Fin 6 → ℝ)
    (hx : (CT755Cell31.leafB ⟨75, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell31.leafLo ⟨75, by decide⟩ i)
      (CT755Cell31.leafHi ⟨75, by decide⟩ i))
    (fun i => halfQ (CT755Cell31.leafLo ⟨75, by decide⟩ i)
      (CT755Cell31.leafHi ⟨75, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5727 (main, cell 31 pos 76): `deltaX > 0` on the leaf box. -/
theorem dxp_5727 (x : Fin 6 → ℝ)
    (hx : (CT755Cell31.leafB ⟨76, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell31.leafLo ⟨76, by decide⟩ i)
      (CT755Cell31.leafHi ⟨76, by decide⟩ i))
    (fun i => halfQ (CT755Cell31.leafLo ⟨76, by decide⟩ i)
      (CT755Cell31.leafHi ⟨76, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5728 (main, cell 31 pos 77): `deltaX > 0` on the leaf box. -/
theorem dxp_5728 (x : Fin 6 → ℝ)
    (hx : (CT755Cell31.leafB ⟨77, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell31.leafLo ⟨77, by decide⟩ i)
      (CT755Cell31.leafHi ⟨77, by decide⟩ i))
    (fun i => halfQ (CT755Cell31.leafLo ⟨77, by decide⟩ i)
      (CT755Cell31.leafHi ⟨77, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5729 (main, cell 31 pos 78): `deltaX > 0` on the leaf box. -/
theorem dxp_5729 (x : Fin 6 → ℝ)
    (hx : (CT755Cell31.leafB ⟨78, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell31.leafLo ⟨78, by decide⟩ i)
      (CT755Cell31.leafHi ⟨78, by decide⟩ i))
    (fun i => halfQ (CT755Cell31.leafLo ⟨78, by decide⟩ i)
      (CT755Cell31.leafHi ⟨78, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5730 (main, cell 31 pos 79): `deltaX > 0` on the leaf box. -/
theorem dxp_5730 (x : Fin 6 → ℝ)
    (hx : (CT755Cell31.leafB ⟨79, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell31.leafLo ⟨79, by decide⟩ i)
      (CT755Cell31.leafHi ⟨79, by decide⟩ i))
    (fun i => halfQ (CT755Cell31.leafLo ⟨79, by decide⟩ i)
      (CT755Cell31.leafHi ⟨79, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5731 (main, cell 31 pos 80): `deltaX > 0` on the leaf box. -/
theorem dxp_5731 (x : Fin 6 → ℝ)
    (hx : (CT755Cell31.leafB ⟨80, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell31.leafLo ⟨80, by decide⟩ i)
      (CT755Cell31.leafHi ⟨80, by decide⟩ i))
    (fun i => halfQ (CT755Cell31.leafLo ⟨80, by decide⟩ i)
      (CT755Cell31.leafHi ⟨80, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5732 (main, cell 31 pos 81): `deltaX > 0` on the leaf box. -/
theorem dxp_5732 (x : Fin 6 → ℝ)
    (hx : (CT755Cell31.leafB ⟨81, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell31.leafLo ⟨81, by decide⟩ i)
      (CT755Cell31.leafHi ⟨81, by decide⟩ i))
    (fun i => halfQ (CT755Cell31.leafLo ⟨81, by decide⟩ i)
      (CT755Cell31.leafHi ⟨81, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5733 (main, cell 31 pos 82): `deltaX > 0` on the leaf box. -/
theorem dxp_5733 (x : Fin 6 → ℝ)
    (hx : (CT755Cell31.leafB ⟨82, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell31.leafLo ⟨82, by decide⟩ i)
      (CT755Cell31.leafHi ⟨82, by decide⟩ i))
    (fun i => halfQ (CT755Cell31.leafLo ⟨82, by decide⟩ i)
      (CT755Cell31.leafHi ⟨82, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5734 (main, cell 31 pos 83): `deltaX > 0` on the leaf box. -/
theorem dxp_5734 (x : Fin 6 → ℝ)
    (hx : (CT755Cell31.leafB ⟨83, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell31.leafLo ⟨83, by decide⟩ i)
      (CT755Cell31.leafHi ⟨83, by decide⟩ i))
    (fun i => halfQ (CT755Cell31.leafLo ⟨83, by decide⟩ i)
      (CT755Cell31.leafHi ⟨83, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5735 (main, cell 31 pos 84): `deltaX > 0` on the leaf box. -/
theorem dxp_5735 (x : Fin 6 → ℝ)
    (hx : (CT755Cell31.leafB ⟨84, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell31.leafLo ⟨84, by decide⟩ i)
      (CT755Cell31.leafHi ⟨84, by decide⟩ i))
    (fun i => halfQ (CT755Cell31.leafLo ⟨84, by decide⟩ i)
      (CT755Cell31.leafHi ⟨84, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5736 (main, cell 31 pos 85): `deltaX > 0` on the leaf box. -/
theorem dxp_5736 (x : Fin 6 → ℝ)
    (hx : (CT755Cell31.leafB ⟨85, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell31.leafLo ⟨85, by decide⟩ i)
      (CT755Cell31.leafHi ⟨85, by decide⟩ i))
    (fun i => halfQ (CT755Cell31.leafLo ⟨85, by decide⟩ i)
      (CT755Cell31.leafHi ⟨85, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5737 (main, cell 31 pos 86): `deltaX > 0` on the leaf box. -/
theorem dxp_5737 (x : Fin 6 → ℝ)
    (hx : (CT755Cell31.leafB ⟨86, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell31.leafLo ⟨86, by decide⟩ i)
      (CT755Cell31.leafHi ⟨86, by decide⟩ i))
    (fun i => halfQ (CT755Cell31.leafLo ⟨86, by decide⟩ i)
      (CT755Cell31.leafHi ⟨86, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- The cell leaves as one dispatch. -/
theorem all_leaves (j : Fin 87) : ∀ x : Fin 6 → ℝ,
    (CT755Cell31.leafB j).mem x → SB755.P x := by
  intro x hx
  fin_cases j
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell31.leafLo ⟨0, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨0, by decide⟩ i)
        (hx i).1)
      (dxp_5651 x hx)
      (P2LmainB112.L5651.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell31.leafLo ⟨1, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨1, by decide⟩ i)
        (hx i).1)
      (dxp_5652 x hx)
      (P2LmainB112.L5652.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell31.leafLo ⟨2, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨2, by decide⟩ i)
        (hx i).1)
      (dxp_5653 x hx)
      (P2LmainB112.L5653.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell31.leafLo ⟨3, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨3, by decide⟩ i)
        (hx i).1)
      (dxp_5654 x hx)
      (P2LmainB112.L5654.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell31.leafLo ⟨4, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨4, by decide⟩ i)
        (hx i).1)
      (dxp_5655 x hx)
      (P2LmainB112.L5655.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell31.leafLo ⟨5, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨5, by decide⟩ i)
        (hx i).1)
      (dxp_5656 x hx)
      (P2LmainB112.L5656.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell31.leafLo ⟨6, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨6, by decide⟩ i)
        (hx i).1)
      (dxp_5657 x hx)
      (P2LmainB112.L5657.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell31.leafLo ⟨7, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨7, by decide⟩ i)
        (hx i).1)
      (dxp_5658 x hx)
      (P2LmainB112.L5658.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell31.leafLo ⟨8, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨8, by decide⟩ i)
        (hx i).1)
      (dxp_5659 x hx)
      (P2LmainB112.L5659.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell31.leafLo ⟨9, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨9, by decide⟩ i)
        (hx i).1)
      (dxp_5660 x hx)
      (P2LmainB112.L5660.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell31.leafLo ⟨10, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨10, by decide⟩ i)
        (hx i).1)
      (dxp_5661 x hx)
      (P2LmainB112.L5661.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell31.leafLo ⟨11, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨11, by decide⟩ i)
        (hx i).1)
      (dxp_5662 x hx)
      (P2LmainB112.L5662.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L5663.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell31.leafLo ⟨13, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨13, by decide⟩ i)
        (hx i).1)
      (dxp_5664 x hx)
      (P2LmainB112.L5664.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L5665.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L5666.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell31.leafLo ⟨16, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨16, by decide⟩ i)
        (hx i).1)
      (dxp_5667 x hx)
      (P2LmainB113.L5667.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell31.leafLo ⟨17, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨17, by decide⟩ i)
        (hx i).1)
      (dxp_5668 x hx)
      (P2LmainB113.L5668.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L5669.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell31.leafLo ⟨19, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨19, by decide⟩ i)
        (hx i).1)
      (dxp_5670 x hx)
      (P2LmainB113.L5670.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell31.leafLo ⟨20, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨20, by decide⟩ i)
        (hx i).1)
      (dxp_5671 x hx)
      (P2LmainB113.L5671.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell31.leafLo ⟨21, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨21, by decide⟩ i)
        (hx i).1)
      (dxp_5672 x hx)
      (P2LmainB113.L5672.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell31.leafLo ⟨22, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨22, by decide⟩ i)
        (hx i).1)
      (dxp_5673 x hx)
      (P2LmainB113.L5673.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell31.leafLo ⟨23, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨23, by decide⟩ i)
        (hx i).1)
      (dxp_5674 x hx)
      (P2LmainB113.L5674.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell31.leafLo ⟨24, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨24, by decide⟩ i)
        (hx i).1)
      (dxp_5675 x hx)
      (P2LmainB113.L5675.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell31.leafLo ⟨25, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨25, by decide⟩ i)
        (hx i).1)
      (dxp_5676 x hx)
      (P2LmainB113.L5676.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell31.leafLo ⟨26, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨26, by decide⟩ i)
        (hx i).1)
      (dxp_5677 x hx)
      (P2LmainB113.L5677.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell31.leafLo ⟨27, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨27, by decide⟩ i)
        (hx i).1)
      (dxp_5678 x hx)
      (P2LmainB113.L5678.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell31.leafLo ⟨28, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨28, by decide⟩ i)
        (hx i).1)
      (dxp_5679 x hx)
      (P2LmainB113.L5679.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell31.leafLo ⟨29, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨29, by decide⟩ i)
        (hx i).1)
      (dxp_5680 x hx)
      (P2LmainB113.L5680.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell31.leafLo ⟨30, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨30, by decide⟩ i)
        (hx i).1)
      (dxp_5681 x hx)
      (P2LmainB113.L5681.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell31.leafLo ⟨31, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨31, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L5682.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell31.leafLo ⟨32, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨32, by decide⟩ i)
        (hx i).1)
      (dxp_5683 x hx)
      (P2LmainB113.L5683.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell31.leafLo ⟨33, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨33, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L5684.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell31.leafLo ⟨34, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨34, by decide⟩ i)
        (hx i).1)
      (dxp_5685 x hx)
      (P2LmainB113.L5685.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell31.leafLo ⟨35, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨35, by decide⟩ i)
        (hx i).1)
      (dxp_5686 x hx)
      (P2LmainB113.L5686.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell31.leafLo ⟨36, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨36, by decide⟩ i)
        (hx i).1)
      (dxp_5687 x hx)
      (P2LmainB113.L5687.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell31.leafLo ⟨37, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨37, by decide⟩ i)
        (hx i).1)
      (dxp_5688 x hx)
      (P2LmainB113.L5688.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell31.leafLo ⟨38, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨38, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L5689.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell31.leafLo ⟨39, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨39, by decide⟩ i)
        (hx i).1)
      (dxp_5690 x hx)
      (P2LmainB113.L5690.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell31.leafLo ⟨40, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨40, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L5691.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell31.leafLo ⟨41, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨41, by decide⟩ i)
        (hx i).1)
      (dxp_5692 x hx)
      (P2LmainB113.L5692.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell31.leafLo ⟨42, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨42, by decide⟩ i)
        (hx i).1)
      (dxp_5693 x hx)
      (P2LmainB113.L5693.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell31.leafLo ⟨43, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨43, by decide⟩ i)
        (hx i).1)
      (dxp_5694 x hx)
      (P2LmainB113.L5694.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell31.leafLo ⟨44, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨44, by decide⟩ i)
        (hx i).1)
      (dxp_5695 x hx)
      (P2LmainB113.L5695.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell31.leafLo ⟨45, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨45, by decide⟩ i)
        (hx i).1)
      (dxp_5696 x hx)
      (P2LmainB113.L5696.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell31.leafLo ⟨46, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨46, by decide⟩ i)
        (hx i).1)
      (dxp_5697 x hx)
      (P2LmainB114.L5697.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell31.leafLo ⟨47, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨47, by decide⟩ i)
        (hx i).1)
      (dxp_5698 x hx)
      (P2LmainB114.L5698.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell31.leafLo ⟨48, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨48, by decide⟩ i)
        (hx i).1)
      (dxp_5699 x hx)
      (P2LmainB114.L5699.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell31.leafLo ⟨49, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨49, by decide⟩ i)
        (hx i).1)
      (dxp_5700 x hx)
      (P2LmainB114.L5700.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell31.leafLo ⟨50, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨50, by decide⟩ i)
        (hx i).1)
      (dxp_5701 x hx)
      (P2LmainB114.L5701.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell31.leafLo ⟨51, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨51, by decide⟩ i)
        (hx i).1)
      (dxp_5702 x hx)
      (P2LmainB114.L5702.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell31.leafLo ⟨52, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨52, by decide⟩ i)
        (hx i).1)
      (dxp_5703 x hx)
      (P2LmainB114.L5703.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell31.leafLo ⟨53, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨53, by decide⟩ i)
        (hx i).1)
      (dxp_5704 x hx)
      (P2LmainB114.L5704.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell31.leafLo ⟨54, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨54, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L5705.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell31.leafLo ⟨55, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨55, by decide⟩ i)
        (hx i).1)
      (dxp_5706 x hx)
      (P2LmainB114.L5706.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell31.leafLo ⟨56, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨56, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L5707.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell31.leafLo ⟨57, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨57, by decide⟩ i)
        (hx i).1)
      (dxp_5708 x hx)
      (P2LmainB114.L5708.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell31.leafLo ⟨58, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨58, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L5709.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell31.leafLo ⟨59, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨59, by decide⟩ i)
        (hx i).1)
      (dxp_5710 x hx)
      (P2LmainB114.L5710.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell31.leafLo ⟨60, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨60, by decide⟩ i)
        (hx i).1)
      (dxp_5711 x hx)
      (P2LmainB114.L5711.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell31.leafLo ⟨61, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨61, by decide⟩ i)
        (hx i).1)
      (dxp_5712 x hx)
      (P2LmainB114.L5712.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell31.leafLo ⟨62, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨62, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L5713.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell31.leafLo ⟨63, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨63, by decide⟩ i)
        (hx i).1)
      (dxp_5714 x hx)
      (P2LmainB114.L5714.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell31.leafLo ⟨64, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨64, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L5715.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell31.leafLo ⟨65, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨65, by decide⟩ i)
        (hx i).1)
      (dxp_5716 x hx)
      (P2LmainB114.L5716.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell31.leafLo ⟨66, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨66, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L5717.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell31.leafLo ⟨67, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨67, by decide⟩ i)
        (hx i).1)
      (dxp_5718 x hx)
      (P2LmainB114.L5718.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell31.leafLo ⟨68, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨68, by decide⟩ i)
        (hx i).1)
      (dxp_5719 x hx)
      (P2LmainB114.L5719.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell31.leafLo ⟨69, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨69, by decide⟩ i)
        (hx i).1)
      (dxp_5720 x hx)
      (P2LmainB114.L5720.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell31.leafLo ⟨70, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨70, by decide⟩ i)
        (hx i).1)
      (dxp_5721 x hx)
      (P2LmainB114.L5721.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell31.leafLo ⟨71, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨71, by decide⟩ i)
        (hx i).1)
      (dxp_5722 x hx)
      (P2LmainB114.L5722.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell31.leafLo ⟨72, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨72, by decide⟩ i)
        (hx i).1)
      (dxp_5723 x hx)
      (P2LmainB114.L5723.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell31.leafLo ⟨73, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨73, by decide⟩ i)
        (hx i).1)
      (dxp_5724 x hx)
      (P2LmainB114.L5724.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell31.leafLo ⟨74, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨74, by decide⟩ i)
        (hx i).1)
      (dxp_5725 x hx)
      (P2LmainB114.L5725.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell31.leafLo ⟨75, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨75, by decide⟩ i)
        (hx i).1)
      (dxp_5726 x hx)
      (P2LmainB114.L5726.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell31.leafLo ⟨76, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨76, by decide⟩ i)
        (hx i).1)
      (dxp_5727 x hx)
      (P2LmainB114.L5727.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell31.leafLo ⟨77, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨77, by decide⟩ i)
        (hx i).1)
      (dxp_5728 x hx)
      (P2LmainB115.L5728.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell31.leafLo ⟨78, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨78, by decide⟩ i)
        (hx i).1)
      (dxp_5729 x hx)
      (P2LmainB115.L5729.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell31.leafLo ⟨79, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨79, by decide⟩ i)
        (hx i).1)
      (dxp_5730 x hx)
      (P2LmainB115.L5730.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell31.leafLo ⟨80, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨80, by decide⟩ i)
        (hx i).1)
      (dxp_5731 x hx)
      (P2LmainB115.L5731.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell31.leafLo ⟨81, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨81, by decide⟩ i)
        (hx i).1)
      (dxp_5732 x hx)
      (P2LmainB115.L5732.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell31.leafLo ⟨82, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨82, by decide⟩ i)
        (hx i).1)
      (dxp_5733 x hx)
      (P2LmainB115.L5733.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell31.leafLo ⟨83, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨83, by decide⟩ i)
        (hx i).1)
      (dxp_5734 x hx)
      (P2LmainB115.L5734.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell31.leafLo ⟨84, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨84, by decide⟩ i)
        (hx i).1)
      (dxp_5735 x hx)
      (P2LmainB115.L5735.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell31.leafLo ⟨85, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨85, by decide⟩ i)
        (hx i).1)
      (dxp_5736 x hx)
      (P2LmainB115.L5736.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell31.leafLo ⟨86, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨86, by decide⟩ i)
        (hx i).1)
      (dxp_5737 x hx)
      (P2LmainB115.L5737.target_pos x hx)

/-- **Cell cover**: the whole cell box satisfies the cover predicate. -/
theorem cell_cover (x : Fin 6 → ℝ) (hx : (SB755.cellBox 31).mem x) :
    SB755.P x :=
  CT755Cell31.coverTree_covers (fun j => all_leaves j) x hx

end

#print axioms cell_cover

end RT755Cell31
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
