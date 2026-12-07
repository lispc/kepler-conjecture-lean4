/-
P2RT9 — lane `t11-222-land-w1` (2026-12-06).

Cell 9: 62 leaves (main:42, c135:20).
Per-leaf disjunct dispatch + the cell cover through `CT755Cell9.coverTree`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.DeltaXTaylor
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Disj
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc135B4
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB23
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB24

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot755
namespace RT755Cell9

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero toQ_lt toQ_dZero)

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section

/-- Every cell leaf box has a strictly positive lower corner. -/
theorem leafLo_pos (j : Fin 62) (i : Fin 6) :
    (0 : ℚ) < ((CT755Cell9.leafLo j i).toQ) := by
  have h : (dZero.lt (CT755Cell9.leafLo j i)) = true := by
    revert j i
    decide +kernel
  have h2 := (toQ_lt dZero (CT755Cell9.leafLo j i)).mp h
  rwa [toQ_dZero] at h2

/-- Leaf 1681 (main, cell 9 pos 1): `deltaX > 0` on the leaf box. -/
theorem dxp_1681 (x : Fin 6 → ℝ)
    (hx : (CT755Cell9.leafB ⟨1, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell9.leafLo ⟨1, by decide⟩ i)
      (CT755Cell9.leafHi ⟨1, by decide⟩ i))
    (fun i => halfQ (CT755Cell9.leafLo ⟨1, by decide⟩ i)
      (CT755Cell9.leafHi ⟨1, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1683 (main, cell 9 pos 3): `deltaX > 0` on the leaf box. -/
theorem dxp_1683 (x : Fin 6 → ℝ)
    (hx : (CT755Cell9.leafB ⟨3, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell9.leafLo ⟨3, by decide⟩ i)
      (CT755Cell9.leafHi ⟨3, by decide⟩ i))
    (fun i => halfQ (CT755Cell9.leafLo ⟨3, by decide⟩ i)
      (CT755Cell9.leafHi ⟨3, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1684 (main, cell 9 pos 4): `deltaX > 0` on the leaf box. -/
theorem dxp_1684 (x : Fin 6 → ℝ)
    (hx : (CT755Cell9.leafB ⟨4, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell9.leafLo ⟨4, by decide⟩ i)
      (CT755Cell9.leafHi ⟨4, by decide⟩ i))
    (fun i => halfQ (CT755Cell9.leafLo ⟨4, by decide⟩ i)
      (CT755Cell9.leafHi ⟨4, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1685 (main, cell 9 pos 5): `deltaX > 0` on the leaf box. -/
theorem dxp_1685 (x : Fin 6 → ℝ)
    (hx : (CT755Cell9.leafB ⟨5, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell9.leafLo ⟨5, by decide⟩ i)
      (CT755Cell9.leafHi ⟨5, by decide⟩ i))
    (fun i => halfQ (CT755Cell9.leafLo ⟨5, by decide⟩ i)
      (CT755Cell9.leafHi ⟨5, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1686 (main, cell 9 pos 6): `deltaX > 0` on the leaf box. -/
theorem dxp_1686 (x : Fin 6 → ℝ)
    (hx : (CT755Cell9.leafB ⟨6, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell9.leafLo ⟨6, by decide⟩ i)
      (CT755Cell9.leafHi ⟨6, by decide⟩ i))
    (fun i => halfQ (CT755Cell9.leafLo ⟨6, by decide⟩ i)
      (CT755Cell9.leafHi ⟨6, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1688 (main, cell 9 pos 8): `deltaX > 0` on the leaf box. -/
theorem dxp_1688 (x : Fin 6 → ℝ)
    (hx : (CT755Cell9.leafB ⟨8, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell9.leafLo ⟨8, by decide⟩ i)
      (CT755Cell9.leafHi ⟨8, by decide⟩ i))
    (fun i => halfQ (CT755Cell9.leafLo ⟨8, by decide⟩ i)
      (CT755Cell9.leafHi ⟨8, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1690 (main, cell 9 pos 10): `deltaX > 0` on the leaf box. -/
theorem dxp_1690 (x : Fin 6 → ℝ)
    (hx : (CT755Cell9.leafB ⟨10, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell9.leafLo ⟨10, by decide⟩ i)
      (CT755Cell9.leafHi ⟨10, by decide⟩ i))
    (fun i => halfQ (CT755Cell9.leafLo ⟨10, by decide⟩ i)
      (CT755Cell9.leafHi ⟨10, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1691 (main, cell 9 pos 11): `deltaX > 0` on the leaf box. -/
theorem dxp_1691 (x : Fin 6 → ℝ)
    (hx : (CT755Cell9.leafB ⟨11, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell9.leafLo ⟨11, by decide⟩ i)
      (CT755Cell9.leafHi ⟨11, by decide⟩ i))
    (fun i => halfQ (CT755Cell9.leafLo ⟨11, by decide⟩ i)
      (CT755Cell9.leafHi ⟨11, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1694 (main, cell 9 pos 14): `deltaX > 0` on the leaf box. -/
theorem dxp_1694 (x : Fin 6 → ℝ)
    (hx : (CT755Cell9.leafB ⟨14, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell9.leafLo ⟨14, by decide⟩ i)
      (CT755Cell9.leafHi ⟨14, by decide⟩ i))
    (fun i => halfQ (CT755Cell9.leafLo ⟨14, by decide⟩ i)
      (CT755Cell9.leafHi ⟨14, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1696 (main, cell 9 pos 16): `deltaX > 0` on the leaf box. -/
theorem dxp_1696 (x : Fin 6 → ℝ)
    (hx : (CT755Cell9.leafB ⟨16, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell9.leafLo ⟨16, by decide⟩ i)
      (CT755Cell9.leafHi ⟨16, by decide⟩ i))
    (fun i => halfQ (CT755Cell9.leafLo ⟨16, by decide⟩ i)
      (CT755Cell9.leafHi ⟨16, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1699 (main, cell 9 pos 19): `deltaX > 0` on the leaf box. -/
theorem dxp_1699 (x : Fin 6 → ℝ)
    (hx : (CT755Cell9.leafB ⟨19, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell9.leafLo ⟨19, by decide⟩ i)
      (CT755Cell9.leafHi ⟨19, by decide⟩ i))
    (fun i => halfQ (CT755Cell9.leafLo ⟨19, by decide⟩ i)
      (CT755Cell9.leafHi ⟨19, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1701 (main, cell 9 pos 21): `deltaX > 0` on the leaf box. -/
theorem dxp_1701 (x : Fin 6 → ℝ)
    (hx : (CT755Cell9.leafB ⟨21, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell9.leafLo ⟨21, by decide⟩ i)
      (CT755Cell9.leafHi ⟨21, by decide⟩ i))
    (fun i => halfQ (CT755Cell9.leafLo ⟨21, by decide⟩ i)
      (CT755Cell9.leafHi ⟨21, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1703 (main, cell 9 pos 23): `deltaX > 0` on the leaf box. -/
theorem dxp_1703 (x : Fin 6 → ℝ)
    (hx : (CT755Cell9.leafB ⟨23, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell9.leafLo ⟨23, by decide⟩ i)
      (CT755Cell9.leafHi ⟨23, by decide⟩ i))
    (fun i => halfQ (CT755Cell9.leafLo ⟨23, by decide⟩ i)
      (CT755Cell9.leafHi ⟨23, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1705 (main, cell 9 pos 25): `deltaX > 0` on the leaf box. -/
theorem dxp_1705 (x : Fin 6 → ℝ)
    (hx : (CT755Cell9.leafB ⟨25, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell9.leafLo ⟨25, by decide⟩ i)
      (CT755Cell9.leafHi ⟨25, by decide⟩ i))
    (fun i => halfQ (CT755Cell9.leafLo ⟨25, by decide⟩ i)
      (CT755Cell9.leafHi ⟨25, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1706 (main, cell 9 pos 26): `deltaX > 0` on the leaf box. -/
theorem dxp_1706 (x : Fin 6 → ℝ)
    (hx : (CT755Cell9.leafB ⟨26, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell9.leafLo ⟨26, by decide⟩ i)
      (CT755Cell9.leafHi ⟨26, by decide⟩ i))
    (fun i => halfQ (CT755Cell9.leafLo ⟨26, by decide⟩ i)
      (CT755Cell9.leafHi ⟨26, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1707 (main, cell 9 pos 27): `deltaX > 0` on the leaf box. -/
theorem dxp_1707 (x : Fin 6 → ℝ)
    (hx : (CT755Cell9.leafB ⟨27, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell9.leafLo ⟨27, by decide⟩ i)
      (CT755Cell9.leafHi ⟨27, by decide⟩ i))
    (fun i => halfQ (CT755Cell9.leafLo ⟨27, by decide⟩ i)
      (CT755Cell9.leafHi ⟨27, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1708 (main, cell 9 pos 28): `deltaX > 0` on the leaf box. -/
theorem dxp_1708 (x : Fin 6 → ℝ)
    (hx : (CT755Cell9.leafB ⟨28, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell9.leafLo ⟨28, by decide⟩ i)
      (CT755Cell9.leafHi ⟨28, by decide⟩ i))
    (fun i => halfQ (CT755Cell9.leafLo ⟨28, by decide⟩ i)
      (CT755Cell9.leafHi ⟨28, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1709 (main, cell 9 pos 29): `deltaX > 0` on the leaf box. -/
theorem dxp_1709 (x : Fin 6 → ℝ)
    (hx : (CT755Cell9.leafB ⟨29, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell9.leafLo ⟨29, by decide⟩ i)
      (CT755Cell9.leafHi ⟨29, by decide⟩ i))
    (fun i => halfQ (CT755Cell9.leafLo ⟨29, by decide⟩ i)
      (CT755Cell9.leafHi ⟨29, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1711 (main, cell 9 pos 31): `deltaX > 0` on the leaf box. -/
theorem dxp_1711 (x : Fin 6 → ℝ)
    (hx : (CT755Cell9.leafB ⟨31, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell9.leafLo ⟨31, by decide⟩ i)
      (CT755Cell9.leafHi ⟨31, by decide⟩ i))
    (fun i => halfQ (CT755Cell9.leafLo ⟨31, by decide⟩ i)
      (CT755Cell9.leafHi ⟨31, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1713 (main, cell 9 pos 33): `deltaX > 0` on the leaf box. -/
theorem dxp_1713 (x : Fin 6 → ℝ)
    (hx : (CT755Cell9.leafB ⟨33, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell9.leafLo ⟨33, by decide⟩ i)
      (CT755Cell9.leafHi ⟨33, by decide⟩ i))
    (fun i => halfQ (CT755Cell9.leafLo ⟨33, by decide⟩ i)
      (CT755Cell9.leafHi ⟨33, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1714 (main, cell 9 pos 34): `deltaX > 0` on the leaf box. -/
theorem dxp_1714 (x : Fin 6 → ℝ)
    (hx : (CT755Cell9.leafB ⟨34, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell9.leafLo ⟨34, by decide⟩ i)
      (CT755Cell9.leafHi ⟨34, by decide⟩ i))
    (fun i => halfQ (CT755Cell9.leafLo ⟨34, by decide⟩ i)
      (CT755Cell9.leafHi ⟨34, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1717 (main, cell 9 pos 37): `deltaX > 0` on the leaf box. -/
theorem dxp_1717 (x : Fin 6 → ℝ)
    (hx : (CT755Cell9.leafB ⟨37, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell9.leafLo ⟨37, by decide⟩ i)
      (CT755Cell9.leafHi ⟨37, by decide⟩ i))
    (fun i => halfQ (CT755Cell9.leafLo ⟨37, by decide⟩ i)
      (CT755Cell9.leafHi ⟨37, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1719 (main, cell 9 pos 39): `deltaX > 0` on the leaf box. -/
theorem dxp_1719 (x : Fin 6 → ℝ)
    (hx : (CT755Cell9.leafB ⟨39, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell9.leafLo ⟨39, by decide⟩ i)
      (CT755Cell9.leafHi ⟨39, by decide⟩ i))
    (fun i => halfQ (CT755Cell9.leafLo ⟨39, by decide⟩ i)
      (CT755Cell9.leafHi ⟨39, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1722 (main, cell 9 pos 42): `deltaX > 0` on the leaf box. -/
theorem dxp_1722 (x : Fin 6 → ℝ)
    (hx : (CT755Cell9.leafB ⟨42, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell9.leafLo ⟨42, by decide⟩ i)
      (CT755Cell9.leafHi ⟨42, by decide⟩ i))
    (fun i => halfQ (CT755Cell9.leafLo ⟨42, by decide⟩ i)
      (CT755Cell9.leafHi ⟨42, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1724 (main, cell 9 pos 44): `deltaX > 0` on the leaf box. -/
theorem dxp_1724 (x : Fin 6 → ℝ)
    (hx : (CT755Cell9.leafB ⟨44, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell9.leafLo ⟨44, by decide⟩ i)
      (CT755Cell9.leafHi ⟨44, by decide⟩ i))
    (fun i => halfQ (CT755Cell9.leafLo ⟨44, by decide⟩ i)
      (CT755Cell9.leafHi ⟨44, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1725 (main, cell 9 pos 45): `deltaX > 0` on the leaf box. -/
theorem dxp_1725 (x : Fin 6 → ℝ)
    (hx : (CT755Cell9.leafB ⟨45, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell9.leafLo ⟨45, by decide⟩ i)
      (CT755Cell9.leafHi ⟨45, by decide⟩ i))
    (fun i => halfQ (CT755Cell9.leafLo ⟨45, by decide⟩ i)
      (CT755Cell9.leafHi ⟨45, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1726 (main, cell 9 pos 46): `deltaX > 0` on the leaf box. -/
theorem dxp_1726 (x : Fin 6 → ℝ)
    (hx : (CT755Cell9.leafB ⟨46, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell9.leafLo ⟨46, by decide⟩ i)
      (CT755Cell9.leafHi ⟨46, by decide⟩ i))
    (fun i => halfQ (CT755Cell9.leafLo ⟨46, by decide⟩ i)
      (CT755Cell9.leafHi ⟨46, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1727 (main, cell 9 pos 47): `deltaX > 0` on the leaf box. -/
theorem dxp_1727 (x : Fin 6 → ℝ)
    (hx : (CT755Cell9.leafB ⟨47, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell9.leafLo ⟨47, by decide⟩ i)
      (CT755Cell9.leafHi ⟨47, by decide⟩ i))
    (fun i => halfQ (CT755Cell9.leafLo ⟨47, by decide⟩ i)
      (CT755Cell9.leafHi ⟨47, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1728 (main, cell 9 pos 48): `deltaX > 0` on the leaf box. -/
theorem dxp_1728 (x : Fin 6 → ℝ)
    (hx : (CT755Cell9.leafB ⟨48, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell9.leafLo ⟨48, by decide⟩ i)
      (CT755Cell9.leafHi ⟨48, by decide⟩ i))
    (fun i => halfQ (CT755Cell9.leafLo ⟨48, by decide⟩ i)
      (CT755Cell9.leafHi ⟨48, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1729 (main, cell 9 pos 49): `deltaX > 0` on the leaf box. -/
theorem dxp_1729 (x : Fin 6 → ℝ)
    (hx : (CT755Cell9.leafB ⟨49, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell9.leafLo ⟨49, by decide⟩ i)
      (CT755Cell9.leafHi ⟨49, by decide⟩ i))
    (fun i => halfQ (CT755Cell9.leafLo ⟨49, by decide⟩ i)
      (CT755Cell9.leafHi ⟨49, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1730 (main, cell 9 pos 50): `deltaX > 0` on the leaf box. -/
theorem dxp_1730 (x : Fin 6 → ℝ)
    (hx : (CT755Cell9.leafB ⟨50, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell9.leafLo ⟨50, by decide⟩ i)
      (CT755Cell9.leafHi ⟨50, by decide⟩ i))
    (fun i => halfQ (CT755Cell9.leafLo ⟨50, by decide⟩ i)
      (CT755Cell9.leafHi ⟨50, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1731 (main, cell 9 pos 51): `deltaX > 0` on the leaf box. -/
theorem dxp_1731 (x : Fin 6 → ℝ)
    (hx : (CT755Cell9.leafB ⟨51, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell9.leafLo ⟨51, by decide⟩ i)
      (CT755Cell9.leafHi ⟨51, by decide⟩ i))
    (fun i => halfQ (CT755Cell9.leafLo ⟨51, by decide⟩ i)
      (CT755Cell9.leafHi ⟨51, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1732 (main, cell 9 pos 52): `deltaX > 0` on the leaf box. -/
theorem dxp_1732 (x : Fin 6 → ℝ)
    (hx : (CT755Cell9.leafB ⟨52, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell9.leafLo ⟨52, by decide⟩ i)
      (CT755Cell9.leafHi ⟨52, by decide⟩ i))
    (fun i => halfQ (CT755Cell9.leafLo ⟨52, by decide⟩ i)
      (CT755Cell9.leafHi ⟨52, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1733 (main, cell 9 pos 53): `deltaX > 0` on the leaf box. -/
theorem dxp_1733 (x : Fin 6 → ℝ)
    (hx : (CT755Cell9.leafB ⟨53, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell9.leafLo ⟨53, by decide⟩ i)
      (CT755Cell9.leafHi ⟨53, by decide⟩ i))
    (fun i => halfQ (CT755Cell9.leafLo ⟨53, by decide⟩ i)
      (CT755Cell9.leafHi ⟨53, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1734 (main, cell 9 pos 54): `deltaX > 0` on the leaf box. -/
theorem dxp_1734 (x : Fin 6 → ℝ)
    (hx : (CT755Cell9.leafB ⟨54, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell9.leafLo ⟨54, by decide⟩ i)
      (CT755Cell9.leafHi ⟨54, by decide⟩ i))
    (fun i => halfQ (CT755Cell9.leafLo ⟨54, by decide⟩ i)
      (CT755Cell9.leafHi ⟨54, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1735 (main, cell 9 pos 55): `deltaX > 0` on the leaf box. -/
theorem dxp_1735 (x : Fin 6 → ℝ)
    (hx : (CT755Cell9.leafB ⟨55, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell9.leafLo ⟨55, by decide⟩ i)
      (CT755Cell9.leafHi ⟨55, by decide⟩ i))
    (fun i => halfQ (CT755Cell9.leafLo ⟨55, by decide⟩ i)
      (CT755Cell9.leafHi ⟨55, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1736 (main, cell 9 pos 56): `deltaX > 0` on the leaf box. -/
theorem dxp_1736 (x : Fin 6 → ℝ)
    (hx : (CT755Cell9.leafB ⟨56, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell9.leafLo ⟨56, by decide⟩ i)
      (CT755Cell9.leafHi ⟨56, by decide⟩ i))
    (fun i => halfQ (CT755Cell9.leafLo ⟨56, by decide⟩ i)
      (CT755Cell9.leafHi ⟨56, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1737 (main, cell 9 pos 57): `deltaX > 0` on the leaf box. -/
theorem dxp_1737 (x : Fin 6 → ℝ)
    (hx : (CT755Cell9.leafB ⟨57, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell9.leafLo ⟨57, by decide⟩ i)
      (CT755Cell9.leafHi ⟨57, by decide⟩ i))
    (fun i => halfQ (CT755Cell9.leafLo ⟨57, by decide⟩ i)
      (CT755Cell9.leafHi ⟨57, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1738 (main, cell 9 pos 58): `deltaX > 0` on the leaf box. -/
theorem dxp_1738 (x : Fin 6 → ℝ)
    (hx : (CT755Cell9.leafB ⟨58, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell9.leafLo ⟨58, by decide⟩ i)
      (CT755Cell9.leafHi ⟨58, by decide⟩ i))
    (fun i => halfQ (CT755Cell9.leafLo ⟨58, by decide⟩ i)
      (CT755Cell9.leafHi ⟨58, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1739 (main, cell 9 pos 59): `deltaX > 0` on the leaf box. -/
theorem dxp_1739 (x : Fin 6 → ℝ)
    (hx : (CT755Cell9.leafB ⟨59, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell9.leafLo ⟨59, by decide⟩ i)
      (CT755Cell9.leafHi ⟨59, by decide⟩ i))
    (fun i => halfQ (CT755Cell9.leafLo ⟨59, by decide⟩ i)
      (CT755Cell9.leafHi ⟨59, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1740 (main, cell 9 pos 60): `deltaX > 0` on the leaf box. -/
theorem dxp_1740 (x : Fin 6 → ℝ)
    (hx : (CT755Cell9.leafB ⟨60, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell9.leafLo ⟨60, by decide⟩ i)
      (CT755Cell9.leafHi ⟨60, by decide⟩ i))
    (fun i => halfQ (CT755Cell9.leafLo ⟨60, by decide⟩ i)
      (CT755Cell9.leafHi ⟨60, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1741 (main, cell 9 pos 61): `deltaX > 0` on the leaf box. -/
theorem dxp_1741 (x : Fin 6 → ℝ)
    (hx : (CT755Cell9.leafB ⟨61, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell9.leafLo ⟨61, by decide⟩ i)
      (CT755Cell9.leafHi ⟨61, by decide⟩ i))
    (fun i => halfQ (CT755Cell9.leafLo ⟨61, by decide⟩ i)
      (CT755Cell9.leafHi ⟨61, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- The cell leaves as one dispatch. -/
theorem all_leaves (j : Fin 62) : ∀ x : Fin 6 → ℝ,
    (CT755Cell9.leafB j).mem x → SB755.P x := by
  intro x hx
  fin_cases j
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell9.leafLo ⟨0, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨0, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B4.L1680.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell9.leafLo ⟨1, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨1, by decide⟩ i)
        (hx i).1)
      (dxp_1681 x hx)
      (P2LmainB23.L1681.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell9.leafLo ⟨2, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨2, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B4.L1682.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell9.leafLo ⟨3, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨3, by decide⟩ i)
        (hx i).1)
      (dxp_1683 x hx)
      (P2LmainB23.L1683.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell9.leafLo ⟨4, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨4, by decide⟩ i)
        (hx i).1)
      (dxp_1684 x hx)
      (P2LmainB23.L1684.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell9.leafLo ⟨5, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨5, by decide⟩ i)
        (hx i).1)
      (dxp_1685 x hx)
      (P2LmainB23.L1685.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell9.leafLo ⟨6, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨6, by decide⟩ i)
        (hx i).1)
      (dxp_1686 x hx)
      (P2LmainB23.L1686.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell9.leafLo ⟨7, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨7, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B4.L1687.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell9.leafLo ⟨8, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨8, by decide⟩ i)
        (hx i).1)
      (dxp_1688 x hx)
      (P2LmainB23.L1688.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell9.leafLo ⟨9, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨9, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B4.L1689.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell9.leafLo ⟨10, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨10, by decide⟩ i)
        (hx i).1)
      (dxp_1690 x hx)
      (P2LmainB23.L1690.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell9.leafLo ⟨11, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨11, by decide⟩ i)
        (hx i).1)
      (dxp_1691 x hx)
      (P2LmainB23.L1691.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell9.leafLo ⟨12, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨12, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B4.L1692.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell9.leafLo ⟨13, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨13, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B4.L1693.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell9.leafLo ⟨14, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨14, by decide⟩ i)
        (hx i).1)
      (dxp_1694 x hx)
      (P2LmainB23.L1694.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell9.leafLo ⟨15, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨15, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B4.L1695.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell9.leafLo ⟨16, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨16, by decide⟩ i)
        (hx i).1)
      (dxp_1696 x hx)
      (P2LmainB23.L1696.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell9.leafLo ⟨17, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨17, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B4.L1697.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell9.leafLo ⟨18, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨18, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B4.L1698.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell9.leafLo ⟨19, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨19, by decide⟩ i)
        (hx i).1)
      (dxp_1699 x hx)
      (P2LmainB23.L1699.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell9.leafLo ⟨20, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨20, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B4.L1700.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell9.leafLo ⟨21, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨21, by decide⟩ i)
        (hx i).1)
      (dxp_1701 x hx)
      (P2LmainB23.L1701.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell9.leafLo ⟨22, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨22, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B4.L1702.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell9.leafLo ⟨23, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨23, by decide⟩ i)
        (hx i).1)
      (dxp_1703 x hx)
      (P2LmainB23.L1703.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell9.leafLo ⟨24, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨24, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B4.L1704.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell9.leafLo ⟨25, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨25, by decide⟩ i)
        (hx i).1)
      (dxp_1705 x hx)
      (P2LmainB23.L1705.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell9.leafLo ⟨26, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨26, by decide⟩ i)
        (hx i).1)
      (dxp_1706 x hx)
      (P2LmainB23.L1706.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell9.leafLo ⟨27, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨27, by decide⟩ i)
        (hx i).1)
      (dxp_1707 x hx)
      (P2LmainB23.L1707.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell9.leafLo ⟨28, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨28, by decide⟩ i)
        (hx i).1)
      (dxp_1708 x hx)
      (P2LmainB23.L1708.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell9.leafLo ⟨29, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨29, by decide⟩ i)
        (hx i).1)
      (dxp_1709 x hx)
      (P2LmainB23.L1709.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell9.leafLo ⟨30, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨30, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B4.L1710.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell9.leafLo ⟨31, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨31, by decide⟩ i)
        (hx i).1)
      (dxp_1711 x hx)
      (P2LmainB23.L1711.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell9.leafLo ⟨32, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨32, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B4.L1712.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell9.leafLo ⟨33, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨33, by decide⟩ i)
        (hx i).1)
      (dxp_1713 x hx)
      (P2LmainB23.L1713.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell9.leafLo ⟨34, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨34, by decide⟩ i)
        (hx i).1)
      (dxp_1714 x hx)
      (P2LmainB24.L1714.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell9.leafLo ⟨35, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨35, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B4.L1715.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell9.leafLo ⟨36, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨36, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B4.L1716.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell9.leafLo ⟨37, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨37, by decide⟩ i)
        (hx i).1)
      (dxp_1717 x hx)
      (P2LmainB24.L1717.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell9.leafLo ⟨38, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨38, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B4.L1718.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell9.leafLo ⟨39, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨39, by decide⟩ i)
        (hx i).1)
      (dxp_1719 x hx)
      (P2LmainB24.L1719.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell9.leafLo ⟨40, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨40, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B4.L1720.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell9.leafLo ⟨41, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨41, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B4.L1721.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell9.leafLo ⟨42, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨42, by decide⟩ i)
        (hx i).1)
      (dxp_1722 x hx)
      (P2LmainB24.L1722.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell9.leafLo ⟨43, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨43, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B4.L1723.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell9.leafLo ⟨44, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨44, by decide⟩ i)
        (hx i).1)
      (dxp_1724 x hx)
      (P2LmainB24.L1724.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell9.leafLo ⟨45, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨45, by decide⟩ i)
        (hx i).1)
      (dxp_1725 x hx)
      (P2LmainB24.L1725.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell9.leafLo ⟨46, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨46, by decide⟩ i)
        (hx i).1)
      (dxp_1726 x hx)
      (P2LmainB24.L1726.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell9.leafLo ⟨47, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨47, by decide⟩ i)
        (hx i).1)
      (dxp_1727 x hx)
      (P2LmainB24.L1727.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell9.leafLo ⟨48, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨48, by decide⟩ i)
        (hx i).1)
      (dxp_1728 x hx)
      (P2LmainB24.L1728.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell9.leafLo ⟨49, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨49, by decide⟩ i)
        (hx i).1)
      (dxp_1729 x hx)
      (P2LmainB24.L1729.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell9.leafLo ⟨50, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨50, by decide⟩ i)
        (hx i).1)
      (dxp_1730 x hx)
      (P2LmainB24.L1730.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell9.leafLo ⟨51, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨51, by decide⟩ i)
        (hx i).1)
      (dxp_1731 x hx)
      (P2LmainB24.L1731.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell9.leafLo ⟨52, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨52, by decide⟩ i)
        (hx i).1)
      (dxp_1732 x hx)
      (P2LmainB24.L1732.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell9.leafLo ⟨53, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨53, by decide⟩ i)
        (hx i).1)
      (dxp_1733 x hx)
      (P2LmainB24.L1733.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell9.leafLo ⟨54, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨54, by decide⟩ i)
        (hx i).1)
      (dxp_1734 x hx)
      (P2LmainB24.L1734.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell9.leafLo ⟨55, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨55, by decide⟩ i)
        (hx i).1)
      (dxp_1735 x hx)
      (P2LmainB24.L1735.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell9.leafLo ⟨56, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨56, by decide⟩ i)
        (hx i).1)
      (dxp_1736 x hx)
      (P2LmainB24.L1736.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell9.leafLo ⟨57, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨57, by decide⟩ i)
        (hx i).1)
      (dxp_1737 x hx)
      (P2LmainB24.L1737.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell9.leafLo ⟨58, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨58, by decide⟩ i)
        (hx i).1)
      (dxp_1738 x hx)
      (P2LmainB24.L1738.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell9.leafLo ⟨59, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨59, by decide⟩ i)
        (hx i).1)
      (dxp_1739 x hx)
      (P2LmainB24.L1739.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell9.leafLo ⟨60, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨60, by decide⟩ i)
        (hx i).1)
      (dxp_1740 x hx)
      (P2LmainB24.L1740.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell9.leafLo ⟨61, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨61, by decide⟩ i)
        (hx i).1)
      (dxp_1741 x hx)
      (P2LmainB24.L1741.target_pos x hx)

/-- **Cell cover**: the whole cell box satisfies the cover predicate. -/
theorem cell_cover (x : Fin 6 → ℝ) (hx : (SB755.cellBox 9).mem x) :
    SB755.P x :=
  CT755Cell9.coverTree_covers (fun j => all_leaves j) x hx

end

#print axioms cell_cover

end RT755Cell9
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
