/-
P2RT8 — lane `t11-222-land-w1` (2026-12-06).

Cell 8: 130 leaves (main:57, c234:1, c126:13, c135:54, s45:5).
Per-leaf disjunct dispatch + the cell cover through `CT755Cell8.coverTree`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.DeltaXTaylor
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Disj
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc126B1
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc135B4
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc234B1
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB20
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB21
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB22
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB23
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Ls45B1

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot755
namespace RT755Cell8

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero toQ_lt toQ_dZero)

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section

/-- Every cell leaf box has a strictly positive lower corner. -/
theorem leafLo_pos (j : Fin 130) (i : Fin 6) :
    (0 : ℚ) < ((CT755Cell8.leafLo j i).toQ) := by
  have h : (dZero.lt (CT755Cell8.leafLo j i)) = true := by
    revert j i
    decide +kernel
  have h2 := (toQ_lt dZero (CT755Cell8.leafLo j i)).mp h
  rwa [toQ_dZero] at h2

/-- Leaf 1567 (main, cell 8 pos 17): `deltaX > 0` on the leaf box. -/
theorem dxp_1567 (x : Fin 6 → ℝ)
    (hx : (CT755Cell8.leafB ⟨17, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell8.leafLo ⟨17, by decide⟩ i)
      (CT755Cell8.leafHi ⟨17, by decide⟩ i))
    (fun i => halfQ (CT755Cell8.leafLo ⟨17, by decide⟩ i)
      (CT755Cell8.leafHi ⟨17, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1569 (main, cell 8 pos 19): `deltaX > 0` on the leaf box. -/
theorem dxp_1569 (x : Fin 6 → ℝ)
    (hx : (CT755Cell8.leafB ⟨19, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell8.leafLo ⟨19, by decide⟩ i)
      (CT755Cell8.leafHi ⟨19, by decide⟩ i))
    (fun i => halfQ (CT755Cell8.leafLo ⟨19, by decide⟩ i)
      (CT755Cell8.leafHi ⟨19, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1572 (main, cell 8 pos 22): `deltaX > 0` on the leaf box. -/
theorem dxp_1572 (x : Fin 6 → ℝ)
    (hx : (CT755Cell8.leafB ⟨22, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell8.leafLo ⟨22, by decide⟩ i)
      (CT755Cell8.leafHi ⟨22, by decide⟩ i))
    (fun i => halfQ (CT755Cell8.leafLo ⟨22, by decide⟩ i)
      (CT755Cell8.leafHi ⟨22, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1574 (main, cell 8 pos 24): `deltaX > 0` on the leaf box. -/
theorem dxp_1574 (x : Fin 6 → ℝ)
    (hx : (CT755Cell8.leafB ⟨24, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell8.leafLo ⟨24, by decide⟩ i)
      (CT755Cell8.leafHi ⟨24, by decide⟩ i))
    (fun i => halfQ (CT755Cell8.leafLo ⟨24, by decide⟩ i)
      (CT755Cell8.leafHi ⟨24, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1575 (main, cell 8 pos 25): `deltaX > 0` on the leaf box. -/
theorem dxp_1575 (x : Fin 6 → ℝ)
    (hx : (CT755Cell8.leafB ⟨25, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell8.leafLo ⟨25, by decide⟩ i)
      (CT755Cell8.leafHi ⟨25, by decide⟩ i))
    (fun i => halfQ (CT755Cell8.leafLo ⟨25, by decide⟩ i)
      (CT755Cell8.leafHi ⟨25, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1577 (main, cell 8 pos 27): `deltaX > 0` on the leaf box. -/
theorem dxp_1577 (x : Fin 6 → ℝ)
    (hx : (CT755Cell8.leafB ⟨27, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell8.leafLo ⟨27, by decide⟩ i)
      (CT755Cell8.leafHi ⟨27, by decide⟩ i))
    (fun i => halfQ (CT755Cell8.leafLo ⟨27, by decide⟩ i)
      (CT755Cell8.leafHi ⟨27, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1579 (main, cell 8 pos 29): `deltaX > 0` on the leaf box. -/
theorem dxp_1579 (x : Fin 6 → ℝ)
    (hx : (CT755Cell8.leafB ⟨29, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell8.leafLo ⟨29, by decide⟩ i)
      (CT755Cell8.leafHi ⟨29, by decide⟩ i))
    (fun i => halfQ (CT755Cell8.leafLo ⟨29, by decide⟩ i)
      (CT755Cell8.leafHi ⟨29, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1580 (main, cell 8 pos 30): `deltaX > 0` on the leaf box. -/
theorem dxp_1580 (x : Fin 6 → ℝ)
    (hx : (CT755Cell8.leafB ⟨30, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell8.leafLo ⟨30, by decide⟩ i)
      (CT755Cell8.leafHi ⟨30, by decide⟩ i))
    (fun i => halfQ (CT755Cell8.leafLo ⟨30, by decide⟩ i)
      (CT755Cell8.leafHi ⟨30, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1581 (main, cell 8 pos 31): `deltaX > 0` on the leaf box. -/
theorem dxp_1581 (x : Fin 6 → ℝ)
    (hx : (CT755Cell8.leafB ⟨31, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell8.leafLo ⟨31, by decide⟩ i)
      (CT755Cell8.leafHi ⟨31, by decide⟩ i))
    (fun i => halfQ (CT755Cell8.leafLo ⟨31, by decide⟩ i)
      (CT755Cell8.leafHi ⟨31, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1583 (main, cell 8 pos 33): `deltaX > 0` on the leaf box. -/
theorem dxp_1583 (x : Fin 6 → ℝ)
    (hx : (CT755Cell8.leafB ⟨33, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell8.leafLo ⟨33, by decide⟩ i)
      (CT755Cell8.leafHi ⟨33, by decide⟩ i))
    (fun i => halfQ (CT755Cell8.leafLo ⟨33, by decide⟩ i)
      (CT755Cell8.leafHi ⟨33, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1584 (main, cell 8 pos 34): `deltaX > 0` on the leaf box. -/
theorem dxp_1584 (x : Fin 6 → ℝ)
    (hx : (CT755Cell8.leafB ⟨34, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell8.leafLo ⟨34, by decide⟩ i)
      (CT755Cell8.leafHi ⟨34, by decide⟩ i))
    (fun i => halfQ (CT755Cell8.leafLo ⟨34, by decide⟩ i)
      (CT755Cell8.leafHi ⟨34, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1585 (main, cell 8 pos 35): `deltaX > 0` on the leaf box. -/
theorem dxp_1585 (x : Fin 6 → ℝ)
    (hx : (CT755Cell8.leafB ⟨35, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell8.leafLo ⟨35, by decide⟩ i)
      (CT755Cell8.leafHi ⟨35, by decide⟩ i))
    (fun i => halfQ (CT755Cell8.leafLo ⟨35, by decide⟩ i)
      (CT755Cell8.leafHi ⟨35, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1586 (main, cell 8 pos 36): `deltaX > 0` on the leaf box. -/
theorem dxp_1586 (x : Fin 6 → ℝ)
    (hx : (CT755Cell8.leafB ⟨36, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell8.leafLo ⟨36, by decide⟩ i)
      (CT755Cell8.leafHi ⟨36, by decide⟩ i))
    (fun i => halfQ (CT755Cell8.leafLo ⟨36, by decide⟩ i)
      (CT755Cell8.leafHi ⟨36, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1587 (main, cell 8 pos 37): `deltaX > 0` on the leaf box. -/
theorem dxp_1587 (x : Fin 6 → ℝ)
    (hx : (CT755Cell8.leafB ⟨37, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell8.leafLo ⟨37, by decide⟩ i)
      (CT755Cell8.leafHi ⟨37, by decide⟩ i))
    (fun i => halfQ (CT755Cell8.leafLo ⟨37, by decide⟩ i)
      (CT755Cell8.leafHi ⟨37, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1588 (main, cell 8 pos 38): `deltaX > 0` on the leaf box. -/
theorem dxp_1588 (x : Fin 6 → ℝ)
    (hx : (CT755Cell8.leafB ⟨38, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell8.leafLo ⟨38, by decide⟩ i)
      (CT755Cell8.leafHi ⟨38, by decide⟩ i))
    (fun i => halfQ (CT755Cell8.leafLo ⟨38, by decide⟩ i)
      (CT755Cell8.leafHi ⟨38, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1589 (main, cell 8 pos 39): `deltaX > 0` on the leaf box. -/
theorem dxp_1589 (x : Fin 6 → ℝ)
    (hx : (CT755Cell8.leafB ⟨39, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell8.leafLo ⟨39, by decide⟩ i)
      (CT755Cell8.leafHi ⟨39, by decide⟩ i))
    (fun i => halfQ (CT755Cell8.leafLo ⟨39, by decide⟩ i)
      (CT755Cell8.leafHi ⟨39, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1592 (main, cell 8 pos 42): `deltaX > 0` on the leaf box. -/
theorem dxp_1592 (x : Fin 6 → ℝ)
    (hx : (CT755Cell8.leafB ⟨42, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell8.leafLo ⟨42, by decide⟩ i)
      (CT755Cell8.leafHi ⟨42, by decide⟩ i))
    (fun i => halfQ (CT755Cell8.leafLo ⟨42, by decide⟩ i)
      (CT755Cell8.leafHi ⟨42, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1594 (main, cell 8 pos 44): `deltaX > 0` on the leaf box. -/
theorem dxp_1594 (x : Fin 6 → ℝ)
    (hx : (CT755Cell8.leafB ⟨44, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell8.leafLo ⟨44, by decide⟩ i)
      (CT755Cell8.leafHi ⟨44, by decide⟩ i))
    (fun i => halfQ (CT755Cell8.leafLo ⟨44, by decide⟩ i)
      (CT755Cell8.leafHi ⟨44, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1597 (main, cell 8 pos 47): `deltaX > 0` on the leaf box. -/
theorem dxp_1597 (x : Fin 6 → ℝ)
    (hx : (CT755Cell8.leafB ⟨47, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell8.leafLo ⟨47, by decide⟩ i)
      (CT755Cell8.leafHi ⟨47, by decide⟩ i))
    (fun i => halfQ (CT755Cell8.leafLo ⟨47, by decide⟩ i)
      (CT755Cell8.leafHi ⟨47, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1598 (main, cell 8 pos 48): `deltaX > 0` on the leaf box. -/
theorem dxp_1598 (x : Fin 6 → ℝ)
    (hx : (CT755Cell8.leafB ⟨48, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell8.leafLo ⟨48, by decide⟩ i)
      (CT755Cell8.leafHi ⟨48, by decide⟩ i))
    (fun i => halfQ (CT755Cell8.leafLo ⟨48, by decide⟩ i)
      (CT755Cell8.leafHi ⟨48, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1604 (main, cell 8 pos 54): `deltaX > 0` on the leaf box. -/
theorem dxp_1604 (x : Fin 6 → ℝ)
    (hx : (CT755Cell8.leafB ⟨54, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell8.leafLo ⟨54, by decide⟩ i)
      (CT755Cell8.leafHi ⟨54, by decide⟩ i))
    (fun i => halfQ (CT755Cell8.leafLo ⟨54, by decide⟩ i)
      (CT755Cell8.leafHi ⟨54, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1609 (main, cell 8 pos 59): `deltaX > 0` on the leaf box. -/
theorem dxp_1609 (x : Fin 6 → ℝ)
    (hx : (CT755Cell8.leafB ⟨59, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell8.leafLo ⟨59, by decide⟩ i)
      (CT755Cell8.leafHi ⟨59, by decide⟩ i))
    (fun i => halfQ (CT755Cell8.leafLo ⟨59, by decide⟩ i)
      (CT755Cell8.leafHi ⟨59, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1611 (main, cell 8 pos 61): `deltaX > 0` on the leaf box. -/
theorem dxp_1611 (x : Fin 6 → ℝ)
    (hx : (CT755Cell8.leafB ⟨61, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell8.leafLo ⟨61, by decide⟩ i)
      (CT755Cell8.leafHi ⟨61, by decide⟩ i))
    (fun i => halfQ (CT755Cell8.leafLo ⟨61, by decide⟩ i)
      (CT755Cell8.leafHi ⟨61, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1614 (main, cell 8 pos 64): `deltaX > 0` on the leaf box. -/
theorem dxp_1614 (x : Fin 6 → ℝ)
    (hx : (CT755Cell8.leafB ⟨64, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell8.leafLo ⟨64, by decide⟩ i)
      (CT755Cell8.leafHi ⟨64, by decide⟩ i))
    (fun i => halfQ (CT755Cell8.leafLo ⟨64, by decide⟩ i)
      (CT755Cell8.leafHi ⟨64, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1615 (main, cell 8 pos 65): `deltaX > 0` on the leaf box. -/
theorem dxp_1615 (x : Fin 6 → ℝ)
    (hx : (CT755Cell8.leafB ⟨65, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell8.leafLo ⟨65, by decide⟩ i)
      (CT755Cell8.leafHi ⟨65, by decide⟩ i))
    (fun i => halfQ (CT755Cell8.leafLo ⟨65, by decide⟩ i)
      (CT755Cell8.leafHi ⟨65, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1618 (main, cell 8 pos 68): `deltaX > 0` on the leaf box. -/
theorem dxp_1618 (x : Fin 6 → ℝ)
    (hx : (CT755Cell8.leafB ⟨68, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell8.leafLo ⟨68, by decide⟩ i)
      (CT755Cell8.leafHi ⟨68, by decide⟩ i))
    (fun i => halfQ (CT755Cell8.leafLo ⟨68, by decide⟩ i)
      (CT755Cell8.leafHi ⟨68, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1619 (main, cell 8 pos 69): `deltaX > 0` on the leaf box. -/
theorem dxp_1619 (x : Fin 6 → ℝ)
    (hx : (CT755Cell8.leafB ⟨69, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell8.leafLo ⟨69, by decide⟩ i)
      (CT755Cell8.leafHi ⟨69, by decide⟩ i))
    (fun i => halfQ (CT755Cell8.leafLo ⟨69, by decide⟩ i)
      (CT755Cell8.leafHi ⟨69, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1621 (main, cell 8 pos 71): `deltaX > 0` on the leaf box. -/
theorem dxp_1621 (x : Fin 6 → ℝ)
    (hx : (CT755Cell8.leafB ⟨71, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell8.leafLo ⟨71, by decide⟩ i)
      (CT755Cell8.leafHi ⟨71, by decide⟩ i))
    (fun i => halfQ (CT755Cell8.leafLo ⟨71, by decide⟩ i)
      (CT755Cell8.leafHi ⟨71, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1622 (main, cell 8 pos 72): `deltaX > 0` on the leaf box. -/
theorem dxp_1622 (x : Fin 6 → ℝ)
    (hx : (CT755Cell8.leafB ⟨72, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell8.leafLo ⟨72, by decide⟩ i)
      (CT755Cell8.leafHi ⟨72, by decide⟩ i))
    (fun i => halfQ (CT755Cell8.leafLo ⟨72, by decide⟩ i)
      (CT755Cell8.leafHi ⟨72, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1623 (main, cell 8 pos 73): `deltaX > 0` on the leaf box. -/
theorem dxp_1623 (x : Fin 6 → ℝ)
    (hx : (CT755Cell8.leafB ⟨73, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell8.leafLo ⟨73, by decide⟩ i)
      (CT755Cell8.leafHi ⟨73, by decide⟩ i))
    (fun i => halfQ (CT755Cell8.leafLo ⟨73, by decide⟩ i)
      (CT755Cell8.leafHi ⟨73, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1624 (main, cell 8 pos 74): `deltaX > 0` on the leaf box. -/
theorem dxp_1624 (x : Fin 6 → ℝ)
    (hx : (CT755Cell8.leafB ⟨74, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell8.leafLo ⟨74, by decide⟩ i)
      (CT755Cell8.leafHi ⟨74, by decide⟩ i))
    (fun i => halfQ (CT755Cell8.leafLo ⟨74, by decide⟩ i)
      (CT755Cell8.leafHi ⟨74, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1625 (main, cell 8 pos 75): `deltaX > 0` on the leaf box. -/
theorem dxp_1625 (x : Fin 6 → ℝ)
    (hx : (CT755Cell8.leafB ⟨75, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell8.leafLo ⟨75, by decide⟩ i)
      (CT755Cell8.leafHi ⟨75, by decide⟩ i))
    (fun i => halfQ (CT755Cell8.leafLo ⟨75, by decide⟩ i)
      (CT755Cell8.leafHi ⟨75, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1626 (main, cell 8 pos 76): `deltaX > 0` on the leaf box. -/
theorem dxp_1626 (x : Fin 6 → ℝ)
    (hx : (CT755Cell8.leafB ⟨76, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell8.leafLo ⟨76, by decide⟩ i)
      (CT755Cell8.leafHi ⟨76, by decide⟩ i))
    (fun i => halfQ (CT755Cell8.leafLo ⟨76, by decide⟩ i)
      (CT755Cell8.leafHi ⟨76, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1629 (main, cell 8 pos 79): `deltaX > 0` on the leaf box. -/
theorem dxp_1629 (x : Fin 6 → ℝ)
    (hx : (CT755Cell8.leafB ⟨79, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell8.leafLo ⟨79, by decide⟩ i)
      (CT755Cell8.leafHi ⟨79, by decide⟩ i))
    (fun i => halfQ (CT755Cell8.leafLo ⟨79, by decide⟩ i)
      (CT755Cell8.leafHi ⟨79, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1633 (main, cell 8 pos 83): `deltaX > 0` on the leaf box. -/
theorem dxp_1633 (x : Fin 6 → ℝ)
    (hx : (CT755Cell8.leafB ⟨83, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell8.leafLo ⟨83, by decide⟩ i)
      (CT755Cell8.leafHi ⟨83, by decide⟩ i))
    (fun i => halfQ (CT755Cell8.leafLo ⟨83, by decide⟩ i)
      (CT755Cell8.leafHi ⟨83, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1634 (main, cell 8 pos 84): `deltaX > 0` on the leaf box. -/
theorem dxp_1634 (x : Fin 6 → ℝ)
    (hx : (CT755Cell8.leafB ⟨84, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell8.leafLo ⟨84, by decide⟩ i)
      (CT755Cell8.leafHi ⟨84, by decide⟩ i))
    (fun i => halfQ (CT755Cell8.leafLo ⟨84, by decide⟩ i)
      (CT755Cell8.leafHi ⟨84, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1636 (main, cell 8 pos 86): `deltaX > 0` on the leaf box. -/
theorem dxp_1636 (x : Fin 6 → ℝ)
    (hx : (CT755Cell8.leafB ⟨86, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell8.leafLo ⟨86, by decide⟩ i)
      (CT755Cell8.leafHi ⟨86, by decide⟩ i))
    (fun i => halfQ (CT755Cell8.leafLo ⟨86, by decide⟩ i)
      (CT755Cell8.leafHi ⟨86, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1650 (main, cell 8 pos 100): `deltaX > 0` on the leaf box. -/
theorem dxp_1650 (x : Fin 6 → ℝ)
    (hx : (CT755Cell8.leafB ⟨100, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell8.leafLo ⟨100, by decide⟩ i)
      (CT755Cell8.leafHi ⟨100, by decide⟩ i))
    (fun i => halfQ (CT755Cell8.leafLo ⟨100, by decide⟩ i)
      (CT755Cell8.leafHi ⟨100, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1651 (main, cell 8 pos 101): `deltaX > 0` on the leaf box. -/
theorem dxp_1651 (x : Fin 6 → ℝ)
    (hx : (CT755Cell8.leafB ⟨101, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell8.leafLo ⟨101, by decide⟩ i)
      (CT755Cell8.leafHi ⟨101, by decide⟩ i))
    (fun i => halfQ (CT755Cell8.leafLo ⟨101, by decide⟩ i)
      (CT755Cell8.leafHi ⟨101, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1653 (main, cell 8 pos 103): `deltaX > 0` on the leaf box. -/
theorem dxp_1653 (x : Fin 6 → ℝ)
    (hx : (CT755Cell8.leafB ⟨103, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell8.leafLo ⟨103, by decide⟩ i)
      (CT755Cell8.leafHi ⟨103, by decide⟩ i))
    (fun i => halfQ (CT755Cell8.leafLo ⟨103, by decide⟩ i)
      (CT755Cell8.leafHi ⟨103, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1655 (main, cell 8 pos 105): `deltaX > 0` on the leaf box. -/
theorem dxp_1655 (x : Fin 6 → ℝ)
    (hx : (CT755Cell8.leafB ⟨105, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell8.leafLo ⟨105, by decide⟩ i)
      (CT755Cell8.leafHi ⟨105, by decide⟩ i))
    (fun i => halfQ (CT755Cell8.leafLo ⟨105, by decide⟩ i)
      (CT755Cell8.leafHi ⟨105, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1656 (main, cell 8 pos 106): `deltaX > 0` on the leaf box. -/
theorem dxp_1656 (x : Fin 6 → ℝ)
    (hx : (CT755Cell8.leafB ⟨106, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell8.leafLo ⟨106, by decide⟩ i)
      (CT755Cell8.leafHi ⟨106, by decide⟩ i))
    (fun i => halfQ (CT755Cell8.leafLo ⟨106, by decide⟩ i)
      (CT755Cell8.leafHi ⟨106, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1657 (main, cell 8 pos 107): `deltaX > 0` on the leaf box. -/
theorem dxp_1657 (x : Fin 6 → ℝ)
    (hx : (CT755Cell8.leafB ⟨107, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell8.leafLo ⟨107, by decide⟩ i)
      (CT755Cell8.leafHi ⟨107, by decide⟩ i))
    (fun i => halfQ (CT755Cell8.leafLo ⟨107, by decide⟩ i)
      (CT755Cell8.leafHi ⟨107, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1658 (main, cell 8 pos 108): `deltaX > 0` on the leaf box. -/
theorem dxp_1658 (x : Fin 6 → ℝ)
    (hx : (CT755Cell8.leafB ⟨108, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell8.leafLo ⟨108, by decide⟩ i)
      (CT755Cell8.leafHi ⟨108, by decide⟩ i))
    (fun i => halfQ (CT755Cell8.leafLo ⟨108, by decide⟩ i)
      (CT755Cell8.leafHi ⟨108, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1660 (main, cell 8 pos 110): `deltaX > 0` on the leaf box. -/
theorem dxp_1660 (x : Fin 6 → ℝ)
    (hx : (CT755Cell8.leafB ⟨110, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell8.leafLo ⟨110, by decide⟩ i)
      (CT755Cell8.leafHi ⟨110, by decide⟩ i))
    (fun i => halfQ (CT755Cell8.leafLo ⟨110, by decide⟩ i)
      (CT755Cell8.leafHi ⟨110, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1662 (main, cell 8 pos 112): `deltaX > 0` on the leaf box. -/
theorem dxp_1662 (x : Fin 6 → ℝ)
    (hx : (CT755Cell8.leafB ⟨112, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell8.leafLo ⟨112, by decide⟩ i)
      (CT755Cell8.leafHi ⟨112, by decide⟩ i))
    (fun i => halfQ (CT755Cell8.leafLo ⟨112, by decide⟩ i)
      (CT755Cell8.leafHi ⟨112, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1664 (main, cell 8 pos 114): `deltaX > 0` on the leaf box. -/
theorem dxp_1664 (x : Fin 6 → ℝ)
    (hx : (CT755Cell8.leafB ⟨114, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell8.leafLo ⟨114, by decide⟩ i)
      (CT755Cell8.leafHi ⟨114, by decide⟩ i))
    (fun i => halfQ (CT755Cell8.leafLo ⟨114, by decide⟩ i)
      (CT755Cell8.leafHi ⟨114, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1665 (main, cell 8 pos 115): `deltaX > 0` on the leaf box. -/
theorem dxp_1665 (x : Fin 6 → ℝ)
    (hx : (CT755Cell8.leafB ⟨115, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell8.leafLo ⟨115, by decide⟩ i)
      (CT755Cell8.leafHi ⟨115, by decide⟩ i))
    (fun i => halfQ (CT755Cell8.leafLo ⟨115, by decide⟩ i)
      (CT755Cell8.leafHi ⟨115, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1667 (main, cell 8 pos 117): `deltaX > 0` on the leaf box. -/
theorem dxp_1667 (x : Fin 6 → ℝ)
    (hx : (CT755Cell8.leafB ⟨117, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell8.leafLo ⟨117, by decide⟩ i)
      (CT755Cell8.leafHi ⟨117, by decide⟩ i))
    (fun i => halfQ (CT755Cell8.leafLo ⟨117, by decide⟩ i)
      (CT755Cell8.leafHi ⟨117, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1669 (main, cell 8 pos 119): `deltaX > 0` on the leaf box. -/
theorem dxp_1669 (x : Fin 6 → ℝ)
    (hx : (CT755Cell8.leafB ⟨119, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell8.leafLo ⟨119, by decide⟩ i)
      (CT755Cell8.leafHi ⟨119, by decide⟩ i))
    (fun i => halfQ (CT755Cell8.leafLo ⟨119, by decide⟩ i)
      (CT755Cell8.leafHi ⟨119, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1671 (main, cell 8 pos 121): `deltaX > 0` on the leaf box. -/
theorem dxp_1671 (x : Fin 6 → ℝ)
    (hx : (CT755Cell8.leafB ⟨121, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell8.leafLo ⟨121, by decide⟩ i)
      (CT755Cell8.leafHi ⟨121, by decide⟩ i))
    (fun i => halfQ (CT755Cell8.leafLo ⟨121, by decide⟩ i)
      (CT755Cell8.leafHi ⟨121, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1672 (main, cell 8 pos 122): `deltaX > 0` on the leaf box. -/
theorem dxp_1672 (x : Fin 6 → ℝ)
    (hx : (CT755Cell8.leafB ⟨122, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell8.leafLo ⟨122, by decide⟩ i)
      (CT755Cell8.leafHi ⟨122, by decide⟩ i))
    (fun i => halfQ (CT755Cell8.leafLo ⟨122, by decide⟩ i)
      (CT755Cell8.leafHi ⟨122, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1673 (main, cell 8 pos 123): `deltaX > 0` on the leaf box. -/
theorem dxp_1673 (x : Fin 6 → ℝ)
    (hx : (CT755Cell8.leafB ⟨123, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell8.leafLo ⟨123, by decide⟩ i)
      (CT755Cell8.leafHi ⟨123, by decide⟩ i))
    (fun i => halfQ (CT755Cell8.leafLo ⟨123, by decide⟩ i)
      (CT755Cell8.leafHi ⟨123, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1674 (main, cell 8 pos 124): `deltaX > 0` on the leaf box. -/
theorem dxp_1674 (x : Fin 6 → ℝ)
    (hx : (CT755Cell8.leafB ⟨124, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell8.leafLo ⟨124, by decide⟩ i)
      (CT755Cell8.leafHi ⟨124, by decide⟩ i))
    (fun i => halfQ (CT755Cell8.leafLo ⟨124, by decide⟩ i)
      (CT755Cell8.leafHi ⟨124, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1675 (main, cell 8 pos 125): `deltaX > 0` on the leaf box. -/
theorem dxp_1675 (x : Fin 6 → ℝ)
    (hx : (CT755Cell8.leafB ⟨125, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell8.leafLo ⟨125, by decide⟩ i)
      (CT755Cell8.leafHi ⟨125, by decide⟩ i))
    (fun i => halfQ (CT755Cell8.leafLo ⟨125, by decide⟩ i)
      (CT755Cell8.leafHi ⟨125, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1677 (main, cell 8 pos 127): `deltaX > 0` on the leaf box. -/
theorem dxp_1677 (x : Fin 6 → ℝ)
    (hx : (CT755Cell8.leafB ⟨127, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell8.leafLo ⟨127, by decide⟩ i)
      (CT755Cell8.leafHi ⟨127, by decide⟩ i))
    (fun i => halfQ (CT755Cell8.leafLo ⟨127, by decide⟩ i)
      (CT755Cell8.leafHi ⟨127, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1679 (main, cell 8 pos 129): `deltaX > 0` on the leaf box. -/
theorem dxp_1679 (x : Fin 6 → ℝ)
    (hx : (CT755Cell8.leafB ⟨129, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell8.leafLo ⟨129, by decide⟩ i)
      (CT755Cell8.leafHi ⟨129, by decide⟩ i))
    (fun i => halfQ (CT755Cell8.leafLo ⟨129, by decide⟩ i)
      (CT755Cell8.leafHi ⟨129, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- The cell leaves as one dispatch. -/
theorem all_leaves (j : Fin 130) : ∀ x : Fin 6 → ℝ,
    (CT755Cell8.leafB j).mem x → SB755.P x := by
  intro x hx
  fin_cases j
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨0, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨0, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B4.L1550.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨1, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨1, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B4.L1551.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨2, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨2, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B4.L1552.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨3, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨3, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B4.L1553.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨4, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨4, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B4.L1554.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨5, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨5, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B4.L1555.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨6, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨6, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B4.L1556.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨7, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨7, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B1.L1557.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨8, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨8, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B4.L1558.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨9, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨9, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B4.L1559.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨10, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨10, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B4.L1560.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨11, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨11, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B4.L1561.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨12, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨12, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B4.L1562.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨13, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨13, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L1563.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨14, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨14, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L1564.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨15, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨15, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B4.L1565.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨16, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨16, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B4.L1566.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨17, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨17, by decide⟩ i)
        (hx i).1)
      (dxp_1567 x hx)
      (P2LmainB20.L1567.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨18, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨18, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B4.L1568.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨19, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨19, by decide⟩ i)
        (hx i).1)
      (dxp_1569 x hx)
      (P2LmainB20.L1569.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨20, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨20, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L1570.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨21, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨21, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B4.L1571.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨22, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨22, by decide⟩ i)
        (hx i).1)
      (dxp_1572 x hx)
      (P2LmainB21.L1572.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨23, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨23, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B4.L1573.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨24, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨24, by decide⟩ i)
        (hx i).1)
      (dxp_1574 x hx)
      (P2LmainB21.L1574.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨25, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨25, by decide⟩ i)
        (hx i).1)
      (dxp_1575 x hx)
      (P2LmainB21.L1575.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨26, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨26, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B4.L1576.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨27, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨27, by decide⟩ i)
        (hx i).1)
      (dxp_1577 x hx)
      (P2LmainB21.L1577.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨28, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨28, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L1578.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨29, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨29, by decide⟩ i)
        (hx i).1)
      (dxp_1579 x hx)
      (P2LmainB21.L1579.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨30, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨30, by decide⟩ i)
        (hx i).1)
      (dxp_1580 x hx)
      (P2LmainB21.L1580.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨31, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨31, by decide⟩ i)
        (hx i).1)
      (dxp_1581 x hx)
      (P2LmainB21.L1581.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨32, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨32, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L1582.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨33, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨33, by decide⟩ i)
        (hx i).1)
      (dxp_1583 x hx)
      (P2LmainB21.L1583.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨34, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨34, by decide⟩ i)
        (hx i).1)
      (dxp_1584 x hx)
      (P2LmainB21.L1584.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨35, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨35, by decide⟩ i)
        (hx i).1)
      (dxp_1585 x hx)
      (P2LmainB21.L1585.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨36, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨36, by decide⟩ i)
        (hx i).1)
      (dxp_1586 x hx)
      (P2LmainB21.L1586.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨37, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨37, by decide⟩ i)
        (hx i).1)
      (dxp_1587 x hx)
      (P2LmainB21.L1587.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨38, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨38, by decide⟩ i)
        (hx i).1)
      (dxp_1588 x hx)
      (P2LmainB21.L1588.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨39, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨39, by decide⟩ i)
        (hx i).1)
      (dxp_1589 x hx)
      (P2LmainB21.L1589.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨40, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨40, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B4.L1590.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨41, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨41, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B4.L1591.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨42, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨42, by decide⟩ i)
        (hx i).1)
      (dxp_1592 x hx)
      (P2LmainB21.L1592.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨43, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨43, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B4.L1593.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨44, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨44, by decide⟩ i)
        (hx i).1)
      (dxp_1594 x hx)
      (P2LmainB21.L1594.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨45, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨45, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L1595.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨46, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨46, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B4.L1596.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨47, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨47, by decide⟩ i)
        (hx i).1)
      (dxp_1597 x hx)
      (P2LmainB21.L1597.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨48, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨48, by decide⟩ i)
        (hx i).1)
      (dxp_1598 x hx)
      (P2LmainB21.L1598.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨49, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨49, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B4.L1599.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨50, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨50, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L1600.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨51, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨51, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L1601.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨52, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨52, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B4.L1602.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨53, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨53, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B4.L1603.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨54, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨54, by decide⟩ i)
        (hx i).1)
      (dxp_1604 x hx)
      (P2LmainB21.L1604.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L1605.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨56, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨56, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L1606.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨57, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨57, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B4.L1607.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨58, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨58, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L1608.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨59, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨59, by decide⟩ i)
        (hx i).1)
      (dxp_1609 x hx)
      (P2LmainB21.L1609.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨60, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨60, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B4.L1610.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨61, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨61, by decide⟩ i)
        (hx i).1)
      (dxp_1611 x hx)
      (P2LmainB21.L1611.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L1612.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨63, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨63, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L1613.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨64, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨64, by decide⟩ i)
        (hx i).1)
      (dxp_1614 x hx)
      (P2LmainB21.L1614.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨65, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨65, by decide⟩ i)
        (hx i).1)
      (dxp_1615 x hx)
      (P2LmainB21.L1615.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L1616.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨67, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨67, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L1617.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨68, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨68, by decide⟩ i)
        (hx i).1)
      (dxp_1618 x hx)
      (P2LmainB21.L1618.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨69, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨69, by decide⟩ i)
        (hx i).1)
      (dxp_1619 x hx)
      (P2LmainB21.L1619.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L1620.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨71, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨71, by decide⟩ i)
        (hx i).1)
      (dxp_1621 x hx)
      (P2LmainB22.L1621.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨72, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨72, by decide⟩ i)
        (hx i).1)
      (dxp_1622 x hx)
      (P2LmainB22.L1622.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨73, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨73, by decide⟩ i)
        (hx i).1)
      (dxp_1623 x hx)
      (P2LmainB22.L1623.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨74, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨74, by decide⟩ i)
        (hx i).1)
      (dxp_1624 x hx)
      (P2LmainB22.L1624.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨75, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨75, by decide⟩ i)
        (hx i).1)
      (dxp_1625 x hx)
      (P2LmainB22.L1625.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨76, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨76, by decide⟩ i)
        (hx i).1)
      (dxp_1626 x hx)
      (P2LmainB22.L1626.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨77, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨77, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B4.L1627.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨78, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨78, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B4.L1628.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨79, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨79, by decide⟩ i)
        (hx i).1)
      (dxp_1629 x hx)
      (P2LmainB22.L1629.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L1630.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨81, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨81, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L1631.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨82, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨82, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B4.L1632.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨83, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨83, by decide⟩ i)
        (hx i).1)
      (dxp_1633 x hx)
      (P2LmainB22.L1633.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨84, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨84, by decide⟩ i)
        (hx i).1)
      (dxp_1634 x hx)
      (P2LmainB22.L1634.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨85, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨85, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B4.L1635.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨86, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨86, by decide⟩ i)
        (hx i).1)
      (dxp_1636 x hx)
      (P2LmainB22.L1636.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨87, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨87, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B4.L1637.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨88, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨88, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B4.L1638.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨89, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨89, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B4.L1639.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨90, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨90, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B4.L1640.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨91, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨91, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B4.L1641.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨92, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨92, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B4.L1642.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨93, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨93, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B4.L1643.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨94, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨94, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B4.L1644.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨95, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨95, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B4.L1645.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨96, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨96, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B4.L1646.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨97, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨97, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B4.L1647.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨98, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨98, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B4.L1648.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨99, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨99, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B4.L1649.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨100, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨100, by decide⟩ i)
        (hx i).1)
      (dxp_1650 x hx)
      (P2LmainB22.L1650.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨101, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨101, by decide⟩ i)
        (hx i).1)
      (dxp_1651 x hx)
      (P2LmainB22.L1651.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨102, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨102, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B4.L1652.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨103, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨103, by decide⟩ i)
        (hx i).1)
      (dxp_1653 x hx)
      (P2LmainB22.L1653.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨104, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨104, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B4.L1654.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨105, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨105, by decide⟩ i)
        (hx i).1)
      (dxp_1655 x hx)
      (P2LmainB22.L1655.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨106, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨106, by decide⟩ i)
        (hx i).1)
      (dxp_1656 x hx)
      (P2LmainB22.L1656.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨107, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨107, by decide⟩ i)
        (hx i).1)
      (dxp_1657 x hx)
      (P2LmainB22.L1657.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨108, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨108, by decide⟩ i)
        (hx i).1)
      (dxp_1658 x hx)
      (P2LmainB22.L1658.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨109, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨109, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B4.L1659.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨110, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨110, by decide⟩ i)
        (hx i).1)
      (dxp_1660 x hx)
      (P2LmainB22.L1660.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨111, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨111, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B4.L1661.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨112, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨112, by decide⟩ i)
        (hx i).1)
      (dxp_1662 x hx)
      (P2LmainB22.L1662.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨113, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨113, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B4.L1663.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨114, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨114, by decide⟩ i)
        (hx i).1)
      (dxp_1664 x hx)
      (P2LmainB22.L1664.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨115, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨115, by decide⟩ i)
        (hx i).1)
      (dxp_1665 x hx)
      (P2LmainB22.L1665.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨116, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨116, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B4.L1666.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨117, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨117, by decide⟩ i)
        (hx i).1)
      (dxp_1667 x hx)
      (P2LmainB22.L1667.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨118, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨118, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B4.L1668.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨119, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨119, by decide⟩ i)
        (hx i).1)
      (dxp_1669 x hx)
      (P2LmainB22.L1669.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨120, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨120, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B4.L1670.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨121, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨121, by decide⟩ i)
        (hx i).1)
      (dxp_1671 x hx)
      (P2LmainB22.L1671.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨122, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨122, by decide⟩ i)
        (hx i).1)
      (dxp_1672 x hx)
      (P2LmainB22.L1672.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨123, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨123, by decide⟩ i)
        (hx i).1)
      (dxp_1673 x hx)
      (P2LmainB23.L1673.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨124, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨124, by decide⟩ i)
        (hx i).1)
      (dxp_1674 x hx)
      (P2LmainB23.L1674.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨125, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨125, by decide⟩ i)
        (hx i).1)
      (dxp_1675 x hx)
      (P2LmainB23.L1675.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨126, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨126, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B4.L1676.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨127, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨127, by decide⟩ i)
        (hx i).1)
      (dxp_1677 x hx)
      (P2LmainB23.L1677.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨128, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨128, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B4.L1678.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell8.leafLo ⟨129, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨129, by decide⟩ i)
        (hx i).1)
      (dxp_1679 x hx)
      (P2LmainB23.L1679.target_pos x hx)

/-- **Cell cover**: the whole cell box satisfies the cover predicate. -/
theorem cell_cover (x : Fin 6 → ℝ) (hx : (SB755.cellBox 8).mem x) :
    SB755.P x :=
  CT755Cell8.coverTree_covers (fun j => all_leaves j) x hx

end

#print axioms cell_cover

end RT755Cell8
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
