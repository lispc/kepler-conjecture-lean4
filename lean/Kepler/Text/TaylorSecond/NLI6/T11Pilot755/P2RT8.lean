/-
P2RT8 — lane `t11-222-srccompact-w1` (2026-12-07).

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

/-- `0 < x i` on any cell leaf box. -/
theorem leaf_hpos {j : Fin 130} {x : Fin 6 → ℝ}
    (hx : (CT755Cell8.leafB j).mem x) : ∀ i, 0 < x i :=
  fun i => lt_of_lt_of_le
    (show (0 : ℝ) < ((CT755Cell8.leafLo j i).toQ : ℝ) by
      exact_mod_cast leafLo_pos j i)
    (hx i).1

/-- `0 ≤ x i` on any cell leaf box. -/
theorem leaf_hnonneg {j : Fin 130} {x : Fin 6 → ℝ}
    (hx : (CT755Cell8.leafB j).mem x) : ∀ i, 0 ≤ x i :=
  fun i => le_of_lt (leaf_hpos hx i)

theorem dxp_1567 (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨17, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell8.leafLo ⟨17, by decide⟩ i) (CT755Cell8.leafHi ⟨17, by decide⟩ i)) (fun i => halfQ (CT755Cell8.leafLo ⟨17, by decide⟩ i) (CT755Cell8.leafHi ⟨17, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1569 (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨19, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell8.leafLo ⟨19, by decide⟩ i) (CT755Cell8.leafHi ⟨19, by decide⟩ i)) (fun i => halfQ (CT755Cell8.leafLo ⟨19, by decide⟩ i) (CT755Cell8.leafHi ⟨19, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1572 (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨22, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell8.leafLo ⟨22, by decide⟩ i) (CT755Cell8.leafHi ⟨22, by decide⟩ i)) (fun i => halfQ (CT755Cell8.leafLo ⟨22, by decide⟩ i) (CT755Cell8.leafHi ⟨22, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1574 (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨24, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell8.leafLo ⟨24, by decide⟩ i) (CT755Cell8.leafHi ⟨24, by decide⟩ i)) (fun i => halfQ (CT755Cell8.leafLo ⟨24, by decide⟩ i) (CT755Cell8.leafHi ⟨24, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1575 (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨25, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell8.leafLo ⟨25, by decide⟩ i) (CT755Cell8.leafHi ⟨25, by decide⟩ i)) (fun i => halfQ (CT755Cell8.leafLo ⟨25, by decide⟩ i) (CT755Cell8.leafHi ⟨25, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1577 (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨27, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell8.leafLo ⟨27, by decide⟩ i) (CT755Cell8.leafHi ⟨27, by decide⟩ i)) (fun i => halfQ (CT755Cell8.leafLo ⟨27, by decide⟩ i) (CT755Cell8.leafHi ⟨27, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1579 (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨29, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell8.leafLo ⟨29, by decide⟩ i) (CT755Cell8.leafHi ⟨29, by decide⟩ i)) (fun i => halfQ (CT755Cell8.leafLo ⟨29, by decide⟩ i) (CT755Cell8.leafHi ⟨29, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1580 (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨30, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell8.leafLo ⟨30, by decide⟩ i) (CT755Cell8.leafHi ⟨30, by decide⟩ i)) (fun i => halfQ (CT755Cell8.leafLo ⟨30, by decide⟩ i) (CT755Cell8.leafHi ⟨30, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1581 (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨31, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell8.leafLo ⟨31, by decide⟩ i) (CT755Cell8.leafHi ⟨31, by decide⟩ i)) (fun i => halfQ (CT755Cell8.leafLo ⟨31, by decide⟩ i) (CT755Cell8.leafHi ⟨31, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1583 (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨33, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell8.leafLo ⟨33, by decide⟩ i) (CT755Cell8.leafHi ⟨33, by decide⟩ i)) (fun i => halfQ (CT755Cell8.leafLo ⟨33, by decide⟩ i) (CT755Cell8.leafHi ⟨33, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1584 (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨34, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell8.leafLo ⟨34, by decide⟩ i) (CT755Cell8.leafHi ⟨34, by decide⟩ i)) (fun i => halfQ (CT755Cell8.leafLo ⟨34, by decide⟩ i) (CT755Cell8.leafHi ⟨34, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1585 (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨35, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell8.leafLo ⟨35, by decide⟩ i) (CT755Cell8.leafHi ⟨35, by decide⟩ i)) (fun i => halfQ (CT755Cell8.leafLo ⟨35, by decide⟩ i) (CT755Cell8.leafHi ⟨35, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1586 (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨36, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell8.leafLo ⟨36, by decide⟩ i) (CT755Cell8.leafHi ⟨36, by decide⟩ i)) (fun i => halfQ (CT755Cell8.leafLo ⟨36, by decide⟩ i) (CT755Cell8.leafHi ⟨36, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1587 (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨37, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell8.leafLo ⟨37, by decide⟩ i) (CT755Cell8.leafHi ⟨37, by decide⟩ i)) (fun i => halfQ (CT755Cell8.leafLo ⟨37, by decide⟩ i) (CT755Cell8.leafHi ⟨37, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1588 (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨38, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell8.leafLo ⟨38, by decide⟩ i) (CT755Cell8.leafHi ⟨38, by decide⟩ i)) (fun i => halfQ (CT755Cell8.leafLo ⟨38, by decide⟩ i) (CT755Cell8.leafHi ⟨38, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1589 (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨39, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell8.leafLo ⟨39, by decide⟩ i) (CT755Cell8.leafHi ⟨39, by decide⟩ i)) (fun i => halfQ (CT755Cell8.leafLo ⟨39, by decide⟩ i) (CT755Cell8.leafHi ⟨39, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1592 (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨42, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell8.leafLo ⟨42, by decide⟩ i) (CT755Cell8.leafHi ⟨42, by decide⟩ i)) (fun i => halfQ (CT755Cell8.leafLo ⟨42, by decide⟩ i) (CT755Cell8.leafHi ⟨42, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1594 (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨44, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell8.leafLo ⟨44, by decide⟩ i) (CT755Cell8.leafHi ⟨44, by decide⟩ i)) (fun i => halfQ (CT755Cell8.leafLo ⟨44, by decide⟩ i) (CT755Cell8.leafHi ⟨44, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1597 (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨47, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell8.leafLo ⟨47, by decide⟩ i) (CT755Cell8.leafHi ⟨47, by decide⟩ i)) (fun i => halfQ (CT755Cell8.leafLo ⟨47, by decide⟩ i) (CT755Cell8.leafHi ⟨47, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1598 (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨48, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell8.leafLo ⟨48, by decide⟩ i) (CT755Cell8.leafHi ⟨48, by decide⟩ i)) (fun i => halfQ (CT755Cell8.leafLo ⟨48, by decide⟩ i) (CT755Cell8.leafHi ⟨48, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1604 (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨54, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell8.leafLo ⟨54, by decide⟩ i) (CT755Cell8.leafHi ⟨54, by decide⟩ i)) (fun i => halfQ (CT755Cell8.leafLo ⟨54, by decide⟩ i) (CT755Cell8.leafHi ⟨54, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1609 (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨59, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell8.leafLo ⟨59, by decide⟩ i) (CT755Cell8.leafHi ⟨59, by decide⟩ i)) (fun i => halfQ (CT755Cell8.leafLo ⟨59, by decide⟩ i) (CT755Cell8.leafHi ⟨59, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1611 (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨61, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell8.leafLo ⟨61, by decide⟩ i) (CT755Cell8.leafHi ⟨61, by decide⟩ i)) (fun i => halfQ (CT755Cell8.leafLo ⟨61, by decide⟩ i) (CT755Cell8.leafHi ⟨61, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1614 (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨64, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell8.leafLo ⟨64, by decide⟩ i) (CT755Cell8.leafHi ⟨64, by decide⟩ i)) (fun i => halfQ (CT755Cell8.leafLo ⟨64, by decide⟩ i) (CT755Cell8.leafHi ⟨64, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1615 (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨65, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell8.leafLo ⟨65, by decide⟩ i) (CT755Cell8.leafHi ⟨65, by decide⟩ i)) (fun i => halfQ (CT755Cell8.leafLo ⟨65, by decide⟩ i) (CT755Cell8.leafHi ⟨65, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1618 (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨68, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell8.leafLo ⟨68, by decide⟩ i) (CT755Cell8.leafHi ⟨68, by decide⟩ i)) (fun i => halfQ (CT755Cell8.leafLo ⟨68, by decide⟩ i) (CT755Cell8.leafHi ⟨68, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1619 (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨69, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell8.leafLo ⟨69, by decide⟩ i) (CT755Cell8.leafHi ⟨69, by decide⟩ i)) (fun i => halfQ (CT755Cell8.leafLo ⟨69, by decide⟩ i) (CT755Cell8.leafHi ⟨69, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1621 (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨71, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell8.leafLo ⟨71, by decide⟩ i) (CT755Cell8.leafHi ⟨71, by decide⟩ i)) (fun i => halfQ (CT755Cell8.leafLo ⟨71, by decide⟩ i) (CT755Cell8.leafHi ⟨71, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1622 (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨72, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell8.leafLo ⟨72, by decide⟩ i) (CT755Cell8.leafHi ⟨72, by decide⟩ i)) (fun i => halfQ (CT755Cell8.leafLo ⟨72, by decide⟩ i) (CT755Cell8.leafHi ⟨72, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1623 (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨73, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell8.leafLo ⟨73, by decide⟩ i) (CT755Cell8.leafHi ⟨73, by decide⟩ i)) (fun i => halfQ (CT755Cell8.leafLo ⟨73, by decide⟩ i) (CT755Cell8.leafHi ⟨73, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1624 (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨74, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell8.leafLo ⟨74, by decide⟩ i) (CT755Cell8.leafHi ⟨74, by decide⟩ i)) (fun i => halfQ (CT755Cell8.leafLo ⟨74, by decide⟩ i) (CT755Cell8.leafHi ⟨74, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1625 (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨75, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell8.leafLo ⟨75, by decide⟩ i) (CT755Cell8.leafHi ⟨75, by decide⟩ i)) (fun i => halfQ (CT755Cell8.leafLo ⟨75, by decide⟩ i) (CT755Cell8.leafHi ⟨75, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1626 (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨76, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell8.leafLo ⟨76, by decide⟩ i) (CT755Cell8.leafHi ⟨76, by decide⟩ i)) (fun i => halfQ (CT755Cell8.leafLo ⟨76, by decide⟩ i) (CT755Cell8.leafHi ⟨76, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1629 (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨79, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell8.leafLo ⟨79, by decide⟩ i) (CT755Cell8.leafHi ⟨79, by decide⟩ i)) (fun i => halfQ (CT755Cell8.leafLo ⟨79, by decide⟩ i) (CT755Cell8.leafHi ⟨79, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1633 (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨83, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell8.leafLo ⟨83, by decide⟩ i) (CT755Cell8.leafHi ⟨83, by decide⟩ i)) (fun i => halfQ (CT755Cell8.leafLo ⟨83, by decide⟩ i) (CT755Cell8.leafHi ⟨83, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1634 (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨84, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell8.leafLo ⟨84, by decide⟩ i) (CT755Cell8.leafHi ⟨84, by decide⟩ i)) (fun i => halfQ (CT755Cell8.leafLo ⟨84, by decide⟩ i) (CT755Cell8.leafHi ⟨84, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1636 (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨86, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell8.leafLo ⟨86, by decide⟩ i) (CT755Cell8.leafHi ⟨86, by decide⟩ i)) (fun i => halfQ (CT755Cell8.leafLo ⟨86, by decide⟩ i) (CT755Cell8.leafHi ⟨86, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1650 (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨100, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell8.leafLo ⟨100, by decide⟩ i) (CT755Cell8.leafHi ⟨100, by decide⟩ i)) (fun i => halfQ (CT755Cell8.leafLo ⟨100, by decide⟩ i) (CT755Cell8.leafHi ⟨100, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1651 (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨101, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell8.leafLo ⟨101, by decide⟩ i) (CT755Cell8.leafHi ⟨101, by decide⟩ i)) (fun i => halfQ (CT755Cell8.leafLo ⟨101, by decide⟩ i) (CT755Cell8.leafHi ⟨101, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1653 (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨103, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell8.leafLo ⟨103, by decide⟩ i) (CT755Cell8.leafHi ⟨103, by decide⟩ i)) (fun i => halfQ (CT755Cell8.leafLo ⟨103, by decide⟩ i) (CT755Cell8.leafHi ⟨103, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1655 (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨105, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell8.leafLo ⟨105, by decide⟩ i) (CT755Cell8.leafHi ⟨105, by decide⟩ i)) (fun i => halfQ (CT755Cell8.leafLo ⟨105, by decide⟩ i) (CT755Cell8.leafHi ⟨105, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1656 (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨106, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell8.leafLo ⟨106, by decide⟩ i) (CT755Cell8.leafHi ⟨106, by decide⟩ i)) (fun i => halfQ (CT755Cell8.leafLo ⟨106, by decide⟩ i) (CT755Cell8.leafHi ⟨106, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1657 (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨107, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell8.leafLo ⟨107, by decide⟩ i) (CT755Cell8.leafHi ⟨107, by decide⟩ i)) (fun i => halfQ (CT755Cell8.leafLo ⟨107, by decide⟩ i) (CT755Cell8.leafHi ⟨107, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1658 (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨108, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell8.leafLo ⟨108, by decide⟩ i) (CT755Cell8.leafHi ⟨108, by decide⟩ i)) (fun i => halfQ (CT755Cell8.leafLo ⟨108, by decide⟩ i) (CT755Cell8.leafHi ⟨108, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1660 (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨110, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell8.leafLo ⟨110, by decide⟩ i) (CT755Cell8.leafHi ⟨110, by decide⟩ i)) (fun i => halfQ (CT755Cell8.leafLo ⟨110, by decide⟩ i) (CT755Cell8.leafHi ⟨110, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1662 (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨112, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell8.leafLo ⟨112, by decide⟩ i) (CT755Cell8.leafHi ⟨112, by decide⟩ i)) (fun i => halfQ (CT755Cell8.leafLo ⟨112, by decide⟩ i) (CT755Cell8.leafHi ⟨112, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1664 (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨114, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell8.leafLo ⟨114, by decide⟩ i) (CT755Cell8.leafHi ⟨114, by decide⟩ i)) (fun i => halfQ (CT755Cell8.leafLo ⟨114, by decide⟩ i) (CT755Cell8.leafHi ⟨114, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1665 (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨115, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell8.leafLo ⟨115, by decide⟩ i) (CT755Cell8.leafHi ⟨115, by decide⟩ i)) (fun i => halfQ (CT755Cell8.leafLo ⟨115, by decide⟩ i) (CT755Cell8.leafHi ⟨115, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1667 (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨117, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell8.leafLo ⟨117, by decide⟩ i) (CT755Cell8.leafHi ⟨117, by decide⟩ i)) (fun i => halfQ (CT755Cell8.leafLo ⟨117, by decide⟩ i) (CT755Cell8.leafHi ⟨117, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1669 (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨119, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell8.leafLo ⟨119, by decide⟩ i) (CT755Cell8.leafHi ⟨119, by decide⟩ i)) (fun i => halfQ (CT755Cell8.leafLo ⟨119, by decide⟩ i) (CT755Cell8.leafHi ⟨119, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1671 (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨121, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell8.leafLo ⟨121, by decide⟩ i) (CT755Cell8.leafHi ⟨121, by decide⟩ i)) (fun i => halfQ (CT755Cell8.leafLo ⟨121, by decide⟩ i) (CT755Cell8.leafHi ⟨121, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1672 (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨122, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell8.leafLo ⟨122, by decide⟩ i) (CT755Cell8.leafHi ⟨122, by decide⟩ i)) (fun i => halfQ (CT755Cell8.leafLo ⟨122, by decide⟩ i) (CT755Cell8.leafHi ⟨122, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1673 (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨123, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell8.leafLo ⟨123, by decide⟩ i) (CT755Cell8.leafHi ⟨123, by decide⟩ i)) (fun i => halfQ (CT755Cell8.leafLo ⟨123, by decide⟩ i) (CT755Cell8.leafHi ⟨123, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1674 (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨124, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell8.leafLo ⟨124, by decide⟩ i) (CT755Cell8.leafHi ⟨124, by decide⟩ i)) (fun i => halfQ (CT755Cell8.leafLo ⟨124, by decide⟩ i) (CT755Cell8.leafHi ⟨124, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1675 (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨125, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell8.leafLo ⟨125, by decide⟩ i) (CT755Cell8.leafHi ⟨125, by decide⟩ i)) (fun i => halfQ (CT755Cell8.leafLo ⟨125, by decide⟩ i) (CT755Cell8.leafHi ⟨125, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1677 (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨127, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell8.leafLo ⟨127, by decide⟩ i) (CT755Cell8.leafHi ⟨127, by decide⟩ i)) (fun i => halfQ (CT755Cell8.leafLo ⟨127, by decide⟩ i) (CT755Cell8.leafHi ⟨127, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1679 (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨129, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell8.leafLo ⟨129, by decide⟩ i) (CT755Cell8.leafHi ⟨129, by decide⟩ i)) (fun i => halfQ (CT755Cell8.leafLo ⟨129, by decide⟩ i) (CT755Cell8.leafHi ⟨129, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- The cell leaves as one dispatch. -/
theorem all_leaves (j : Fin 130) : ∀ x : Fin 6 → ℝ,
    (CT755Cell8.leafB j).mem x → SB755.P x := by
  intro x hx
  fin_cases j
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B4.L1550.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B4.L1551.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B4.L1552.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B4.L1553.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B4.L1554.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B4.L1555.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B4.L1556.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B1.L1557.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B4.L1558.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B4.L1559.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B4.L1560.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B4.L1561.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B4.L1562.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B1.L1563.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B1.L1564.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B4.L1565.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B4.L1566.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1567 x hx) (P2LmainB20.L1567.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B4.L1568.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1569 x hx) (P2LmainB20.L1569.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B1.L1570.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B4.L1571.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1572 x hx) (P2LmainB21.L1572.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B4.L1573.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1574 x hx) (P2LmainB21.L1574.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1575 x hx) (P2LmainB21.L1575.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B4.L1576.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1577 x hx) (P2LmainB21.L1577.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B1.L1578.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1579 x hx) (P2LmainB21.L1579.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1580 x hx) (P2LmainB21.L1580.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1581 x hx) (P2LmainB21.L1581.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B1.L1582.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1583 x hx) (P2LmainB21.L1583.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1584 x hx) (P2LmainB21.L1584.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1585 x hx) (P2LmainB21.L1585.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1586 x hx) (P2LmainB21.L1586.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1587 x hx) (P2LmainB21.L1587.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1588 x hx) (P2LmainB21.L1588.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1589 x hx) (P2LmainB21.L1589.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B4.L1590.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B4.L1591.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1592 x hx) (P2LmainB21.L1592.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B4.L1593.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1594 x hx) (P2LmainB21.L1594.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B1.L1595.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B4.L1596.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1597 x hx) (P2LmainB21.L1597.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1598 x hx) (P2LmainB21.L1598.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B4.L1599.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B1.L1600.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B1.L1601.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B4.L1602.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B4.L1603.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1604 x hx) (P2LmainB21.L1604.target_pos x hx)
  · exact disj_s45 (by have h := P2Ls45B1.L1605.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B1.L1606.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B4.L1607.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B1.L1608.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1609 x hx) (P2LmainB21.L1609.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B4.L1610.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1611 x hx) (P2LmainB21.L1611.target_pos x hx)
  · exact disj_s45 (by have h := P2Ls45B1.L1612.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B1.L1613.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1614 x hx) (P2LmainB21.L1614.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1615 x hx) (P2LmainB21.L1615.target_pos x hx)
  · exact disj_s45 (by have h := P2Ls45B1.L1616.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B1.L1617.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1618 x hx) (P2LmainB21.L1618.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1619 x hx) (P2LmainB21.L1619.target_pos x hx)
  · exact disj_s45 (by have h := P2Ls45B1.L1620.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1621 x hx) (P2LmainB22.L1621.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1622 x hx) (P2LmainB22.L1622.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1623 x hx) (P2LmainB22.L1623.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1624 x hx) (P2LmainB22.L1624.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1625 x hx) (P2LmainB22.L1625.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1626 x hx) (P2LmainB22.L1626.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B4.L1627.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B4.L1628.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1629 x hx) (P2LmainB22.L1629.target_pos x hx)
  · exact disj_s45 (by have h := P2Ls45B1.L1630.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B1.L1631.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B4.L1632.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1633 x hx) (P2LmainB22.L1633.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1634 x hx) (P2LmainB22.L1634.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B4.L1635.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1636 x hx) (P2LmainB22.L1636.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B4.L1637.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B4.L1638.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B4.L1639.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B4.L1640.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B4.L1641.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B4.L1642.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B4.L1643.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B4.L1644.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B4.L1645.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B4.L1646.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B4.L1647.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B4.L1648.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B4.L1649.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1650 x hx) (P2LmainB22.L1650.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1651 x hx) (P2LmainB22.L1651.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B4.L1652.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1653 x hx) (P2LmainB22.L1653.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B4.L1654.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1655 x hx) (P2LmainB22.L1655.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1656 x hx) (P2LmainB22.L1656.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1657 x hx) (P2LmainB22.L1657.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1658 x hx) (P2LmainB22.L1658.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B4.L1659.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1660 x hx) (P2LmainB22.L1660.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B4.L1661.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1662 x hx) (P2LmainB22.L1662.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B4.L1663.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1664 x hx) (P2LmainB22.L1664.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1665 x hx) (P2LmainB22.L1665.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B4.L1666.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1667 x hx) (P2LmainB22.L1667.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B4.L1668.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1669 x hx) (P2LmainB22.L1669.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B4.L1670.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1671 x hx) (P2LmainB22.L1671.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1672 x hx) (P2LmainB22.L1672.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1673 x hx) (P2LmainB23.L1673.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1674 x hx) (P2LmainB23.L1674.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1675 x hx) (P2LmainB23.L1675.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B4.L1676.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1677 x hx) (P2LmainB23.L1677.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B4.L1678.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1679 x hx) (P2LmainB23.L1679.target_pos x hx)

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
