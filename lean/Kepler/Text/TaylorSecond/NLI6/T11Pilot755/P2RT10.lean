/-
P2RT10 — lane `t11-222-srccompact-w1` (2026-12-07).

Cell 10: 168 leaves (main:105, c234:18, c135:38, s45:7).
Per-leaf disjunct dispatch + the cell cover through `CT755Cell10.coverTree`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.DeltaXTaylor
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Disj
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc135B4
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc135B5
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc234B1
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB24
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB25
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB26
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB27
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB28
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB29
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Ls45B1

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot755
namespace RT755Cell10

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero toQ_lt toQ_dZero)

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section

/-- Every cell leaf box has a strictly positive lower corner. -/
theorem leafLo_pos (j : Fin 168) (i : Fin 6) :
    (0 : ℚ) < ((CT755Cell10.leafLo j i).toQ) := by
  have h : (dZero.lt (CT755Cell10.leafLo j i)) = true := by
    revert j i
    decide +kernel
  have h2 := (toQ_lt dZero (CT755Cell10.leafLo j i)).mp h
  rwa [toQ_dZero] at h2

/-- `0 < x i` on any cell leaf box. -/
theorem leaf_hpos {j : Fin 168} {x : Fin 6 → ℝ}
    (hx : (CT755Cell10.leafB j).mem x) : ∀ i, 0 < x i :=
  fun i => lt_of_lt_of_le
    (show (0 : ℝ) < ((CT755Cell10.leafLo j i).toQ : ℝ) by
      exact_mod_cast leafLo_pos j i)
    (hx i).1

/-- `0 ≤ x i` on any cell leaf box. -/
theorem leaf_hnonneg {j : Fin 168} {x : Fin 6 → ℝ}
    (hx : (CT755Cell10.leafB j).mem x) : ∀ i, 0 ≤ x i :=
  fun i => le_of_lt (leaf_hpos hx i)

theorem dxp_1744 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨2, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨2, by decide⟩ i) (CT755Cell10.leafHi ⟨2, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨2, by decide⟩ i) (CT755Cell10.leafHi ⟨2, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1749 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨7, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨7, by decide⟩ i) (CT755Cell10.leafHi ⟨7, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨7, by decide⟩ i) (CT755Cell10.leafHi ⟨7, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1752 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨10, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨10, by decide⟩ i) (CT755Cell10.leafHi ⟨10, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨10, by decide⟩ i) (CT755Cell10.leafHi ⟨10, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1754 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨12, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨12, by decide⟩ i) (CT755Cell10.leafHi ⟨12, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨12, by decide⟩ i) (CT755Cell10.leafHi ⟨12, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1755 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨13, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨13, by decide⟩ i) (CT755Cell10.leafHi ⟨13, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨13, by decide⟩ i) (CT755Cell10.leafHi ⟨13, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1757 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨15, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨15, by decide⟩ i) (CT755Cell10.leafHi ⟨15, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨15, by decide⟩ i) (CT755Cell10.leafHi ⟨15, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1758 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨16, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨16, by decide⟩ i) (CT755Cell10.leafHi ⟨16, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨16, by decide⟩ i) (CT755Cell10.leafHi ⟨16, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1759 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨17, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨17, by decide⟩ i) (CT755Cell10.leafHi ⟨17, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨17, by decide⟩ i) (CT755Cell10.leafHi ⟨17, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1761 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨19, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨19, by decide⟩ i) (CT755Cell10.leafHi ⟨19, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨19, by decide⟩ i) (CT755Cell10.leafHi ⟨19, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1762 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨20, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨20, by decide⟩ i) (CT755Cell10.leafHi ⟨20, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨20, by decide⟩ i) (CT755Cell10.leafHi ⟨20, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1764 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨22, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨22, by decide⟩ i) (CT755Cell10.leafHi ⟨22, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨22, by decide⟩ i) (CT755Cell10.leafHi ⟨22, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1765 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨23, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨23, by decide⟩ i) (CT755Cell10.leafHi ⟨23, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨23, by decide⟩ i) (CT755Cell10.leafHi ⟨23, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1766 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨24, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨24, by decide⟩ i) (CT755Cell10.leafHi ⟨24, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨24, by decide⟩ i) (CT755Cell10.leafHi ⟨24, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1768 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨26, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨26, by decide⟩ i) (CT755Cell10.leafHi ⟨26, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨26, by decide⟩ i) (CT755Cell10.leafHi ⟨26, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1769 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨27, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨27, by decide⟩ i) (CT755Cell10.leafHi ⟨27, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨27, by decide⟩ i) (CT755Cell10.leafHi ⟨27, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1771 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨29, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨29, by decide⟩ i) (CT755Cell10.leafHi ⟨29, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨29, by decide⟩ i) (CT755Cell10.leafHi ⟨29, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1772 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨30, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨30, by decide⟩ i) (CT755Cell10.leafHi ⟨30, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨30, by decide⟩ i) (CT755Cell10.leafHi ⟨30, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1774 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨32, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨32, by decide⟩ i) (CT755Cell10.leafHi ⟨32, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨32, by decide⟩ i) (CT755Cell10.leafHi ⟨32, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1775 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨33, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨33, by decide⟩ i) (CT755Cell10.leafHi ⟨33, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨33, by decide⟩ i) (CT755Cell10.leafHi ⟨33, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1776 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨34, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨34, by decide⟩ i) (CT755Cell10.leafHi ⟨34, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨34, by decide⟩ i) (CT755Cell10.leafHi ⟨34, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1777 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨35, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨35, by decide⟩ i) (CT755Cell10.leafHi ⟨35, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨35, by decide⟩ i) (CT755Cell10.leafHi ⟨35, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1780 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨38, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨38, by decide⟩ i) (CT755Cell10.leafHi ⟨38, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨38, by decide⟩ i) (CT755Cell10.leafHi ⟨38, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1781 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨39, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨39, by decide⟩ i) (CT755Cell10.leafHi ⟨39, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨39, by decide⟩ i) (CT755Cell10.leafHi ⟨39, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1784 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨42, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨42, by decide⟩ i) (CT755Cell10.leafHi ⟨42, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨42, by decide⟩ i) (CT755Cell10.leafHi ⟨42, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1786 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨44, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨44, by decide⟩ i) (CT755Cell10.leafHi ⟨44, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨44, by decide⟩ i) (CT755Cell10.leafHi ⟨44, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1787 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨45, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨45, by decide⟩ i) (CT755Cell10.leafHi ⟨45, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨45, by decide⟩ i) (CT755Cell10.leafHi ⟨45, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1791 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨49, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨49, by decide⟩ i) (CT755Cell10.leafHi ⟨49, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨49, by decide⟩ i) (CT755Cell10.leafHi ⟨49, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1793 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨51, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨51, by decide⟩ i) (CT755Cell10.leafHi ⟨51, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨51, by decide⟩ i) (CT755Cell10.leafHi ⟨51, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1796 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨54, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨54, by decide⟩ i) (CT755Cell10.leafHi ⟨54, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨54, by decide⟩ i) (CT755Cell10.leafHi ⟨54, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1799 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨57, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨57, by decide⟩ i) (CT755Cell10.leafHi ⟨57, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨57, by decide⟩ i) (CT755Cell10.leafHi ⟨57, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1800 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨58, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨58, by decide⟩ i) (CT755Cell10.leafHi ⟨58, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨58, by decide⟩ i) (CT755Cell10.leafHi ⟨58, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1803 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨61, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨61, by decide⟩ i) (CT755Cell10.leafHi ⟨61, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨61, by decide⟩ i) (CT755Cell10.leafHi ⟨61, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1806 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨64, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨64, by decide⟩ i) (CT755Cell10.leafHi ⟨64, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨64, by decide⟩ i) (CT755Cell10.leafHi ⟨64, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1808 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨66, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨66, by decide⟩ i) (CT755Cell10.leafHi ⟨66, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨66, by decide⟩ i) (CT755Cell10.leafHi ⟨66, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1811 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨69, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨69, by decide⟩ i) (CT755Cell10.leafHi ⟨69, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨69, by decide⟩ i) (CT755Cell10.leafHi ⟨69, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1816 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨74, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨74, by decide⟩ i) (CT755Cell10.leafHi ⟨74, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨74, by decide⟩ i) (CT755Cell10.leafHi ⟨74, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1819 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨77, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨77, by decide⟩ i) (CT755Cell10.leafHi ⟨77, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨77, by decide⟩ i) (CT755Cell10.leafHi ⟨77, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1821 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨79, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨79, by decide⟩ i) (CT755Cell10.leafHi ⟨79, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨79, by decide⟩ i) (CT755Cell10.leafHi ⟨79, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1822 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨80, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨80, by decide⟩ i) (CT755Cell10.leafHi ⟨80, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨80, by decide⟩ i) (CT755Cell10.leafHi ⟨80, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1823 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨81, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨81, by decide⟩ i) (CT755Cell10.leafHi ⟨81, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨81, by decide⟩ i) (CT755Cell10.leafHi ⟨81, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1825 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨83, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨83, by decide⟩ i) (CT755Cell10.leafHi ⟨83, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨83, by decide⟩ i) (CT755Cell10.leafHi ⟨83, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1829 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨87, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨87, by decide⟩ i) (CT755Cell10.leafHi ⟨87, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨87, by decide⟩ i) (CT755Cell10.leafHi ⟨87, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1834 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨92, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨92, by decide⟩ i) (CT755Cell10.leafHi ⟨92, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨92, by decide⟩ i) (CT755Cell10.leafHi ⟨92, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1839 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨97, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨97, by decide⟩ i) (CT755Cell10.leafHi ⟨97, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨97, by decide⟩ i) (CT755Cell10.leafHi ⟨97, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1841 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨99, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨99, by decide⟩ i) (CT755Cell10.leafHi ⟨99, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨99, by decide⟩ i) (CT755Cell10.leafHi ⟨99, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1842 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨100, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨100, by decide⟩ i) (CT755Cell10.leafHi ⟨100, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨100, by decide⟩ i) (CT755Cell10.leafHi ⟨100, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1843 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨101, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨101, by decide⟩ i) (CT755Cell10.leafHi ⟨101, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨101, by decide⟩ i) (CT755Cell10.leafHi ⟨101, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1844 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨102, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨102, by decide⟩ i) (CT755Cell10.leafHi ⟨102, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨102, by decide⟩ i) (CT755Cell10.leafHi ⟨102, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1845 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨103, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨103, by decide⟩ i) (CT755Cell10.leafHi ⟨103, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨103, by decide⟩ i) (CT755Cell10.leafHi ⟨103, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1846 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨104, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨104, by decide⟩ i) (CT755Cell10.leafHi ⟨104, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨104, by decide⟩ i) (CT755Cell10.leafHi ⟨104, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1847 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨105, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨105, by decide⟩ i) (CT755Cell10.leafHi ⟨105, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨105, by decide⟩ i) (CT755Cell10.leafHi ⟨105, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1848 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨106, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨106, by decide⟩ i) (CT755Cell10.leafHi ⟨106, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨106, by decide⟩ i) (CT755Cell10.leafHi ⟨106, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1849 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨107, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨107, by decide⟩ i) (CT755Cell10.leafHi ⟨107, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨107, by decide⟩ i) (CT755Cell10.leafHi ⟨107, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1850 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨108, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨108, by decide⟩ i) (CT755Cell10.leafHi ⟨108, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨108, by decide⟩ i) (CT755Cell10.leafHi ⟨108, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1851 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨109, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨109, by decide⟩ i) (CT755Cell10.leafHi ⟨109, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨109, by decide⟩ i) (CT755Cell10.leafHi ⟨109, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1852 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨110, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨110, by decide⟩ i) (CT755Cell10.leafHi ⟨110, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨110, by decide⟩ i) (CT755Cell10.leafHi ⟨110, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1853 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨111, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨111, by decide⟩ i) (CT755Cell10.leafHi ⟨111, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨111, by decide⟩ i) (CT755Cell10.leafHi ⟨111, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1854 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨112, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨112, by decide⟩ i) (CT755Cell10.leafHi ⟨112, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨112, by decide⟩ i) (CT755Cell10.leafHi ⟨112, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1855 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨113, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨113, by decide⟩ i) (CT755Cell10.leafHi ⟨113, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨113, by decide⟩ i) (CT755Cell10.leafHi ⟨113, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1856 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨114, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨114, by decide⟩ i) (CT755Cell10.leafHi ⟨114, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨114, by decide⟩ i) (CT755Cell10.leafHi ⟨114, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1857 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨115, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨115, by decide⟩ i) (CT755Cell10.leafHi ⟨115, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨115, by decide⟩ i) (CT755Cell10.leafHi ⟨115, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1858 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨116, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨116, by decide⟩ i) (CT755Cell10.leafHi ⟨116, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨116, by decide⟩ i) (CT755Cell10.leafHi ⟨116, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1860 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨118, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨118, by decide⟩ i) (CT755Cell10.leafHi ⟨118, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨118, by decide⟩ i) (CT755Cell10.leafHi ⟨118, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1861 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨119, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨119, by decide⟩ i) (CT755Cell10.leafHi ⟨119, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨119, by decide⟩ i) (CT755Cell10.leafHi ⟨119, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1862 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨120, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨120, by decide⟩ i) (CT755Cell10.leafHi ⟨120, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨120, by decide⟩ i) (CT755Cell10.leafHi ⟨120, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1863 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨121, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨121, by decide⟩ i) (CT755Cell10.leafHi ⟨121, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨121, by decide⟩ i) (CT755Cell10.leafHi ⟨121, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1864 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨122, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨122, by decide⟩ i) (CT755Cell10.leafHi ⟨122, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨122, by decide⟩ i) (CT755Cell10.leafHi ⟨122, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1865 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨123, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨123, by decide⟩ i) (CT755Cell10.leafHi ⟨123, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨123, by decide⟩ i) (CT755Cell10.leafHi ⟨123, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1866 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨124, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨124, by decide⟩ i) (CT755Cell10.leafHi ⟨124, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨124, by decide⟩ i) (CT755Cell10.leafHi ⟨124, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1867 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨125, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨125, by decide⟩ i) (CT755Cell10.leafHi ⟨125, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨125, by decide⟩ i) (CT755Cell10.leafHi ⟨125, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1868 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨126, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨126, by decide⟩ i) (CT755Cell10.leafHi ⟨126, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨126, by decide⟩ i) (CT755Cell10.leafHi ⟨126, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1869 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨127, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨127, by decide⟩ i) (CT755Cell10.leafHi ⟨127, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨127, by decide⟩ i) (CT755Cell10.leafHi ⟨127, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1870 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨128, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨128, by decide⟩ i) (CT755Cell10.leafHi ⟨128, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨128, by decide⟩ i) (CT755Cell10.leafHi ⟨128, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1872 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨130, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨130, by decide⟩ i) (CT755Cell10.leafHi ⟨130, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨130, by decide⟩ i) (CT755Cell10.leafHi ⟨130, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1873 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨131, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨131, by decide⟩ i) (CT755Cell10.leafHi ⟨131, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨131, by decide⟩ i) (CT755Cell10.leafHi ⟨131, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1874 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨132, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨132, by decide⟩ i) (CT755Cell10.leafHi ⟨132, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨132, by decide⟩ i) (CT755Cell10.leafHi ⟨132, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1875 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨133, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨133, by decide⟩ i) (CT755Cell10.leafHi ⟨133, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨133, by decide⟩ i) (CT755Cell10.leafHi ⟨133, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1877 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨135, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨135, by decide⟩ i) (CT755Cell10.leafHi ⟨135, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨135, by decide⟩ i) (CT755Cell10.leafHi ⟨135, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1878 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨136, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨136, by decide⟩ i) (CT755Cell10.leafHi ⟨136, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨136, by decide⟩ i) (CT755Cell10.leafHi ⟨136, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1879 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨137, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨137, by decide⟩ i) (CT755Cell10.leafHi ⟨137, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨137, by decide⟩ i) (CT755Cell10.leafHi ⟨137, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1880 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨138, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨138, by decide⟩ i) (CT755Cell10.leafHi ⟨138, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨138, by decide⟩ i) (CT755Cell10.leafHi ⟨138, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1881 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨139, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨139, by decide⟩ i) (CT755Cell10.leafHi ⟨139, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨139, by decide⟩ i) (CT755Cell10.leafHi ⟨139, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1882 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨140, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨140, by decide⟩ i) (CT755Cell10.leafHi ⟨140, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨140, by decide⟩ i) (CT755Cell10.leafHi ⟨140, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1883 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨141, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨141, by decide⟩ i) (CT755Cell10.leafHi ⟨141, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨141, by decide⟩ i) (CT755Cell10.leafHi ⟨141, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1884 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨142, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨142, by decide⟩ i) (CT755Cell10.leafHi ⟨142, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨142, by decide⟩ i) (CT755Cell10.leafHi ⟨142, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1885 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨143, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨143, by decide⟩ i) (CT755Cell10.leafHi ⟨143, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨143, by decide⟩ i) (CT755Cell10.leafHi ⟨143, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1886 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨144, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨144, by decide⟩ i) (CT755Cell10.leafHi ⟨144, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨144, by decide⟩ i) (CT755Cell10.leafHi ⟨144, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1887 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨145, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨145, by decide⟩ i) (CT755Cell10.leafHi ⟨145, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨145, by decide⟩ i) (CT755Cell10.leafHi ⟨145, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1888 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨146, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨146, by decide⟩ i) (CT755Cell10.leafHi ⟨146, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨146, by decide⟩ i) (CT755Cell10.leafHi ⟨146, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1891 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨149, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨149, by decide⟩ i) (CT755Cell10.leafHi ⟨149, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨149, by decide⟩ i) (CT755Cell10.leafHi ⟨149, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1892 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨150, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨150, by decide⟩ i) (CT755Cell10.leafHi ⟨150, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨150, by decide⟩ i) (CT755Cell10.leafHi ⟨150, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1893 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨151, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨151, by decide⟩ i) (CT755Cell10.leafHi ⟨151, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨151, by decide⟩ i) (CT755Cell10.leafHi ⟨151, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1896 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨154, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨154, by decide⟩ i) (CT755Cell10.leafHi ⟨154, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨154, by decide⟩ i) (CT755Cell10.leafHi ⟨154, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1898 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨156, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨156, by decide⟩ i) (CT755Cell10.leafHi ⟨156, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨156, by decide⟩ i) (CT755Cell10.leafHi ⟨156, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1899 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨157, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨157, by decide⟩ i) (CT755Cell10.leafHi ⟨157, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨157, by decide⟩ i) (CT755Cell10.leafHi ⟨157, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1900 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨158, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨158, by decide⟩ i) (CT755Cell10.leafHi ⟨158, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨158, by decide⟩ i) (CT755Cell10.leafHi ⟨158, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1901 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨159, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨159, by decide⟩ i) (CT755Cell10.leafHi ⟨159, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨159, by decide⟩ i) (CT755Cell10.leafHi ⟨159, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1902 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨160, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨160, by decide⟩ i) (CT755Cell10.leafHi ⟨160, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨160, by decide⟩ i) (CT755Cell10.leafHi ⟨160, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1903 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨161, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨161, by decide⟩ i) (CT755Cell10.leafHi ⟨161, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨161, by decide⟩ i) (CT755Cell10.leafHi ⟨161, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1904 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨162, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨162, by decide⟩ i) (CT755Cell10.leafHi ⟨162, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨162, by decide⟩ i) (CT755Cell10.leafHi ⟨162, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1905 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨163, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨163, by decide⟩ i) (CT755Cell10.leafHi ⟨163, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨163, by decide⟩ i) (CT755Cell10.leafHi ⟨163, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1906 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨164, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨164, by decide⟩ i) (CT755Cell10.leafHi ⟨164, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨164, by decide⟩ i) (CT755Cell10.leafHi ⟨164, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1907 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨165, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨165, by decide⟩ i) (CT755Cell10.leafHi ⟨165, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨165, by decide⟩ i) (CT755Cell10.leafHi ⟨165, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1908 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨166, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨166, by decide⟩ i) (CT755Cell10.leafHi ⟨166, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨166, by decide⟩ i) (CT755Cell10.leafHi ⟨166, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1909 (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨167, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell10.leafLo ⟨167, by decide⟩ i) (CT755Cell10.leafHi ⟨167, by decide⟩ i)) (fun i => halfQ (CT755Cell10.leafLo ⟨167, by decide⟩ i) (CT755Cell10.leafHi ⟨167, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- The cell leaves as one dispatch. -/
theorem all_leaves (j : Fin 168) : ∀ x : Fin 6 → ℝ,
    (CT755Cell10.leafB j).mem x → SB755.P x := by
  intro x hx
  fin_cases j
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B4.L1742.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B1.L1743.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1744 x hx) (P2LmainB24.L1744.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B4.L1745.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B1.L1746.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B4.L1747.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B1.L1748.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1749 x hx) (P2LmainB24.L1749.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B4.L1750.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B1.L1751.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1752 x hx) (P2LmainB24.L1752.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B4.L1753.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1754 x hx) (P2LmainB25.L1754.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1755 x hx) (P2LmainB25.L1755.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B4.L1756.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1757 x hx) (P2LmainB25.L1757.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1758 x hx) (P2LmainB25.L1758.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1759 x hx) (P2LmainB25.L1759.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B4.L1760.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1761 x hx) (P2LmainB25.L1761.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1762 x hx) (P2LmainB25.L1762.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B4.L1763.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1764 x hx) (P2LmainB25.L1764.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1765 x hx) (P2LmainB25.L1765.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1766 x hx) (P2LmainB25.L1766.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B4.L1767.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1768 x hx) (P2LmainB25.L1768.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1769 x hx) (P2LmainB25.L1769.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B4.L1770.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1771 x hx) (P2LmainB25.L1771.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1772 x hx) (P2LmainB25.L1772.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B4.L1773.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1774 x hx) (P2LmainB25.L1774.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1775 x hx) (P2LmainB25.L1775.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1776 x hx) (P2LmainB25.L1776.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1777 x hx) (P2LmainB25.L1777.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B4.L1778.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B4.L1779.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1780 x hx) (P2LmainB25.L1780.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1781 x hx) (P2LmainB25.L1781.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B5.L1782.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B5.L1783.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1784 x hx) (P2LmainB25.L1784.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B5.L1785.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1786 x hx) (P2LmainB25.L1786.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1787 x hx) (P2LmainB25.L1787.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B5.L1788.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B5.L1789.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B5.L1790.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1791 x hx) (P2LmainB25.L1791.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B5.L1792.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1793 x hx) (P2LmainB25.L1793.target_pos x hx)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B1.L1794.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B1.L1795.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1796 x hx) (P2LmainB26.L1796.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B5.L1797.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_s45 (by have h := P2Ls45B1.L1798.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1799 x hx) (P2LmainB26.L1799.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1800 x hx) (P2LmainB26.L1800.target_pos x hx)
  · exact disj_s45 (by have h := P2Ls45B1.L1801.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B1.L1802.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1803 x hx) (P2LmainB26.L1803.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B5.L1804.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B1.L1805.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1806 x hx) (P2LmainB26.L1806.target_pos x hx)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B1.L1807.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1808 x hx) (P2LmainB26.L1808.target_pos x hx)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B1.L1809.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B5.L1810.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1811 x hx) (P2LmainB26.L1811.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B5.L1812.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_s45 (by have h := P2Ls45B1.L1813.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B5.L1814.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B1.L1815.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1816 x hx) (P2LmainB26.L1816.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B5.L1817.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B1.L1818.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1819 x hx) (P2LmainB26.L1819.target_pos x hx)
  · exact disj_s45 (by have h := P2Ls45B1.L1820.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1821 x hx) (P2LmainB26.L1821.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1822 x hx) (P2LmainB26.L1822.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1823 x hx) (P2LmainB26.L1823.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B5.L1824.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1825 x hx) (P2LmainB26.L1825.target_pos x hx)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B1.L1826.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B5.L1827.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B1.L1828.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1829 x hx) (P2LmainB26.L1829.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B5.L1830.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_s45 (by have h := P2Ls45B1.L1831.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B5.L1832.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B1.L1833.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1834 x hx) (P2LmainB26.L1834.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B5.L1835.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B1.L1836.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B5.L1837.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B5.L1838.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1839 x hx) (P2LmainB26.L1839.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B5.L1840.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1841 x hx) (P2LmainB26.L1841.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1842 x hx) (P2LmainB26.L1842.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1843 x hx) (P2LmainB26.L1843.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1844 x hx) (P2LmainB26.L1844.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1845 x hx) (P2LmainB26.L1845.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1846 x hx) (P2LmainB26.L1846.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1847 x hx) (P2LmainB26.L1847.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1848 x hx) (P2LmainB26.L1848.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1849 x hx) (P2LmainB26.L1849.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1850 x hx) (P2LmainB27.L1850.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1851 x hx) (P2LmainB27.L1851.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1852 x hx) (P2LmainB27.L1852.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1853 x hx) (P2LmainB27.L1853.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1854 x hx) (P2LmainB27.L1854.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1855 x hx) (P2LmainB27.L1855.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1856 x hx) (P2LmainB27.L1856.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1857 x hx) (P2LmainB27.L1857.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1858 x hx) (P2LmainB27.L1858.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B5.L1859.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1860 x hx) (P2LmainB27.L1860.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1861 x hx) (P2LmainB27.L1861.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1862 x hx) (P2LmainB27.L1862.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1863 x hx) (P2LmainB27.L1863.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1864 x hx) (P2LmainB27.L1864.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1865 x hx) (P2LmainB27.L1865.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1866 x hx) (P2LmainB27.L1866.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1867 x hx) (P2LmainB27.L1867.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1868 x hx) (P2LmainB27.L1868.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1869 x hx) (P2LmainB27.L1869.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1870 x hx) (P2LmainB27.L1870.target_pos x hx)
  · exact disj_s45 (by have h := P2Ls45B1.L1871.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1872 x hx) (P2LmainB27.L1872.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1873 x hx) (P2LmainB27.L1873.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1874 x hx) (P2LmainB27.L1874.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1875 x hx) (P2LmainB27.L1875.target_pos x hx)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B1.L1876.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1877 x hx) (P2LmainB27.L1877.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1878 x hx) (P2LmainB28.L1878.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1879 x hx) (P2LmainB28.L1879.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1880 x hx) (P2LmainB28.L1880.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1881 x hx) (P2LmainB28.L1881.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1882 x hx) (P2LmainB28.L1882.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1883 x hx) (P2LmainB28.L1883.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1884 x hx) (P2LmainB28.L1884.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1885 x hx) (P2LmainB28.L1885.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1886 x hx) (P2LmainB28.L1886.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1887 x hx) (P2LmainB28.L1887.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1888 x hx) (P2LmainB28.L1888.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B5.L1889.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_s45 (by have h := P2Ls45B1.L1890.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1891 x hx) (P2LmainB28.L1891.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1892 x hx) (P2LmainB28.L1892.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1893 x hx) (P2LmainB28.L1893.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B5.L1894.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B1.L1895.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1896 x hx) (P2LmainB28.L1896.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B5.L1897.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1898 x hx) (P2LmainB28.L1898.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1899 x hx) (P2LmainB28.L1899.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1900 x hx) (P2LmainB28.L1900.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1901 x hx) (P2LmainB28.L1901.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1902 x hx) (P2LmainB28.L1902.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1903 x hx) (P2LmainB28.L1903.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1904 x hx) (P2LmainB28.L1904.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1905 x hx) (P2LmainB28.L1905.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1906 x hx) (P2LmainB28.L1906.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1907 x hx) (P2LmainB28.L1907.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1908 x hx) (P2LmainB29.L1908.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1909 x hx) (P2LmainB29.L1909.target_pos x hx)

/-- **Cell cover**: the whole cell box satisfies the cover predicate. -/
theorem cell_cover (x : Fin 6 → ℝ) (hx : (SB755.cellBox 10).mem x) :
    SB755.P x :=
  CT755Cell10.coverTree_covers (fun j => all_leaves j) x hx

end

#print axioms cell_cover

end RT755Cell10
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
