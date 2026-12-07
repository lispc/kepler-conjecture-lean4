/-
P2RT7 — lane `t11-222-srccompact-w1` (2026-12-07).

Cell 7: 133 leaves (main:62, c234:1, c126:2, c135:38, s45:30).
Per-leaf disjunct dispatch + the cell cover through `CT755Cell7.coverTree`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.DeltaXTaylor
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Disj
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc126B1
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc135B3
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc135B4
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc234B1
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB18
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB19
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB20
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Ls45B0
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Ls45B1

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot755
namespace RT755Cell7

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero toQ_lt toQ_dZero)

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section

/-- Every cell leaf box has a strictly positive lower corner. -/
theorem leafLo_pos (j : Fin 133) (i : Fin 6) :
    (0 : ℚ) < ((CT755Cell7.leafLo j i).toQ) := by
  have h : (dZero.lt (CT755Cell7.leafLo j i)) = true := by
    revert j i
    decide +kernel
  have h2 := (toQ_lt dZero (CT755Cell7.leafLo j i)).mp h
  rwa [toQ_dZero] at h2

/-- `0 < x i` on any cell leaf box. -/
theorem leaf_hpos {j : Fin 133} {x : Fin 6 → ℝ}
    (hx : (CT755Cell7.leafB j).mem x) : ∀ i, 0 < x i :=
  fun i => lt_of_lt_of_le
    (show (0 : ℝ) < ((CT755Cell7.leafLo j i).toQ : ℝ) by
      exact_mod_cast leafLo_pos j i)
    (hx i).1

/-- `0 ≤ x i` on any cell leaf box. -/
theorem leaf_hnonneg {j : Fin 133} {x : Fin 6 → ℝ}
    (hx : (CT755Cell7.leafB j).mem x) : ∀ i, 0 ≤ x i :=
  fun i => le_of_lt (leaf_hpos hx i)

theorem dxp_1426 (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨9, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell7.leafLo ⟨9, by decide⟩ i) (CT755Cell7.leafHi ⟨9, by decide⟩ i)) (fun i => halfQ (CT755Cell7.leafLo ⟨9, by decide⟩ i) (CT755Cell7.leafHi ⟨9, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1429 (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨12, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell7.leafLo ⟨12, by decide⟩ i) (CT755Cell7.leafHi ⟨12, by decide⟩ i)) (fun i => halfQ (CT755Cell7.leafLo ⟨12, by decide⟩ i) (CT755Cell7.leafHi ⟨12, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1433 (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨16, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell7.leafLo ⟨16, by decide⟩ i) (CT755Cell7.leafHi ⟨16, by decide⟩ i)) (fun i => halfQ (CT755Cell7.leafLo ⟨16, by decide⟩ i) (CT755Cell7.leafHi ⟨16, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1435 (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨18, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell7.leafLo ⟨18, by decide⟩ i) (CT755Cell7.leafHi ⟨18, by decide⟩ i)) (fun i => halfQ (CT755Cell7.leafLo ⟨18, by decide⟩ i) (CT755Cell7.leafHi ⟨18, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1438 (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨21, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell7.leafLo ⟨21, by decide⟩ i) (CT755Cell7.leafHi ⟨21, by decide⟩ i)) (fun i => halfQ (CT755Cell7.leafLo ⟨21, by decide⟩ i) (CT755Cell7.leafHi ⟨21, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1441 (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨24, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell7.leafLo ⟨24, by decide⟩ i) (CT755Cell7.leafHi ⟨24, by decide⟩ i)) (fun i => halfQ (CT755Cell7.leafLo ⟨24, by decide⟩ i) (CT755Cell7.leafHi ⟨24, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1443 (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨26, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell7.leafLo ⟨26, by decide⟩ i) (CT755Cell7.leafHi ⟨26, by decide⟩ i)) (fun i => halfQ (CT755Cell7.leafLo ⟨26, by decide⟩ i) (CT755Cell7.leafHi ⟨26, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1444 (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨27, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell7.leafLo ⟨27, by decide⟩ i) (CT755Cell7.leafHi ⟨27, by decide⟩ i)) (fun i => halfQ (CT755Cell7.leafLo ⟨27, by decide⟩ i) (CT755Cell7.leafHi ⟨27, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1448 (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨31, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell7.leafLo ⟨31, by decide⟩ i) (CT755Cell7.leafHi ⟨31, by decide⟩ i)) (fun i => halfQ (CT755Cell7.leafLo ⟨31, by decide⟩ i) (CT755Cell7.leafHi ⟨31, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1449 (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨32, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell7.leafLo ⟨32, by decide⟩ i) (CT755Cell7.leafHi ⟨32, by decide⟩ i)) (fun i => halfQ (CT755Cell7.leafLo ⟨32, by decide⟩ i) (CT755Cell7.leafHi ⟨32, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1452 (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨35, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell7.leafLo ⟨35, by decide⟩ i) (CT755Cell7.leafHi ⟨35, by decide⟩ i)) (fun i => halfQ (CT755Cell7.leafLo ⟨35, by decide⟩ i) (CT755Cell7.leafHi ⟨35, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1461 (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨44, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell7.leafLo ⟨44, by decide⟩ i) (CT755Cell7.leafHi ⟨44, by decide⟩ i)) (fun i => halfQ (CT755Cell7.leafLo ⟨44, by decide⟩ i) (CT755Cell7.leafHi ⟨44, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1463 (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨46, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell7.leafLo ⟨46, by decide⟩ i) (CT755Cell7.leafHi ⟨46, by decide⟩ i)) (fun i => halfQ (CT755Cell7.leafLo ⟨46, by decide⟩ i) (CT755Cell7.leafHi ⟨46, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1464 (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨47, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell7.leafLo ⟨47, by decide⟩ i) (CT755Cell7.leafHi ⟨47, by decide⟩ i)) (fun i => halfQ (CT755Cell7.leafLo ⟨47, by decide⟩ i) (CT755Cell7.leafHi ⟨47, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1465 (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨48, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell7.leafLo ⟨48, by decide⟩ i) (CT755Cell7.leafHi ⟨48, by decide⟩ i)) (fun i => halfQ (CT755Cell7.leafLo ⟨48, by decide⟩ i) (CT755Cell7.leafHi ⟨48, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1466 (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨49, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell7.leafLo ⟨49, by decide⟩ i) (CT755Cell7.leafHi ⟨49, by decide⟩ i)) (fun i => halfQ (CT755Cell7.leafLo ⟨49, by decide⟩ i) (CT755Cell7.leafHi ⟨49, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1467 (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨50, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell7.leafLo ⟨50, by decide⟩ i) (CT755Cell7.leafHi ⟨50, by decide⟩ i)) (fun i => halfQ (CT755Cell7.leafLo ⟨50, by decide⟩ i) (CT755Cell7.leafHi ⟨50, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1470 (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨53, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell7.leafLo ⟨53, by decide⟩ i) (CT755Cell7.leafHi ⟨53, by decide⟩ i)) (fun i => halfQ (CT755Cell7.leafLo ⟨53, by decide⟩ i) (CT755Cell7.leafHi ⟨53, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1472 (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨55, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell7.leafLo ⟨55, by decide⟩ i) (CT755Cell7.leafHi ⟨55, by decide⟩ i)) (fun i => halfQ (CT755Cell7.leafLo ⟨55, by decide⟩ i) (CT755Cell7.leafHi ⟨55, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1477 (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨60, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell7.leafLo ⟨60, by decide⟩ i) (CT755Cell7.leafHi ⟨60, by decide⟩ i)) (fun i => halfQ (CT755Cell7.leafLo ⟨60, by decide⟩ i) (CT755Cell7.leafHi ⟨60, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1480 (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨63, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell7.leafLo ⟨63, by decide⟩ i) (CT755Cell7.leafHi ⟨63, by decide⟩ i)) (fun i => halfQ (CT755Cell7.leafLo ⟨63, by decide⟩ i) (CT755Cell7.leafHi ⟨63, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1484 (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨67, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell7.leafLo ⟨67, by decide⟩ i) (CT755Cell7.leafHi ⟨67, by decide⟩ i)) (fun i => halfQ (CT755Cell7.leafLo ⟨67, by decide⟩ i) (CT755Cell7.leafHi ⟨67, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1487 (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨70, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell7.leafLo ⟨70, by decide⟩ i) (CT755Cell7.leafHi ⟨70, by decide⟩ i)) (fun i => halfQ (CT755Cell7.leafLo ⟨70, by decide⟩ i) (CT755Cell7.leafHi ⟨70, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1491 (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨74, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell7.leafLo ⟨74, by decide⟩ i) (CT755Cell7.leafHi ⟨74, by decide⟩ i)) (fun i => halfQ (CT755Cell7.leafLo ⟨74, by decide⟩ i) (CT755Cell7.leafHi ⟨74, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1493 (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨76, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell7.leafLo ⟨76, by decide⟩ i) (CT755Cell7.leafHi ⟨76, by decide⟩ i)) (fun i => halfQ (CT755Cell7.leafLo ⟨76, by decide⟩ i) (CT755Cell7.leafHi ⟨76, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1494 (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨77, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell7.leafLo ⟨77, by decide⟩ i) (CT755Cell7.leafHi ⟨77, by decide⟩ i)) (fun i => halfQ (CT755Cell7.leafLo ⟨77, by decide⟩ i) (CT755Cell7.leafHi ⟨77, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1495 (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨78, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell7.leafLo ⟨78, by decide⟩ i) (CT755Cell7.leafHi ⟨78, by decide⟩ i)) (fun i => halfQ (CT755Cell7.leafLo ⟨78, by decide⟩ i) (CT755Cell7.leafHi ⟨78, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1499 (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨82, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell7.leafLo ⟨82, by decide⟩ i) (CT755Cell7.leafHi ⟨82, by decide⟩ i)) (fun i => halfQ (CT755Cell7.leafLo ⟨82, by decide⟩ i) (CT755Cell7.leafHi ⟨82, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1500 (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨83, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell7.leafLo ⟨83, by decide⟩ i) (CT755Cell7.leafHi ⟨83, by decide⟩ i)) (fun i => halfQ (CT755Cell7.leafLo ⟨83, by decide⟩ i) (CT755Cell7.leafHi ⟨83, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1503 (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨86, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell7.leafLo ⟨86, by decide⟩ i) (CT755Cell7.leafHi ⟨86, by decide⟩ i)) (fun i => halfQ (CT755Cell7.leafLo ⟨86, by decide⟩ i) (CT755Cell7.leafHi ⟨86, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1507 (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨90, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell7.leafLo ⟨90, by decide⟩ i) (CT755Cell7.leafHi ⟨90, by decide⟩ i)) (fun i => halfQ (CT755Cell7.leafLo ⟨90, by decide⟩ i) (CT755Cell7.leafHi ⟨90, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1508 (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨91, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell7.leafLo ⟨91, by decide⟩ i) (CT755Cell7.leafHi ⟨91, by decide⟩ i)) (fun i => halfQ (CT755Cell7.leafLo ⟨91, by decide⟩ i) (CT755Cell7.leafHi ⟨91, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1509 (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨92, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell7.leafLo ⟨92, by decide⟩ i) (CT755Cell7.leafHi ⟨92, by decide⟩ i)) (fun i => halfQ (CT755Cell7.leafLo ⟨92, by decide⟩ i) (CT755Cell7.leafHi ⟨92, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1510 (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨93, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell7.leafLo ⟨93, by decide⟩ i) (CT755Cell7.leafHi ⟨93, by decide⟩ i)) (fun i => halfQ (CT755Cell7.leafLo ⟨93, by decide⟩ i) (CT755Cell7.leafHi ⟨93, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1511 (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨94, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell7.leafLo ⟨94, by decide⟩ i) (CT755Cell7.leafHi ⟨94, by decide⟩ i)) (fun i => halfQ (CT755Cell7.leafLo ⟨94, by decide⟩ i) (CT755Cell7.leafHi ⟨94, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1512 (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨95, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell7.leafLo ⟨95, by decide⟩ i) (CT755Cell7.leafHi ⟨95, by decide⟩ i)) (fun i => halfQ (CT755Cell7.leafLo ⟨95, by decide⟩ i) (CT755Cell7.leafHi ⟨95, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1513 (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨96, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell7.leafLo ⟨96, by decide⟩ i) (CT755Cell7.leafHi ⟨96, by decide⟩ i)) (fun i => halfQ (CT755Cell7.leafLo ⟨96, by decide⟩ i) (CT755Cell7.leafHi ⟨96, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1515 (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨98, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell7.leafLo ⟨98, by decide⟩ i) (CT755Cell7.leafHi ⟨98, by decide⟩ i)) (fun i => halfQ (CT755Cell7.leafLo ⟨98, by decide⟩ i) (CT755Cell7.leafHi ⟨98, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1516 (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨99, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell7.leafLo ⟨99, by decide⟩ i) (CT755Cell7.leafHi ⟨99, by decide⟩ i)) (fun i => halfQ (CT755Cell7.leafLo ⟨99, by decide⟩ i) (CT755Cell7.leafHi ⟨99, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1517 (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨100, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell7.leafLo ⟨100, by decide⟩ i) (CT755Cell7.leafHi ⟨100, by decide⟩ i)) (fun i => halfQ (CT755Cell7.leafLo ⟨100, by decide⟩ i) (CT755Cell7.leafHi ⟨100, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1518 (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨101, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell7.leafLo ⟨101, by decide⟩ i) (CT755Cell7.leafHi ⟨101, by decide⟩ i)) (fun i => halfQ (CT755Cell7.leafLo ⟨101, by decide⟩ i) (CT755Cell7.leafHi ⟨101, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1519 (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨102, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell7.leafLo ⟨102, by decide⟩ i) (CT755Cell7.leafHi ⟨102, by decide⟩ i)) (fun i => halfQ (CT755Cell7.leafLo ⟨102, by decide⟩ i) (CT755Cell7.leafHi ⟨102, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1520 (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨103, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell7.leafLo ⟨103, by decide⟩ i) (CT755Cell7.leafHi ⟨103, by decide⟩ i)) (fun i => halfQ (CT755Cell7.leafLo ⟨103, by decide⟩ i) (CT755Cell7.leafHi ⟨103, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1521 (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨104, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell7.leafLo ⟨104, by decide⟩ i) (CT755Cell7.leafHi ⟨104, by decide⟩ i)) (fun i => halfQ (CT755Cell7.leafLo ⟨104, by decide⟩ i) (CT755Cell7.leafHi ⟨104, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1522 (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨105, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell7.leafLo ⟨105, by decide⟩ i) (CT755Cell7.leafHi ⟨105, by decide⟩ i)) (fun i => halfQ (CT755Cell7.leafLo ⟨105, by decide⟩ i) (CT755Cell7.leafHi ⟨105, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1526 (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨109, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell7.leafLo ⟨109, by decide⟩ i) (CT755Cell7.leafHi ⟨109, by decide⟩ i)) (fun i => halfQ (CT755Cell7.leafLo ⟨109, by decide⟩ i) (CT755Cell7.leafHi ⟨109, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1528 (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨111, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell7.leafLo ⟨111, by decide⟩ i) (CT755Cell7.leafHi ⟨111, by decide⟩ i)) (fun i => halfQ (CT755Cell7.leafLo ⟨111, by decide⟩ i) (CT755Cell7.leafHi ⟨111, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1529 (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨112, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell7.leafLo ⟨112, by decide⟩ i) (CT755Cell7.leafHi ⟨112, by decide⟩ i)) (fun i => halfQ (CT755Cell7.leafLo ⟨112, by decide⟩ i) (CT755Cell7.leafHi ⟨112, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1530 (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨113, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell7.leafLo ⟨113, by decide⟩ i) (CT755Cell7.leafHi ⟨113, by decide⟩ i)) (fun i => halfQ (CT755Cell7.leafLo ⟨113, by decide⟩ i) (CT755Cell7.leafHi ⟨113, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1531 (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨114, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell7.leafLo ⟨114, by decide⟩ i) (CT755Cell7.leafHi ⟨114, by decide⟩ i)) (fun i => halfQ (CT755Cell7.leafLo ⟨114, by decide⟩ i) (CT755Cell7.leafHi ⟨114, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1532 (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨115, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell7.leafLo ⟨115, by decide⟩ i) (CT755Cell7.leafHi ⟨115, by decide⟩ i)) (fun i => halfQ (CT755Cell7.leafLo ⟨115, by decide⟩ i) (CT755Cell7.leafHi ⟨115, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1535 (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨118, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell7.leafLo ⟨118, by decide⟩ i) (CT755Cell7.leafHi ⟨118, by decide⟩ i)) (fun i => halfQ (CT755Cell7.leafLo ⟨118, by decide⟩ i) (CT755Cell7.leafHi ⟨118, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1537 (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨120, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell7.leafLo ⟨120, by decide⟩ i) (CT755Cell7.leafHi ⟨120, by decide⟩ i)) (fun i => halfQ (CT755Cell7.leafLo ⟨120, by decide⟩ i) (CT755Cell7.leafHi ⟨120, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1540 (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨123, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell7.leafLo ⟨123, by decide⟩ i) (CT755Cell7.leafHi ⟨123, by decide⟩ i)) (fun i => halfQ (CT755Cell7.leafLo ⟨123, by decide⟩ i) (CT755Cell7.leafHi ⟨123, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1541 (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨124, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell7.leafLo ⟨124, by decide⟩ i) (CT755Cell7.leafHi ⟨124, by decide⟩ i)) (fun i => halfQ (CT755Cell7.leafLo ⟨124, by decide⟩ i) (CT755Cell7.leafHi ⟨124, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1542 (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨125, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell7.leafLo ⟨125, by decide⟩ i) (CT755Cell7.leafHi ⟨125, by decide⟩ i)) (fun i => halfQ (CT755Cell7.leafLo ⟨125, by decide⟩ i) (CT755Cell7.leafHi ⟨125, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1543 (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨126, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell7.leafLo ⟨126, by decide⟩ i) (CT755Cell7.leafHi ⟨126, by decide⟩ i)) (fun i => halfQ (CT755Cell7.leafLo ⟨126, by decide⟩ i) (CT755Cell7.leafHi ⟨126, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1544 (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨127, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell7.leafLo ⟨127, by decide⟩ i) (CT755Cell7.leafHi ⟨127, by decide⟩ i)) (fun i => halfQ (CT755Cell7.leafLo ⟨127, by decide⟩ i) (CT755Cell7.leafHi ⟨127, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1545 (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨128, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell7.leafLo ⟨128, by decide⟩ i) (CT755Cell7.leafHi ⟨128, by decide⟩ i)) (fun i => halfQ (CT755Cell7.leafLo ⟨128, by decide⟩ i) (CT755Cell7.leafHi ⟨128, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1546 (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨129, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell7.leafLo ⟨129, by decide⟩ i) (CT755Cell7.leafHi ⟨129, by decide⟩ i)) (fun i => halfQ (CT755Cell7.leafLo ⟨129, by decide⟩ i) (CT755Cell7.leafHi ⟨129, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1547 (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨130, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell7.leafLo ⟨130, by decide⟩ i) (CT755Cell7.leafHi ⟨130, by decide⟩ i)) (fun i => halfQ (CT755Cell7.leafLo ⟨130, by decide⟩ i) (CT755Cell7.leafHi ⟨130, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1548 (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨131, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell7.leafLo ⟨131, by decide⟩ i) (CT755Cell7.leafHi ⟨131, by decide⟩ i)) (fun i => halfQ (CT755Cell7.leafLo ⟨131, by decide⟩ i) (CT755Cell7.leafHi ⟨131, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- The cell leaves as one dispatch. -/
theorem all_leaves (j : Fin 133) : ∀ x : Fin 6 → ℝ,
    (CT755Cell7.leafB j).mem x → SB755.P x := by
  intro x hx
  fin_cases j
  · exact disj_s45 (by have h := P2Ls45B0.L1417.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1418.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1419.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1420.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_s45 (by have h := P2Ls45B0.L1421.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_s45 (by have h := P2Ls45B0.L1422.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1423.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_s45 (by have h := P2Ls45B0.L1424.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B1.L1425.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1426 x hx) (P2LmainB18.L1426.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1427.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B1.L1428.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1429 x hx) (P2LmainB18.L1429.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1430.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1431.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_s45 (by have h := P2Ls45B0.L1432.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1433 x hx) (P2LmainB18.L1433.target_pos x hx)
  · exact disj_s45 (by have h := P2Ls45B0.L1434.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1435 x hx) (P2LmainB18.L1435.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1436.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1437.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1438 x hx) (P2LmainB18.L1438.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1439.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_s45 (by have h := P2Ls45B0.L1440.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1441 x hx) (P2LmainB18.L1441.target_pos x hx)
  · exact disj_s45 (by have h := P2Ls45B0.L1442.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1443 x hx) (P2LmainB18.L1443.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1444 x hx) (P2LmainB18.L1444.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1445.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1446.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_s45 (by have h := P2Ls45B0.L1447.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1448 x hx) (P2LmainB18.L1448.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1449 x hx) (P2LmainB18.L1449.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1450.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1451.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1452 x hx) (P2LmainB18.L1452.target_pos x hx)
  · exact disj_s45 (by have h := P2Ls45B0.L1453.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_s45 (by have h := P2Ls45B0.L1454.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1455.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1456.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1457.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_s45 (by have h := P2Ls45B0.L1458.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_s45 (by have h := P2Ls45B0.L1459.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1460.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1461 x hx) (P2LmainB18.L1461.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1462.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1463 x hx) (P2LmainB18.L1463.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1464 x hx) (P2LmainB18.L1464.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1465 x hx) (P2LmainB19.L1465.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1466 x hx) (P2LmainB19.L1466.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1467 x hx) (P2LmainB19.L1467.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1468.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1469.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1470 x hx) (P2LmainB19.L1470.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1471.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1472 x hx) (P2LmainB19.L1472.target_pos x hx)
  · exact disj_s45 (by have h := P2Ls45B0.L1473.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_s45 (by have h := P2Ls45B0.L1474.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1475.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_s45 (by have h := P2Ls45B0.L1476.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1477 x hx) (P2LmainB19.L1477.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1478.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1479.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1480 x hx) (P2LmainB19.L1480.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B4.L1481.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B4.L1482.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_s45 (by have h := P2Ls45B0.L1483.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1484 x hx) (P2LmainB19.L1484.target_pos x hx)
  · exact disj_s45 (by have h := P2Ls45B0.L1485.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B4.L1486.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1487 x hx) (P2LmainB19.L1487.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B4.L1488.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B1.L1489.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_s45 (by have h := P2Ls45B0.L1490.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1491 x hx) (P2LmainB19.L1491.target_pos x hx)
  · exact disj_s45 (by have h := P2Ls45B0.L1492.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1493 x hx) (P2LmainB19.L1493.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1494 x hx) (P2LmainB19.L1494.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1495 x hx) (P2LmainB19.L1495.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B4.L1496.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B4.L1497.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_s45 (by have h := P2Ls45B0.L1498.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1499 x hx) (P2LmainB19.L1499.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1500 x hx) (P2LmainB19.L1500.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B4.L1501.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B4.L1502.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1503 x hx) (P2LmainB19.L1503.target_pos x hx)
  · exact disj_s45 (by have h := P2Ls45B0.L1504.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_s45 (by have h := P2Ls45B1.L1505.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_s45 (by have h := P2Ls45B1.L1506.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1507 x hx) (P2LmainB19.L1507.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1508 x hx) (P2LmainB19.L1508.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1509 x hx) (P2LmainB19.L1509.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1510 x hx) (P2LmainB19.L1510.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1511 x hx) (P2LmainB19.L1511.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1512 x hx) (P2LmainB19.L1512.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1513 x hx) (P2LmainB19.L1513.target_pos x hx)
  · exact disj_s45 (by have h := P2Ls45B1.L1514.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1515 x hx) (P2LmainB19.L1515.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1516 x hx) (P2LmainB19.L1516.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1517 x hx) (P2LmainB20.L1517.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1518 x hx) (P2LmainB20.L1518.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1519 x hx) (P2LmainB20.L1519.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1520 x hx) (P2LmainB20.L1520.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1521 x hx) (P2LmainB20.L1521.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1522 x hx) (P2LmainB20.L1522.target_pos x hx)
  · exact disj_s45 (by have h := P2Ls45B1.L1523.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_s45 (by have h := P2Ls45B1.L1524.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B4.L1525.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1526 x hx) (P2LmainB20.L1526.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B4.L1527.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1528 x hx) (P2LmainB20.L1528.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1529 x hx) (P2LmainB20.L1529.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1530 x hx) (P2LmainB20.L1530.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1531 x hx) (P2LmainB20.L1531.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1532 x hx) (P2LmainB20.L1532.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B4.L1533.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B4.L1534.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1535 x hx) (P2LmainB20.L1535.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B4.L1536.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1537 x hx) (P2LmainB20.L1537.target_pos x hx)
  · exact disj_s45 (by have h := P2Ls45B1.L1538.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_s45 (by have h := P2Ls45B1.L1539.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1540 x hx) (P2LmainB20.L1540.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1541 x hx) (P2LmainB20.L1541.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1542 x hx) (P2LmainB20.L1542.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1543 x hx) (P2LmainB20.L1543.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1544 x hx) (P2LmainB20.L1544.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1545 x hx) (P2LmainB20.L1545.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1546 x hx) (P2LmainB20.L1546.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1547 x hx) (P2LmainB20.L1547.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1548 x hx) (P2LmainB20.L1548.target_pos x hx)
  · exact disj_s45 (by have h := P2Ls45B1.L1549.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)

/-- **Cell cover**: the whole cell box satisfies the cover predicate. -/
theorem cell_cover (x : Fin 6 → ℝ) (hx : (SB755.cellBox 7).mem x) :
    SB755.P x :=
  CT755Cell7.coverTree_covers (fun j => all_leaves j) x hx

end

#print axioms cell_cover

end RT755Cell7
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
