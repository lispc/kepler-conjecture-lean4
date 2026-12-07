/-
P2RT36 — lane `t11-222-srccompact-w1` (2026-12-07).

Cell 36: 262 leaves (main:136, c126:61, c135:45, s56:20).
Per-leaf disjunct dispatch + the cell cover through `CT755Cell36.coverTree`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.DeltaXTaylor
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Disj
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc126B6
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc126B7
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc135B11
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB134
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB135
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB136
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB137
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB138
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB139
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB140
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Ls56B4

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot755
namespace RT755Cell36

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero toQ_lt toQ_dZero)

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section

/-- Every cell leaf box has a strictly positive lower corner. -/
theorem leafLo_pos (j : Fin 262) (i : Fin 6) :
    (0 : ℚ) < ((CT755Cell36.leafLo j i).toQ) := by
  have h : (dZero.lt (CT755Cell36.leafLo j i)) = true := by
    revert j i
    decide +kernel
  have h2 := (toQ_lt dZero (CT755Cell36.leafLo j i)).mp h
  rwa [toQ_dZero] at h2

/-- `0 < x i` on any cell leaf box. -/
theorem leaf_hpos {j : Fin 262} {x : Fin 6 → ℝ}
    (hx : (CT755Cell36.leafB j).mem x) : ∀ i, 0 < x i :=
  fun i => lt_of_lt_of_le
    (show (0 : ℝ) < ((CT755Cell36.leafLo j i).toQ : ℝ) by
      exact_mod_cast leafLo_pos j i)
    (hx i).1

/-- `0 ≤ x i` on any cell leaf box. -/
theorem leaf_hnonneg {j : Fin 262} {x : Fin 6 → ℝ}
    (hx : (CT755Cell36.leafB j).mem x) : ∀ i, 0 ≤ x i :=
  fun i => le_of_lt (leaf_hpos hx i)

theorem dxp_6513 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨2, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨2, by decide⟩ i) (CT755Cell36.leafHi ⟨2, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨2, by decide⟩ i) (CT755Cell36.leafHi ⟨2, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6518 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨7, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨7, by decide⟩ i) (CT755Cell36.leafHi ⟨7, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨7, by decide⟩ i) (CT755Cell36.leafHi ⟨7, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6522 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨11, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨11, by decide⟩ i) (CT755Cell36.leafHi ⟨11, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨11, by decide⟩ i) (CT755Cell36.leafHi ⟨11, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6525 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨14, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨14, by decide⟩ i) (CT755Cell36.leafHi ⟨14, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨14, by decide⟩ i) (CT755Cell36.leafHi ⟨14, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6528 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨17, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨17, by decide⟩ i) (CT755Cell36.leafHi ⟨17, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨17, by decide⟩ i) (CT755Cell36.leafHi ⟨17, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6532 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨21, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨21, by decide⟩ i) (CT755Cell36.leafHi ⟨21, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨21, by decide⟩ i) (CT755Cell36.leafHi ⟨21, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6535 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨24, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨24, by decide⟩ i) (CT755Cell36.leafHi ⟨24, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨24, by decide⟩ i) (CT755Cell36.leafHi ⟨24, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6537 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨26, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨26, by decide⟩ i) (CT755Cell36.leafHi ⟨26, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨26, by decide⟩ i) (CT755Cell36.leafHi ⟨26, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6540 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨29, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨29, by decide⟩ i) (CT755Cell36.leafHi ⟨29, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨29, by decide⟩ i) (CT755Cell36.leafHi ⟨29, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6542 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨31, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨31, by decide⟩ i) (CT755Cell36.leafHi ⟨31, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨31, by decide⟩ i) (CT755Cell36.leafHi ⟨31, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6543 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨32, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨32, by decide⟩ i) (CT755Cell36.leafHi ⟨32, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨32, by decide⟩ i) (CT755Cell36.leafHi ⟨32, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6545 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨34, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨34, by decide⟩ i) (CT755Cell36.leafHi ⟨34, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨34, by decide⟩ i) (CT755Cell36.leafHi ⟨34, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6546 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨35, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨35, by decide⟩ i) (CT755Cell36.leafHi ⟨35, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨35, by decide⟩ i) (CT755Cell36.leafHi ⟨35, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6547 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨36, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨36, by decide⟩ i) (CT755Cell36.leafHi ⟨36, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨36, by decide⟩ i) (CT755Cell36.leafHi ⟨36, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6548 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨37, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨37, by decide⟩ i) (CT755Cell36.leafHi ⟨37, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨37, by decide⟩ i) (CT755Cell36.leafHi ⟨37, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6549 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨38, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨38, by decide⟩ i) (CT755Cell36.leafHi ⟨38, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨38, by decide⟩ i) (CT755Cell36.leafHi ⟨38, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6550 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨39, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨39, by decide⟩ i) (CT755Cell36.leafHi ⟨39, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨39, by decide⟩ i) (CT755Cell36.leafHi ⟨39, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6551 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨40, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨40, by decide⟩ i) (CT755Cell36.leafHi ⟨40, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨40, by decide⟩ i) (CT755Cell36.leafHi ⟨40, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6552 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨41, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨41, by decide⟩ i) (CT755Cell36.leafHi ⟨41, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨41, by decide⟩ i) (CT755Cell36.leafHi ⟨41, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6553 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨42, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨42, by decide⟩ i) (CT755Cell36.leafHi ⟨42, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨42, by decide⟩ i) (CT755Cell36.leafHi ⟨42, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6554 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨43, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨43, by decide⟩ i) (CT755Cell36.leafHi ⟨43, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨43, by decide⟩ i) (CT755Cell36.leafHi ⟨43, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6555 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨44, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨44, by decide⟩ i) (CT755Cell36.leafHi ⟨44, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨44, by decide⟩ i) (CT755Cell36.leafHi ⟨44, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6556 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨45, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨45, by decide⟩ i) (CT755Cell36.leafHi ⟨45, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨45, by decide⟩ i) (CT755Cell36.leafHi ⟨45, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6557 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨46, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨46, by decide⟩ i) (CT755Cell36.leafHi ⟨46, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨46, by decide⟩ i) (CT755Cell36.leafHi ⟨46, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6558 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨47, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨47, by decide⟩ i) (CT755Cell36.leafHi ⟨47, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨47, by decide⟩ i) (CT755Cell36.leafHi ⟨47, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6559 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨48, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨48, by decide⟩ i) (CT755Cell36.leafHi ⟨48, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨48, by decide⟩ i) (CT755Cell36.leafHi ⟨48, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6560 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨49, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨49, by decide⟩ i) (CT755Cell36.leafHi ⟨49, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨49, by decide⟩ i) (CT755Cell36.leafHi ⟨49, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6561 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨50, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨50, by decide⟩ i) (CT755Cell36.leafHi ⟨50, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨50, by decide⟩ i) (CT755Cell36.leafHi ⟨50, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6563 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨52, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨52, by decide⟩ i) (CT755Cell36.leafHi ⟨52, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨52, by decide⟩ i) (CT755Cell36.leafHi ⟨52, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6564 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨53, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨53, by decide⟩ i) (CT755Cell36.leafHi ⟨53, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨53, by decide⟩ i) (CT755Cell36.leafHi ⟨53, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6565 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨54, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨54, by decide⟩ i) (CT755Cell36.leafHi ⟨54, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨54, by decide⟩ i) (CT755Cell36.leafHi ⟨54, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6566 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨55, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨55, by decide⟩ i) (CT755Cell36.leafHi ⟨55, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨55, by decide⟩ i) (CT755Cell36.leafHi ⟨55, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6567 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨56, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨56, by decide⟩ i) (CT755Cell36.leafHi ⟨56, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨56, by decide⟩ i) (CT755Cell36.leafHi ⟨56, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6569 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨58, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨58, by decide⟩ i) (CT755Cell36.leafHi ⟨58, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨58, by decide⟩ i) (CT755Cell36.leafHi ⟨58, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6570 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨59, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨59, by decide⟩ i) (CT755Cell36.leafHi ⟨59, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨59, by decide⟩ i) (CT755Cell36.leafHi ⟨59, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6571 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨60, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨60, by decide⟩ i) (CT755Cell36.leafHi ⟨60, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨60, by decide⟩ i) (CT755Cell36.leafHi ⟨60, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6572 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨61, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨61, by decide⟩ i) (CT755Cell36.leafHi ⟨61, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨61, by decide⟩ i) (CT755Cell36.leafHi ⟨61, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6573 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨62, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨62, by decide⟩ i) (CT755Cell36.leafHi ⟨62, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨62, by decide⟩ i) (CT755Cell36.leafHi ⟨62, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6574 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨63, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨63, by decide⟩ i) (CT755Cell36.leafHi ⟨63, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨63, by decide⟩ i) (CT755Cell36.leafHi ⟨63, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6576 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨65, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨65, by decide⟩ i) (CT755Cell36.leafHi ⟨65, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨65, by decide⟩ i) (CT755Cell36.leafHi ⟨65, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6577 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨66, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨66, by decide⟩ i) (CT755Cell36.leafHi ⟨66, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨66, by decide⟩ i) (CT755Cell36.leafHi ⟨66, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6578 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨67, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨67, by decide⟩ i) (CT755Cell36.leafHi ⟨67, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨67, by decide⟩ i) (CT755Cell36.leafHi ⟨67, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6579 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨68, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨68, by decide⟩ i) (CT755Cell36.leafHi ⟨68, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨68, by decide⟩ i) (CT755Cell36.leafHi ⟨68, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6580 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨69, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨69, by decide⟩ i) (CT755Cell36.leafHi ⟨69, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨69, by decide⟩ i) (CT755Cell36.leafHi ⟨69, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6581 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨70, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨70, by decide⟩ i) (CT755Cell36.leafHi ⟨70, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨70, by decide⟩ i) (CT755Cell36.leafHi ⟨70, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6582 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨71, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨71, by decide⟩ i) (CT755Cell36.leafHi ⟨71, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨71, by decide⟩ i) (CT755Cell36.leafHi ⟨71, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6584 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨73, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨73, by decide⟩ i) (CT755Cell36.leafHi ⟨73, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨73, by decide⟩ i) (CT755Cell36.leafHi ⟨73, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6585 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨74, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨74, by decide⟩ i) (CT755Cell36.leafHi ⟨74, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨74, by decide⟩ i) (CT755Cell36.leafHi ⟨74, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6586 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨75, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨75, by decide⟩ i) (CT755Cell36.leafHi ⟨75, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨75, by decide⟩ i) (CT755Cell36.leafHi ⟨75, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6587 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨76, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨76, by decide⟩ i) (CT755Cell36.leafHi ⟨76, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨76, by decide⟩ i) (CT755Cell36.leafHi ⟨76, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6588 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨77, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨77, by decide⟩ i) (CT755Cell36.leafHi ⟨77, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨77, by decide⟩ i) (CT755Cell36.leafHi ⟨77, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6589 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨78, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨78, by decide⟩ i) (CT755Cell36.leafHi ⟨78, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨78, by decide⟩ i) (CT755Cell36.leafHi ⟨78, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6590 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨79, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨79, by decide⟩ i) (CT755Cell36.leafHi ⟨79, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨79, by decide⟩ i) (CT755Cell36.leafHi ⟨79, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6591 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨80, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨80, by decide⟩ i) (CT755Cell36.leafHi ⟨80, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨80, by decide⟩ i) (CT755Cell36.leafHi ⟨80, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6592 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨81, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨81, by decide⟩ i) (CT755Cell36.leafHi ⟨81, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨81, by decide⟩ i) (CT755Cell36.leafHi ⟨81, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6593 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨82, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨82, by decide⟩ i) (CT755Cell36.leafHi ⟨82, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨82, by decide⟩ i) (CT755Cell36.leafHi ⟨82, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6594 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨83, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨83, by decide⟩ i) (CT755Cell36.leafHi ⟨83, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨83, by decide⟩ i) (CT755Cell36.leafHi ⟨83, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6595 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨84, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨84, by decide⟩ i) (CT755Cell36.leafHi ⟨84, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨84, by decide⟩ i) (CT755Cell36.leafHi ⟨84, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6596 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨85, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨85, by decide⟩ i) (CT755Cell36.leafHi ⟨85, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨85, by decide⟩ i) (CT755Cell36.leafHi ⟨85, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6597 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨86, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨86, by decide⟩ i) (CT755Cell36.leafHi ⟨86, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨86, by decide⟩ i) (CT755Cell36.leafHi ⟨86, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6598 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨87, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨87, by decide⟩ i) (CT755Cell36.leafHi ⟨87, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨87, by decide⟩ i) (CT755Cell36.leafHi ⟨87, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6599 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨88, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨88, by decide⟩ i) (CT755Cell36.leafHi ⟨88, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨88, by decide⟩ i) (CT755Cell36.leafHi ⟨88, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6600 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨89, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨89, by decide⟩ i) (CT755Cell36.leafHi ⟨89, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨89, by decide⟩ i) (CT755Cell36.leafHi ⟨89, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6601 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨90, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨90, by decide⟩ i) (CT755Cell36.leafHi ⟨90, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨90, by decide⟩ i) (CT755Cell36.leafHi ⟨90, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6602 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨91, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨91, by decide⟩ i) (CT755Cell36.leafHi ⟨91, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨91, by decide⟩ i) (CT755Cell36.leafHi ⟨91, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6603 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨92, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨92, by decide⟩ i) (CT755Cell36.leafHi ⟨92, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨92, by decide⟩ i) (CT755Cell36.leafHi ⟨92, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6604 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨93, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨93, by decide⟩ i) (CT755Cell36.leafHi ⟨93, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨93, by decide⟩ i) (CT755Cell36.leafHi ⟨93, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6605 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨94, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨94, by decide⟩ i) (CT755Cell36.leafHi ⟨94, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨94, by decide⟩ i) (CT755Cell36.leafHi ⟨94, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6606 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨95, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨95, by decide⟩ i) (CT755Cell36.leafHi ⟨95, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨95, by decide⟩ i) (CT755Cell36.leafHi ⟨95, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6607 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨96, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨96, by decide⟩ i) (CT755Cell36.leafHi ⟨96, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨96, by decide⟩ i) (CT755Cell36.leafHi ⟨96, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6608 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨97, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨97, by decide⟩ i) (CT755Cell36.leafHi ⟨97, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨97, by decide⟩ i) (CT755Cell36.leafHi ⟨97, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6609 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨98, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨98, by decide⟩ i) (CT755Cell36.leafHi ⟨98, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨98, by decide⟩ i) (CT755Cell36.leafHi ⟨98, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6610 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨99, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨99, by decide⟩ i) (CT755Cell36.leafHi ⟨99, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨99, by decide⟩ i) (CT755Cell36.leafHi ⟨99, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6611 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨100, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨100, by decide⟩ i) (CT755Cell36.leafHi ⟨100, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨100, by decide⟩ i) (CT755Cell36.leafHi ⟨100, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6619 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨108, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨108, by decide⟩ i) (CT755Cell36.leafHi ⟨108, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨108, by decide⟩ i) (CT755Cell36.leafHi ⟨108, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6623 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨112, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨112, by decide⟩ i) (CT755Cell36.leafHi ⟨112, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨112, by decide⟩ i) (CT755Cell36.leafHi ⟨112, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6637 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨126, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨126, by decide⟩ i) (CT755Cell36.leafHi ⟨126, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨126, by decide⟩ i) (CT755Cell36.leafHi ⟨126, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6641 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨130, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨130, by decide⟩ i) (CT755Cell36.leafHi ⟨130, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨130, by decide⟩ i) (CT755Cell36.leafHi ⟨130, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6644 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨133, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨133, by decide⟩ i) (CT755Cell36.leafHi ⟨133, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨133, by decide⟩ i) (CT755Cell36.leafHi ⟨133, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6645 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨134, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨134, by decide⟩ i) (CT755Cell36.leafHi ⟨134, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨134, by decide⟩ i) (CT755Cell36.leafHi ⟨134, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6648 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨137, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨137, by decide⟩ i) (CT755Cell36.leafHi ⟨137, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨137, by decide⟩ i) (CT755Cell36.leafHi ⟨137, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6649 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨138, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨138, by decide⟩ i) (CT755Cell36.leafHi ⟨138, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨138, by decide⟩ i) (CT755Cell36.leafHi ⟨138, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6652 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨141, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨141, by decide⟩ i) (CT755Cell36.leafHi ⟨141, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨141, by decide⟩ i) (CT755Cell36.leafHi ⟨141, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6654 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨143, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨143, by decide⟩ i) (CT755Cell36.leafHi ⟨143, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨143, by decide⟩ i) (CT755Cell36.leafHi ⟨143, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6658 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨147, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨147, by decide⟩ i) (CT755Cell36.leafHi ⟨147, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨147, by decide⟩ i) (CT755Cell36.leafHi ⟨147, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6663 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨152, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨152, by decide⟩ i) (CT755Cell36.leafHi ⟨152, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨152, by decide⟩ i) (CT755Cell36.leafHi ⟨152, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6668 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨157, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨157, by decide⟩ i) (CT755Cell36.leafHi ⟨157, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨157, by decide⟩ i) (CT755Cell36.leafHi ⟨157, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6670 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨159, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨159, by decide⟩ i) (CT755Cell36.leafHi ⟨159, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨159, by decide⟩ i) (CT755Cell36.leafHi ⟨159, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6673 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨162, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨162, by decide⟩ i) (CT755Cell36.leafHi ⟨162, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨162, by decide⟩ i) (CT755Cell36.leafHi ⟨162, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6675 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨164, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨164, by decide⟩ i) (CT755Cell36.leafHi ⟨164, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨164, by decide⟩ i) (CT755Cell36.leafHi ⟨164, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6678 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨167, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨167, by decide⟩ i) (CT755Cell36.leafHi ⟨167, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨167, by decide⟩ i) (CT755Cell36.leafHi ⟨167, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6679 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨168, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨168, by decide⟩ i) (CT755Cell36.leafHi ⟨168, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨168, by decide⟩ i) (CT755Cell36.leafHi ⟨168, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6681 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨170, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨170, by decide⟩ i) (CT755Cell36.leafHi ⟨170, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨170, by decide⟩ i) (CT755Cell36.leafHi ⟨170, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6682 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨171, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨171, by decide⟩ i) (CT755Cell36.leafHi ⟨171, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨171, by decide⟩ i) (CT755Cell36.leafHi ⟨171, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6685 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨174, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨174, by decide⟩ i) (CT755Cell36.leafHi ⟨174, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨174, by decide⟩ i) (CT755Cell36.leafHi ⟨174, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6686 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨175, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨175, by decide⟩ i) (CT755Cell36.leafHi ⟨175, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨175, by decide⟩ i) (CT755Cell36.leafHi ⟨175, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6688 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨177, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨177, by decide⟩ i) (CT755Cell36.leafHi ⟨177, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨177, by decide⟩ i) (CT755Cell36.leafHi ⟨177, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6689 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨178, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨178, by decide⟩ i) (CT755Cell36.leafHi ⟨178, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨178, by decide⟩ i) (CT755Cell36.leafHi ⟨178, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6691 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨180, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨180, by decide⟩ i) (CT755Cell36.leafHi ⟨180, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨180, by decide⟩ i) (CT755Cell36.leafHi ⟨180, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6692 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨181, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨181, by decide⟩ i) (CT755Cell36.leafHi ⟨181, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨181, by decide⟩ i) (CT755Cell36.leafHi ⟨181, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6693 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨182, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨182, by decide⟩ i) (CT755Cell36.leafHi ⟨182, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨182, by decide⟩ i) (CT755Cell36.leafHi ⟨182, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6694 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨183, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨183, by decide⟩ i) (CT755Cell36.leafHi ⟨183, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨183, by decide⟩ i) (CT755Cell36.leafHi ⟨183, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6696 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨185, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨185, by decide⟩ i) (CT755Cell36.leafHi ⟨185, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨185, by decide⟩ i) (CT755Cell36.leafHi ⟨185, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6698 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨187, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨187, by decide⟩ i) (CT755Cell36.leafHi ⟨187, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨187, by decide⟩ i) (CT755Cell36.leafHi ⟨187, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6699 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨188, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨188, by decide⟩ i) (CT755Cell36.leafHi ⟨188, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨188, by decide⟩ i) (CT755Cell36.leafHi ⟨188, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6700 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨189, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨189, by decide⟩ i) (CT755Cell36.leafHi ⟨189, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨189, by decide⟩ i) (CT755Cell36.leafHi ⟨189, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6701 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨190, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨190, by decide⟩ i) (CT755Cell36.leafHi ⟨190, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨190, by decide⟩ i) (CT755Cell36.leafHi ⟨190, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6702 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨191, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨191, by decide⟩ i) (CT755Cell36.leafHi ⟨191, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨191, by decide⟩ i) (CT755Cell36.leafHi ⟨191, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6704 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨193, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨193, by decide⟩ i) (CT755Cell36.leafHi ⟨193, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨193, by decide⟩ i) (CT755Cell36.leafHi ⟨193, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6706 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨195, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨195, by decide⟩ i) (CT755Cell36.leafHi ⟨195, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨195, by decide⟩ i) (CT755Cell36.leafHi ⟨195, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6708 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨197, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨197, by decide⟩ i) (CT755Cell36.leafHi ⟨197, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨197, by decide⟩ i) (CT755Cell36.leafHi ⟨197, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6710 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨199, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨199, by decide⟩ i) (CT755Cell36.leafHi ⟨199, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨199, by decide⟩ i) (CT755Cell36.leafHi ⟨199, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6713 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨202, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨202, by decide⟩ i) (CT755Cell36.leafHi ⟨202, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨202, by decide⟩ i) (CT755Cell36.leafHi ⟨202, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6715 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨204, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨204, by decide⟩ i) (CT755Cell36.leafHi ⟨204, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨204, by decide⟩ i) (CT755Cell36.leafHi ⟨204, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6717 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨206, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨206, by decide⟩ i) (CT755Cell36.leafHi ⟨206, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨206, by decide⟩ i) (CT755Cell36.leafHi ⟨206, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6718 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨207, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨207, by decide⟩ i) (CT755Cell36.leafHi ⟨207, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨207, by decide⟩ i) (CT755Cell36.leafHi ⟨207, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6719 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨208, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨208, by decide⟩ i) (CT755Cell36.leafHi ⟨208, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨208, by decide⟩ i) (CT755Cell36.leafHi ⟨208, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6720 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨209, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨209, by decide⟩ i) (CT755Cell36.leafHi ⟨209, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨209, by decide⟩ i) (CT755Cell36.leafHi ⟨209, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6724 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨213, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨213, by decide⟩ i) (CT755Cell36.leafHi ⟨213, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨213, by decide⟩ i) (CT755Cell36.leafHi ⟨213, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6728 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨217, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨217, by decide⟩ i) (CT755Cell36.leafHi ⟨217, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨217, by decide⟩ i) (CT755Cell36.leafHi ⟨217, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6742 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨231, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨231, by decide⟩ i) (CT755Cell36.leafHi ⟨231, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨231, by decide⟩ i) (CT755Cell36.leafHi ⟨231, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6745 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨234, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨234, by decide⟩ i) (CT755Cell36.leafHi ⟨234, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨234, by decide⟩ i) (CT755Cell36.leafHi ⟨234, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6748 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨237, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨237, by decide⟩ i) (CT755Cell36.leafHi ⟨237, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨237, by decide⟩ i) (CT755Cell36.leafHi ⟨237, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6751 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨240, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨240, by decide⟩ i) (CT755Cell36.leafHi ⟨240, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨240, by decide⟩ i) (CT755Cell36.leafHi ⟨240, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6754 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨243, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨243, by decide⟩ i) (CT755Cell36.leafHi ⟨243, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨243, by decide⟩ i) (CT755Cell36.leafHi ⟨243, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6756 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨245, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨245, by decide⟩ i) (CT755Cell36.leafHi ⟨245, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨245, by decide⟩ i) (CT755Cell36.leafHi ⟨245, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6759 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨248, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨248, by decide⟩ i) (CT755Cell36.leafHi ⟨248, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨248, by decide⟩ i) (CT755Cell36.leafHi ⟨248, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6761 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨250, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨250, by decide⟩ i) (CT755Cell36.leafHi ⟨250, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨250, by decide⟩ i) (CT755Cell36.leafHi ⟨250, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6763 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨252, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨252, by decide⟩ i) (CT755Cell36.leafHi ⟨252, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨252, by decide⟩ i) (CT755Cell36.leafHi ⟨252, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6764 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨253, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨253, by decide⟩ i) (CT755Cell36.leafHi ⟨253, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨253, by decide⟩ i) (CT755Cell36.leafHi ⟨253, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6765 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨254, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨254, by decide⟩ i) (CT755Cell36.leafHi ⟨254, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨254, by decide⟩ i) (CT755Cell36.leafHi ⟨254, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6767 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨256, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨256, by decide⟩ i) (CT755Cell36.leafHi ⟨256, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨256, by decide⟩ i) (CT755Cell36.leafHi ⟨256, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6768 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨257, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨257, by decide⟩ i) (CT755Cell36.leafHi ⟨257, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨257, by decide⟩ i) (CT755Cell36.leafHi ⟨257, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6769 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨258, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨258, by decide⟩ i) (CT755Cell36.leafHi ⟨258, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨258, by decide⟩ i) (CT755Cell36.leafHi ⟨258, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6770 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨259, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨259, by decide⟩ i) (CT755Cell36.leafHi ⟨259, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨259, by decide⟩ i) (CT755Cell36.leafHi ⟨259, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6772 (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨261, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell36.leafLo ⟨261, by decide⟩ i) (CT755Cell36.leafHi ⟨261, by decide⟩ i)) (fun i => halfQ (CT755Cell36.leafLo ⟨261, by decide⟩ i) (CT755Cell36.leafHi ⟨261, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- The cell leaves as one dispatch. -/
theorem all_leaves (j : Fin 262) : ∀ x : Fin 6 → ℝ,
    (CT755Cell36.leafB j).mem x → SB755.P x := by
  intro x hx
  fin_cases j
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6511.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6512.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6513 x hx) (P2LmainB134.L6513.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6514.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L6515.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6516.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6517.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6518 x hx) (P2LmainB134.L6518.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6519.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L6520.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6521.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6522 x hx) (P2LmainB134.L6522.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6523.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6524.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6525 x hx) (P2LmainB134.L6525.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6526.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6527.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6528 x hx) (P2LmainB134.L6528.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6529.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6530.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6531.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6532 x hx) (P2LmainB134.L6532.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6533.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L6534.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6535 x hx) (P2LmainB134.L6535.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L6536.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6537 x hx) (P2LmainB135.L6537.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L6538.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L6539.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6540 x hx) (P2LmainB135.L6540.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L6541.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6542 x hx) (P2LmainB135.L6542.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6543 x hx) (P2LmainB135.L6543.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L6544.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6545 x hx) (P2LmainB135.L6545.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6546 x hx) (P2LmainB135.L6546.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6547 x hx) (P2LmainB135.L6547.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6548 x hx) (P2LmainB135.L6548.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6549 x hx) (P2LmainB135.L6549.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6550 x hx) (P2LmainB135.L6550.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6551 x hx) (P2LmainB135.L6551.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6552 x hx) (P2LmainB135.L6552.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6553 x hx) (P2LmainB135.L6553.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6554 x hx) (P2LmainB135.L6554.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6555 x hx) (P2LmainB135.L6555.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6556 x hx) (P2LmainB135.L6556.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6557 x hx) (P2LmainB135.L6557.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6558 x hx) (P2LmainB135.L6558.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6559 x hx) (P2LmainB135.L6559.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6560 x hx) (P2LmainB135.L6560.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6561 x hx) (P2LmainB135.L6561.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6562.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6563 x hx) (P2LmainB135.L6563.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6564 x hx) (P2LmainB135.L6564.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6565 x hx) (P2LmainB135.L6565.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6566 x hx) (P2LmainB135.L6566.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6567 x hx) (P2LmainB136.L6567.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6568.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6569 x hx) (P2LmainB136.L6569.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6570 x hx) (P2LmainB136.L6570.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6571 x hx) (P2LmainB136.L6571.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6572 x hx) (P2LmainB136.L6572.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6573 x hx) (P2LmainB136.L6573.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6574 x hx) (P2LmainB136.L6574.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6575.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6576 x hx) (P2LmainB136.L6576.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6577 x hx) (P2LmainB136.L6577.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6578 x hx) (P2LmainB136.L6578.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6579 x hx) (P2LmainB136.L6579.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6580 x hx) (P2LmainB136.L6580.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6581 x hx) (P2LmainB136.L6581.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6582 x hx) (P2LmainB136.L6582.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6583.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6584 x hx) (P2LmainB136.L6584.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6585 x hx) (P2LmainB136.L6585.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6586 x hx) (P2LmainB136.L6586.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6587 x hx) (P2LmainB136.L6587.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6588 x hx) (P2LmainB136.L6588.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6589 x hx) (P2LmainB136.L6589.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6590 x hx) (P2LmainB136.L6590.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6591 x hx) (P2LmainB136.L6591.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6592 x hx) (P2LmainB136.L6592.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6593 x hx) (P2LmainB136.L6593.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6594 x hx) (P2LmainB136.L6594.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6595 x hx) (P2LmainB137.L6595.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6596 x hx) (P2LmainB137.L6596.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6597 x hx) (P2LmainB137.L6597.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6598 x hx) (P2LmainB137.L6598.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6599 x hx) (P2LmainB137.L6599.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6600 x hx) (P2LmainB137.L6600.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6601 x hx) (P2LmainB137.L6601.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6602 x hx) (P2LmainB137.L6602.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6603 x hx) (P2LmainB137.L6603.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6604 x hx) (P2LmainB137.L6604.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6605 x hx) (P2LmainB137.L6605.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6606 x hx) (P2LmainB137.L6606.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6607 x hx) (P2LmainB137.L6607.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6608 x hx) (P2LmainB137.L6608.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6609 x hx) (P2LmainB137.L6609.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6610 x hx) (P2LmainB137.L6610.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6611 x hx) (P2LmainB137.L6611.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6612.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_s56 (by have h := P2Ls56B4.L6613.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L6614.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_s56 (by have h := P2Ls56B4.L6615.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L6616.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_s56 (by have h := P2Ls56B4.L6617.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6618.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6619 x hx) (P2LmainB137.L6619.target_pos x hx)
  · exact disj_s56 (by have h := P2Ls56B4.L6620.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_s56 (by have h := P2Ls56B4.L6621.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6622.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6623 x hx) (P2LmainB137.L6623.target_pos x hx)
  · exact disj_s56 (by have h := P2Ls56B4.L6624.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_s56 (by have h := P2Ls56B4.L6625.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6626.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6627.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6628.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_s56 (by have h := P2Ls56B4.L6629.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_s56 (by have h := P2Ls56B4.L6630.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6631.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6632.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6633.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_s56 (by have h := P2Ls56B4.L6634.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_s56 (by have h := P2Ls56B4.L6635.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6636.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6637 x hx) (P2LmainB137.L6637.target_pos x hx)
  · exact disj_s56 (by have h := P2Ls56B4.L6638.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_s56 (by have h := P2Ls56B4.L6639.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6640.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6641 x hx) (P2LmainB137.L6641.target_pos x hx)
  · exact disj_s56 (by have h := P2Ls56B4.L6642.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_s56 (by have h := P2Ls56B4.L6643.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6644 x hx) (P2LmainB137.L6644.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6645 x hx) (P2LmainB137.L6645.target_pos x hx)
  · exact disj_s56 (by have h := P2Ls56B4.L6646.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_s56 (by have h := P2Ls56B4.L6647.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6648 x hx) (P2LmainB137.L6648.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6649 x hx) (P2LmainB137.L6649.target_pos x hx)
  · exact disj_s56 (by have h := P2Ls56B4.L6650.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_s56 (by have h := P2Ls56B4.L6651.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6652 x hx) (P2LmainB138.L6652.target_pos x hx)
  · exact disj_s56 (by have h := P2Ls56B4.L6653.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6654 x hx) (P2LmainB138.L6654.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L6655.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6656.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6657.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6658 x hx) (P2LmainB138.L6658.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6659.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L6660.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6661.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6662.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6663 x hx) (P2LmainB138.L6663.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6664.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L6665.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L6666.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L6667.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6668 x hx) (P2LmainB138.L6668.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L6669.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6670 x hx) (P2LmainB138.L6670.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L6671.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L6672.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6673 x hx) (P2LmainB138.L6673.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L6674.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6675 x hx) (P2LmainB138.L6675.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L6676.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L6677.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6678 x hx) (P2LmainB138.L6678.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6679 x hx) (P2LmainB138.L6679.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L6680.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6681 x hx) (P2LmainB138.L6681.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6682 x hx) (P2LmainB138.L6682.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L6683.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L6684.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6685 x hx) (P2LmainB138.L6685.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6686 x hx) (P2LmainB138.L6686.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L6687.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6688 x hx) (P2LmainB138.L6688.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6689 x hx) (P2LmainB138.L6689.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L6690.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6691 x hx) (P2LmainB138.L6691.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6692 x hx) (P2LmainB138.L6692.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6693 x hx) (P2LmainB138.L6693.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6694 x hx) (P2LmainB138.L6694.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L6695.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6696 x hx) (P2LmainB138.L6696.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L6697.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6698 x hx) (P2LmainB138.L6698.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6699 x hx) (P2LmainB138.L6699.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6700 x hx) (P2LmainB138.L6700.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6701 x hx) (P2LmainB138.L6701.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6702 x hx) (P2LmainB139.L6702.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L6703.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6704 x hx) (P2LmainB139.L6704.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L6705.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6706 x hx) (P2LmainB139.L6706.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L6707.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6708 x hx) (P2LmainB139.L6708.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L6709.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6710 x hx) (P2LmainB139.L6710.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L6711.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L6712.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6713 x hx) (P2LmainB139.L6713.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L6714.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6715 x hx) (P2LmainB139.L6715.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L6716.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6717 x hx) (P2LmainB139.L6717.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6718 x hx) (P2LmainB139.L6718.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6719 x hx) (P2LmainB139.L6719.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6720 x hx) (P2LmainB139.L6720.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6721.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L6722.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6723.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6724 x hx) (P2LmainB139.L6724.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6725.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L6726.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6727.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6728 x hx) (P2LmainB139.L6728.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6729.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L6730.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6731.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6732.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6733.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6734.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L6735.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6736.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6737.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6738.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6739.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L6740.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6741.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6742 x hx) (P2LmainB139.L6742.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6743.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6744.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6745 x hx) (P2LmainB139.L6745.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6746.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6747.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6748 x hx) (P2LmainB139.L6748.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6749.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6750.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6751 x hx) (P2LmainB139.L6751.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B7.L6752.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L6753.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6754 x hx) (P2LmainB139.L6754.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B7.L6755.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6756 x hx) (P2LmainB139.L6756.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L6757.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L6758.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6759 x hx) (P2LmainB139.L6759.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B7.L6760.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6761 x hx) (P2LmainB139.L6761.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L6762.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6763 x hx) (P2LmainB139.L6763.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6764 x hx) (P2LmainB139.L6764.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6765 x hx) (P2LmainB139.L6765.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B7.L6766.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6767 x hx) (P2LmainB139.L6767.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6768 x hx) (P2LmainB140.L6768.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6769 x hx) (P2LmainB140.L6769.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6770 x hx) (P2LmainB140.L6770.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B7.L6771.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6772 x hx) (P2LmainB140.L6772.target_pos x hx)

/-- **Cell cover**: the whole cell box satisfies the cover predicate. -/
theorem cell_cover (x : Fin 6 → ℝ) (hx : (SB755.cellBox 36).mem x) :
    SB755.P x :=
  CT755Cell36.coverTree_covers (fun j => all_leaves j) x hx

end

#print axioms cell_cover

end RT755Cell36
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
