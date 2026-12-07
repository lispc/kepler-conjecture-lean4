/-
P2RT22 — lane `t11-222-srccompact-w1` (2026-12-07).

Cell 22: 282 leaves (main:188, c234:37, c126:8, c135:13, s45:17, s56:19).
Per-leaf disjunct dispatch + the cell cover through `CT755Cell22.coverTree`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.DeltaXTaylor
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Disj
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc126B3
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc135B8
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc234B1
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB69
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB70
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB71
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB72
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB73
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB74
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB75
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB76
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB77
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Ls45B1
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Ls56B2

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot755
namespace RT755Cell22

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero toQ_lt toQ_dZero)

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section

/-- Every cell leaf box has a strictly positive lower corner. -/
theorem leafLo_pos (j : Fin 282) (i : Fin 6) :
    (0 : ℚ) < ((CT755Cell22.leafLo j i).toQ) := by
  have h : (dZero.lt (CT755Cell22.leafLo j i)) = true := by
    revert j i
    decide +kernel
  have h2 := (toQ_lt dZero (CT755Cell22.leafLo j i)).mp h
  rwa [toQ_dZero] at h2

/-- `0 < x i` on any cell leaf box. -/
theorem leaf_hpos {j : Fin 282} {x : Fin 6 → ℝ}
    (hx : (CT755Cell22.leafB j).mem x) : ∀ i, 0 < x i :=
  fun i => lt_of_lt_of_le
    (show (0 : ℝ) < ((CT755Cell22.leafLo j i).toQ : ℝ) by
      exact_mod_cast leafLo_pos j i)
    (hx i).1

/-- `0 ≤ x i` on any cell leaf box. -/
theorem leaf_hnonneg {j : Fin 282} {x : Fin 6 → ℝ}
    (hx : (CT755Cell22.leafB j).mem x) : ∀ i, 0 ≤ x i :=
  fun i => le_of_lt (leaf_hpos hx i)

theorem dxp_3723 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨0, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨0, by decide⟩ i) (CT755Cell22.leafHi ⟨0, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨0, by decide⟩ i) (CT755Cell22.leafHi ⟨0, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3724 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨1, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨1, by decide⟩ i) (CT755Cell22.leafHi ⟨1, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨1, by decide⟩ i) (CT755Cell22.leafHi ⟨1, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3725 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨2, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨2, by decide⟩ i) (CT755Cell22.leafHi ⟨2, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨2, by decide⟩ i) (CT755Cell22.leafHi ⟨2, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3726 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨3, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨3, by decide⟩ i) (CT755Cell22.leafHi ⟨3, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨3, by decide⟩ i) (CT755Cell22.leafHi ⟨3, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3727 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨4, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨4, by decide⟩ i) (CT755Cell22.leafHi ⟨4, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨4, by decide⟩ i) (CT755Cell22.leafHi ⟨4, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3728 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨5, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨5, by decide⟩ i) (CT755Cell22.leafHi ⟨5, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨5, by decide⟩ i) (CT755Cell22.leafHi ⟨5, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3730 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨7, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨7, by decide⟩ i) (CT755Cell22.leafHi ⟨7, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨7, by decide⟩ i) (CT755Cell22.leafHi ⟨7, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3731 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨8, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨8, by decide⟩ i) (CT755Cell22.leafHi ⟨8, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨8, by decide⟩ i) (CT755Cell22.leafHi ⟨8, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3733 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨10, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨10, by decide⟩ i) (CT755Cell22.leafHi ⟨10, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨10, by decide⟩ i) (CT755Cell22.leafHi ⟨10, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3734 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨11, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨11, by decide⟩ i) (CT755Cell22.leafHi ⟨11, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨11, by decide⟩ i) (CT755Cell22.leafHi ⟨11, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3735 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨12, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨12, by decide⟩ i) (CT755Cell22.leafHi ⟨12, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨12, by decide⟩ i) (CT755Cell22.leafHi ⟨12, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3736 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨13, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨13, by decide⟩ i) (CT755Cell22.leafHi ⟨13, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨13, by decide⟩ i) (CT755Cell22.leafHi ⟨13, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3737 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨14, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨14, by decide⟩ i) (CT755Cell22.leafHi ⟨14, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨14, by decide⟩ i) (CT755Cell22.leafHi ⟨14, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3738 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨15, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨15, by decide⟩ i) (CT755Cell22.leafHi ⟨15, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨15, by decide⟩ i) (CT755Cell22.leafHi ⟨15, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3739 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨16, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨16, by decide⟩ i) (CT755Cell22.leafHi ⟨16, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨16, by decide⟩ i) (CT755Cell22.leafHi ⟨16, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3740 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨17, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨17, by decide⟩ i) (CT755Cell22.leafHi ⟨17, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨17, by decide⟩ i) (CT755Cell22.leafHi ⟨17, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3741 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨18, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨18, by decide⟩ i) (CT755Cell22.leafHi ⟨18, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨18, by decide⟩ i) (CT755Cell22.leafHi ⟨18, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3742 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨19, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨19, by decide⟩ i) (CT755Cell22.leafHi ⟨19, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨19, by decide⟩ i) (CT755Cell22.leafHi ⟨19, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3743 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨20, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨20, by decide⟩ i) (CT755Cell22.leafHi ⟨20, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨20, by decide⟩ i) (CT755Cell22.leafHi ⟨20, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3744 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨21, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨21, by decide⟩ i) (CT755Cell22.leafHi ⟨21, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨21, by decide⟩ i) (CT755Cell22.leafHi ⟨21, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3745 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨22, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨22, by decide⟩ i) (CT755Cell22.leafHi ⟨22, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨22, by decide⟩ i) (CT755Cell22.leafHi ⟨22, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3746 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨23, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨23, by decide⟩ i) (CT755Cell22.leafHi ⟨23, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨23, by decide⟩ i) (CT755Cell22.leafHi ⟨23, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3748 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨25, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨25, by decide⟩ i) (CT755Cell22.leafHi ⟨25, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨25, by decide⟩ i) (CT755Cell22.leafHi ⟨25, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3749 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨26, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨26, by decide⟩ i) (CT755Cell22.leafHi ⟨26, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨26, by decide⟩ i) (CT755Cell22.leafHi ⟨26, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3750 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨27, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨27, by decide⟩ i) (CT755Cell22.leafHi ⟨27, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨27, by decide⟩ i) (CT755Cell22.leafHi ⟨27, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3753 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨30, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨30, by decide⟩ i) (CT755Cell22.leafHi ⟨30, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨30, by decide⟩ i) (CT755Cell22.leafHi ⟨30, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3754 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨31, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨31, by decide⟩ i) (CT755Cell22.leafHi ⟨31, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨31, by decide⟩ i) (CT755Cell22.leafHi ⟨31, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3758 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨35, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨35, by decide⟩ i) (CT755Cell22.leafHi ⟨35, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨35, by decide⟩ i) (CT755Cell22.leafHi ⟨35, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3761 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨38, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨38, by decide⟩ i) (CT755Cell22.leafHi ⟨38, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨38, by decide⟩ i) (CT755Cell22.leafHi ⟨38, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3762 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨39, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨39, by decide⟩ i) (CT755Cell22.leafHi ⟨39, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨39, by decide⟩ i) (CT755Cell22.leafHi ⟨39, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3765 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨42, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨42, by decide⟩ i) (CT755Cell22.leafHi ⟨42, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨42, by decide⟩ i) (CT755Cell22.leafHi ⟨42, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3768 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨45, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨45, by decide⟩ i) (CT755Cell22.leafHi ⟨45, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨45, by decide⟩ i) (CT755Cell22.leafHi ⟨45, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3769 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨46, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨46, by decide⟩ i) (CT755Cell22.leafHi ⟨46, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨46, by decide⟩ i) (CT755Cell22.leafHi ⟨46, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3771 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨48, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨48, by decide⟩ i) (CT755Cell22.leafHi ⟨48, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨48, by decide⟩ i) (CT755Cell22.leafHi ⟨48, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3773 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨50, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨50, by decide⟩ i) (CT755Cell22.leafHi ⟨50, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨50, by decide⟩ i) (CT755Cell22.leafHi ⟨50, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3774 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨51, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨51, by decide⟩ i) (CT755Cell22.leafHi ⟨51, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨51, by decide⟩ i) (CT755Cell22.leafHi ⟨51, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3777 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨54, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨54, by decide⟩ i) (CT755Cell22.leafHi ⟨54, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨54, by decide⟩ i) (CT755Cell22.leafHi ⟨54, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3778 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨55, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨55, by decide⟩ i) (CT755Cell22.leafHi ⟨55, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨55, by decide⟩ i) (CT755Cell22.leafHi ⟨55, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3779 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨56, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨56, by decide⟩ i) (CT755Cell22.leafHi ⟨56, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨56, by decide⟩ i) (CT755Cell22.leafHi ⟨56, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3780 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨57, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨57, by decide⟩ i) (CT755Cell22.leafHi ⟨57, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨57, by decide⟩ i) (CT755Cell22.leafHi ⟨57, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3781 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨58, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨58, by decide⟩ i) (CT755Cell22.leafHi ⟨58, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨58, by decide⟩ i) (CT755Cell22.leafHi ⟨58, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3783 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨60, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨60, by decide⟩ i) (CT755Cell22.leafHi ⟨60, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨60, by decide⟩ i) (CT755Cell22.leafHi ⟨60, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3784 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨61, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨61, by decide⟩ i) (CT755Cell22.leafHi ⟨61, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨61, by decide⟩ i) (CT755Cell22.leafHi ⟨61, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3786 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨63, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨63, by decide⟩ i) (CT755Cell22.leafHi ⟨63, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨63, by decide⟩ i) (CT755Cell22.leafHi ⟨63, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3787 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨64, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨64, by decide⟩ i) (CT755Cell22.leafHi ⟨64, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨64, by decide⟩ i) (CT755Cell22.leafHi ⟨64, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3789 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨66, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨66, by decide⟩ i) (CT755Cell22.leafHi ⟨66, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨66, by decide⟩ i) (CT755Cell22.leafHi ⟨66, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3792 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨69, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨69, by decide⟩ i) (CT755Cell22.leafHi ⟨69, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨69, by decide⟩ i) (CT755Cell22.leafHi ⟨69, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3794 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨71, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨71, by decide⟩ i) (CT755Cell22.leafHi ⟨71, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨71, by decide⟩ i) (CT755Cell22.leafHi ⟨71, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3795 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨72, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨72, by decide⟩ i) (CT755Cell22.leafHi ⟨72, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨72, by decide⟩ i) (CT755Cell22.leafHi ⟨72, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3796 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨73, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨73, by decide⟩ i) (CT755Cell22.leafHi ⟨73, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨73, by decide⟩ i) (CT755Cell22.leafHi ⟨73, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3797 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨74, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨74, by decide⟩ i) (CT755Cell22.leafHi ⟨74, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨74, by decide⟩ i) (CT755Cell22.leafHi ⟨74, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3798 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨75, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨75, by decide⟩ i) (CT755Cell22.leafHi ⟨75, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨75, by decide⟩ i) (CT755Cell22.leafHi ⟨75, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3799 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨76, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨76, by decide⟩ i) (CT755Cell22.leafHi ⟨76, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨76, by decide⟩ i) (CT755Cell22.leafHi ⟨76, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3800 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨77, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨77, by decide⟩ i) (CT755Cell22.leafHi ⟨77, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨77, by decide⟩ i) (CT755Cell22.leafHi ⟨77, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3801 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨78, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨78, by decide⟩ i) (CT755Cell22.leafHi ⟨78, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨78, by decide⟩ i) (CT755Cell22.leafHi ⟨78, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3802 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨79, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨79, by decide⟩ i) (CT755Cell22.leafHi ⟨79, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨79, by decide⟩ i) (CT755Cell22.leafHi ⟨79, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3803 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨80, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨80, by decide⟩ i) (CT755Cell22.leafHi ⟨80, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨80, by decide⟩ i) (CT755Cell22.leafHi ⟨80, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3804 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨81, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨81, by decide⟩ i) (CT755Cell22.leafHi ⟨81, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨81, by decide⟩ i) (CT755Cell22.leafHi ⟨81, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3805 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨82, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨82, by decide⟩ i) (CT755Cell22.leafHi ⟨82, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨82, by decide⟩ i) (CT755Cell22.leafHi ⟨82, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3806 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨83, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨83, by decide⟩ i) (CT755Cell22.leafHi ⟨83, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨83, by decide⟩ i) (CT755Cell22.leafHi ⟨83, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3807 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨84, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨84, by decide⟩ i) (CT755Cell22.leafHi ⟨84, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨84, by decide⟩ i) (CT755Cell22.leafHi ⟨84, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3809 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨86, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨86, by decide⟩ i) (CT755Cell22.leafHi ⟨86, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨86, by decide⟩ i) (CT755Cell22.leafHi ⟨86, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3810 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨87, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨87, by decide⟩ i) (CT755Cell22.leafHi ⟨87, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨87, by decide⟩ i) (CT755Cell22.leafHi ⟨87, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3811 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨88, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨88, by decide⟩ i) (CT755Cell22.leafHi ⟨88, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨88, by decide⟩ i) (CT755Cell22.leafHi ⟨88, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3812 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨89, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨89, by decide⟩ i) (CT755Cell22.leafHi ⟨89, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨89, by decide⟩ i) (CT755Cell22.leafHi ⟨89, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3814 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨91, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨91, by decide⟩ i) (CT755Cell22.leafHi ⟨91, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨91, by decide⟩ i) (CT755Cell22.leafHi ⟨91, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3816 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨93, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨93, by decide⟩ i) (CT755Cell22.leafHi ⟨93, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨93, by decide⟩ i) (CT755Cell22.leafHi ⟨93, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3817 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨94, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨94, by decide⟩ i) (CT755Cell22.leafHi ⟨94, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨94, by decide⟩ i) (CT755Cell22.leafHi ⟨94, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3818 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨95, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨95, by decide⟩ i) (CT755Cell22.leafHi ⟨95, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨95, by decide⟩ i) (CT755Cell22.leafHi ⟨95, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3819 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨96, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨96, by decide⟩ i) (CT755Cell22.leafHi ⟨96, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨96, by decide⟩ i) (CT755Cell22.leafHi ⟨96, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3820 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨97, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨97, by decide⟩ i) (CT755Cell22.leafHi ⟨97, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨97, by decide⟩ i) (CT755Cell22.leafHi ⟨97, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3821 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨98, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨98, by decide⟩ i) (CT755Cell22.leafHi ⟨98, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨98, by decide⟩ i) (CT755Cell22.leafHi ⟨98, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3822 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨99, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨99, by decide⟩ i) (CT755Cell22.leafHi ⟨99, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨99, by decide⟩ i) (CT755Cell22.leafHi ⟨99, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3823 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨100, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨100, by decide⟩ i) (CT755Cell22.leafHi ⟨100, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨100, by decide⟩ i) (CT755Cell22.leafHi ⟨100, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3824 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨101, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨101, by decide⟩ i) (CT755Cell22.leafHi ⟨101, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨101, by decide⟩ i) (CT755Cell22.leafHi ⟨101, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3826 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨103, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨103, by decide⟩ i) (CT755Cell22.leafHi ⟨103, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨103, by decide⟩ i) (CT755Cell22.leafHi ⟨103, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3827 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨104, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨104, by decide⟩ i) (CT755Cell22.leafHi ⟨104, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨104, by decide⟩ i) (CT755Cell22.leafHi ⟨104, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3828 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨105, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨105, by decide⟩ i) (CT755Cell22.leafHi ⟨105, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨105, by decide⟩ i) (CT755Cell22.leafHi ⟨105, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3829 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨106, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨106, by decide⟩ i) (CT755Cell22.leafHi ⟨106, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨106, by decide⟩ i) (CT755Cell22.leafHi ⟨106, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3830 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨107, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨107, by decide⟩ i) (CT755Cell22.leafHi ⟨107, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨107, by decide⟩ i) (CT755Cell22.leafHi ⟨107, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3832 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨109, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨109, by decide⟩ i) (CT755Cell22.leafHi ⟨109, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨109, by decide⟩ i) (CT755Cell22.leafHi ⟨109, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3834 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨111, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨111, by decide⟩ i) (CT755Cell22.leafHi ⟨111, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨111, by decide⟩ i) (CT755Cell22.leafHi ⟨111, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3837 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨114, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨114, by decide⟩ i) (CT755Cell22.leafHi ⟨114, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨114, by decide⟩ i) (CT755Cell22.leafHi ⟨114, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3840 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨117, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨117, by decide⟩ i) (CT755Cell22.leafHi ⟨117, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨117, by decide⟩ i) (CT755Cell22.leafHi ⟨117, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3843 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨120, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨120, by decide⟩ i) (CT755Cell22.leafHi ⟨120, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨120, by decide⟩ i) (CT755Cell22.leafHi ⟨120, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3845 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨122, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨122, by decide⟩ i) (CT755Cell22.leafHi ⟨122, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨122, by decide⟩ i) (CT755Cell22.leafHi ⟨122, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3846 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨123, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨123, by decide⟩ i) (CT755Cell22.leafHi ⟨123, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨123, by decide⟩ i) (CT755Cell22.leafHi ⟨123, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3848 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨125, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨125, by decide⟩ i) (CT755Cell22.leafHi ⟨125, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨125, by decide⟩ i) (CT755Cell22.leafHi ⟨125, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3849 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨126, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨126, by decide⟩ i) (CT755Cell22.leafHi ⟨126, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨126, by decide⟩ i) (CT755Cell22.leafHi ⟨126, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3850 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨127, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨127, by decide⟩ i) (CT755Cell22.leafHi ⟨127, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨127, by decide⟩ i) (CT755Cell22.leafHi ⟨127, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3852 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨129, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨129, by decide⟩ i) (CT755Cell22.leafHi ⟨129, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨129, by decide⟩ i) (CT755Cell22.leafHi ⟨129, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3853 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨130, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨130, by decide⟩ i) (CT755Cell22.leafHi ⟨130, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨130, by decide⟩ i) (CT755Cell22.leafHi ⟨130, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3854 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨131, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨131, by decide⟩ i) (CT755Cell22.leafHi ⟨131, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨131, by decide⟩ i) (CT755Cell22.leafHi ⟨131, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3856 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨133, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨133, by decide⟩ i) (CT755Cell22.leafHi ⟨133, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨133, by decide⟩ i) (CT755Cell22.leafHi ⟨133, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3857 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨134, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨134, by decide⟩ i) (CT755Cell22.leafHi ⟨134, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨134, by decide⟩ i) (CT755Cell22.leafHi ⟨134, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3858 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨135, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨135, by decide⟩ i) (CT755Cell22.leafHi ⟨135, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨135, by decide⟩ i) (CT755Cell22.leafHi ⟨135, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3860 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨137, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨137, by decide⟩ i) (CT755Cell22.leafHi ⟨137, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨137, by decide⟩ i) (CT755Cell22.leafHi ⟨137, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3861 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨138, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨138, by decide⟩ i) (CT755Cell22.leafHi ⟨138, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨138, by decide⟩ i) (CT755Cell22.leafHi ⟨138, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3862 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨139, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨139, by decide⟩ i) (CT755Cell22.leafHi ⟨139, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨139, by decide⟩ i) (CT755Cell22.leafHi ⟨139, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3863 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨140, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨140, by decide⟩ i) (CT755Cell22.leafHi ⟨140, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨140, by decide⟩ i) (CT755Cell22.leafHi ⟨140, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3864 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨141, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨141, by decide⟩ i) (CT755Cell22.leafHi ⟨141, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨141, by decide⟩ i) (CT755Cell22.leafHi ⟨141, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3866 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨143, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨143, by decide⟩ i) (CT755Cell22.leafHi ⟨143, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨143, by decide⟩ i) (CT755Cell22.leafHi ⟨143, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3868 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨145, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨145, by decide⟩ i) (CT755Cell22.leafHi ⟨145, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨145, by decide⟩ i) (CT755Cell22.leafHi ⟨145, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3869 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨146, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨146, by decide⟩ i) (CT755Cell22.leafHi ⟨146, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨146, by decide⟩ i) (CT755Cell22.leafHi ⟨146, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3870 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨147, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨147, by decide⟩ i) (CT755Cell22.leafHi ⟨147, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨147, by decide⟩ i) (CT755Cell22.leafHi ⟨147, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3871 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨148, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨148, by decide⟩ i) (CT755Cell22.leafHi ⟨148, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨148, by decide⟩ i) (CT755Cell22.leafHi ⟨148, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3872 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨149, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨149, by decide⟩ i) (CT755Cell22.leafHi ⟨149, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨149, by decide⟩ i) (CT755Cell22.leafHi ⟨149, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3874 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨151, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨151, by decide⟩ i) (CT755Cell22.leafHi ⟨151, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨151, by decide⟩ i) (CT755Cell22.leafHi ⟨151, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3876 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨153, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨153, by decide⟩ i) (CT755Cell22.leafHi ⟨153, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨153, by decide⟩ i) (CT755Cell22.leafHi ⟨153, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3877 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨154, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨154, by decide⟩ i) (CT755Cell22.leafHi ⟨154, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨154, by decide⟩ i) (CT755Cell22.leafHi ⟨154, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3878 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨155, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨155, by decide⟩ i) (CT755Cell22.leafHi ⟨155, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨155, by decide⟩ i) (CT755Cell22.leafHi ⟨155, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3879 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨156, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨156, by decide⟩ i) (CT755Cell22.leafHi ⟨156, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨156, by decide⟩ i) (CT755Cell22.leafHi ⟨156, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3880 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨157, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨157, by decide⟩ i) (CT755Cell22.leafHi ⟨157, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨157, by decide⟩ i) (CT755Cell22.leafHi ⟨157, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3881 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨158, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨158, by decide⟩ i) (CT755Cell22.leafHi ⟨158, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨158, by decide⟩ i) (CT755Cell22.leafHi ⟨158, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3882 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨159, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨159, by decide⟩ i) (CT755Cell22.leafHi ⟨159, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨159, by decide⟩ i) (CT755Cell22.leafHi ⟨159, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3883 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨160, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨160, by decide⟩ i) (CT755Cell22.leafHi ⟨160, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨160, by decide⟩ i) (CT755Cell22.leafHi ⟨160, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3884 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨161, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨161, by decide⟩ i) (CT755Cell22.leafHi ⟨161, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨161, by decide⟩ i) (CT755Cell22.leafHi ⟨161, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3886 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨163, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨163, by decide⟩ i) (CT755Cell22.leafHi ⟨163, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨163, by decide⟩ i) (CT755Cell22.leafHi ⟨163, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3887 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨164, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨164, by decide⟩ i) (CT755Cell22.leafHi ⟨164, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨164, by decide⟩ i) (CT755Cell22.leafHi ⟨164, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3889 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨166, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨166, by decide⟩ i) (CT755Cell22.leafHi ⟨166, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨166, by decide⟩ i) (CT755Cell22.leafHi ⟨166, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3890 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨167, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨167, by decide⟩ i) (CT755Cell22.leafHi ⟨167, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨167, by decide⟩ i) (CT755Cell22.leafHi ⟨167, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3891 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨168, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨168, by decide⟩ i) (CT755Cell22.leafHi ⟨168, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨168, by decide⟩ i) (CT755Cell22.leafHi ⟨168, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3892 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨169, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨169, by decide⟩ i) (CT755Cell22.leafHi ⟨169, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨169, by decide⟩ i) (CT755Cell22.leafHi ⟨169, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3893 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨170, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨170, by decide⟩ i) (CT755Cell22.leafHi ⟨170, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨170, by decide⟩ i) (CT755Cell22.leafHi ⟨170, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3894 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨171, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨171, by decide⟩ i) (CT755Cell22.leafHi ⟨171, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨171, by decide⟩ i) (CT755Cell22.leafHi ⟨171, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3895 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨172, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨172, by decide⟩ i) (CT755Cell22.leafHi ⟨172, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨172, by decide⟩ i) (CT755Cell22.leafHi ⟨172, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3898 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨175, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨175, by decide⟩ i) (CT755Cell22.leafHi ⟨175, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨175, by decide⟩ i) (CT755Cell22.leafHi ⟨175, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3900 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨177, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨177, by decide⟩ i) (CT755Cell22.leafHi ⟨177, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨177, by decide⟩ i) (CT755Cell22.leafHi ⟨177, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3901 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨178, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨178, by decide⟩ i) (CT755Cell22.leafHi ⟨178, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨178, by decide⟩ i) (CT755Cell22.leafHi ⟨178, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3904 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨181, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨181, by decide⟩ i) (CT755Cell22.leafHi ⟨181, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨181, by decide⟩ i) (CT755Cell22.leafHi ⟨181, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3906 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨183, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨183, by decide⟩ i) (CT755Cell22.leafHi ⟨183, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨183, by decide⟩ i) (CT755Cell22.leafHi ⟨183, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3907 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨184, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨184, by decide⟩ i) (CT755Cell22.leafHi ⟨184, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨184, by decide⟩ i) (CT755Cell22.leafHi ⟨184, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3909 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨186, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨186, by decide⟩ i) (CT755Cell22.leafHi ⟨186, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨186, by decide⟩ i) (CT755Cell22.leafHi ⟨186, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3911 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨188, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨188, by decide⟩ i) (CT755Cell22.leafHi ⟨188, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨188, by decide⟩ i) (CT755Cell22.leafHi ⟨188, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3913 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨190, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨190, by decide⟩ i) (CT755Cell22.leafHi ⟨190, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨190, by decide⟩ i) (CT755Cell22.leafHi ⟨190, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3915 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨192, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨192, by decide⟩ i) (CT755Cell22.leafHi ⟨192, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨192, by decide⟩ i) (CT755Cell22.leafHi ⟨192, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3918 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨195, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨195, by decide⟩ i) (CT755Cell22.leafHi ⟨195, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨195, by decide⟩ i) (CT755Cell22.leafHi ⟨195, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3919 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨196, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨196, by decide⟩ i) (CT755Cell22.leafHi ⟨196, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨196, by decide⟩ i) (CT755Cell22.leafHi ⟨196, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3923 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨200, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨200, by decide⟩ i) (CT755Cell22.leafHi ⟨200, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨200, by decide⟩ i) (CT755Cell22.leafHi ⟨200, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3924 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨201, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨201, by decide⟩ i) (CT755Cell22.leafHi ⟨201, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨201, by decide⟩ i) (CT755Cell22.leafHi ⟨201, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3927 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨204, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨204, by decide⟩ i) (CT755Cell22.leafHi ⟨204, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨204, by decide⟩ i) (CT755Cell22.leafHi ⟨204, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3929 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨206, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨206, by decide⟩ i) (CT755Cell22.leafHi ⟨206, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨206, by decide⟩ i) (CT755Cell22.leafHi ⟨206, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3932 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨209, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨209, by decide⟩ i) (CT755Cell22.leafHi ⟨209, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨209, by decide⟩ i) (CT755Cell22.leafHi ⟨209, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3935 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨212, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨212, by decide⟩ i) (CT755Cell22.leafHi ⟨212, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨212, by decide⟩ i) (CT755Cell22.leafHi ⟨212, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3937 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨214, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨214, by decide⟩ i) (CT755Cell22.leafHi ⟨214, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨214, by decide⟩ i) (CT755Cell22.leafHi ⟨214, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3940 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨217, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨217, by decide⟩ i) (CT755Cell22.leafHi ⟨217, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨217, by decide⟩ i) (CT755Cell22.leafHi ⟨217, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3941 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨218, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨218, by decide⟩ i) (CT755Cell22.leafHi ⟨218, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨218, by decide⟩ i) (CT755Cell22.leafHi ⟨218, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3943 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨220, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨220, by decide⟩ i) (CT755Cell22.leafHi ⟨220, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨220, by decide⟩ i) (CT755Cell22.leafHi ⟨220, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3944 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨221, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨221, by decide⟩ i) (CT755Cell22.leafHi ⟨221, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨221, by decide⟩ i) (CT755Cell22.leafHi ⟨221, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3947 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨224, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨224, by decide⟩ i) (CT755Cell22.leafHi ⟨224, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨224, by decide⟩ i) (CT755Cell22.leafHi ⟨224, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3948 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨225, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨225, by decide⟩ i) (CT755Cell22.leafHi ⟨225, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨225, by decide⟩ i) (CT755Cell22.leafHi ⟨225, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3951 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨228, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨228, by decide⟩ i) (CT755Cell22.leafHi ⟨228, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨228, by decide⟩ i) (CT755Cell22.leafHi ⟨228, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3953 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨230, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨230, by decide⟩ i) (CT755Cell22.leafHi ⟨230, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨230, by decide⟩ i) (CT755Cell22.leafHi ⟨230, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3956 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨233, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨233, by decide⟩ i) (CT755Cell22.leafHi ⟨233, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨233, by decide⟩ i) (CT755Cell22.leafHi ⟨233, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3957 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨234, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨234, by decide⟩ i) (CT755Cell22.leafHi ⟨234, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨234, by decide⟩ i) (CT755Cell22.leafHi ⟨234, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3959 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨236, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨236, by decide⟩ i) (CT755Cell22.leafHi ⟨236, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨236, by decide⟩ i) (CT755Cell22.leafHi ⟨236, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3960 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨237, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨237, by decide⟩ i) (CT755Cell22.leafHi ⟨237, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨237, by decide⟩ i) (CT755Cell22.leafHi ⟨237, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3962 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨239, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨239, by decide⟩ i) (CT755Cell22.leafHi ⟨239, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨239, by decide⟩ i) (CT755Cell22.leafHi ⟨239, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3964 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨241, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨241, by decide⟩ i) (CT755Cell22.leafHi ⟨241, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨241, by decide⟩ i) (CT755Cell22.leafHi ⟨241, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3965 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨242, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨242, by decide⟩ i) (CT755Cell22.leafHi ⟨242, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨242, by decide⟩ i) (CT755Cell22.leafHi ⟨242, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3967 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨244, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨244, by decide⟩ i) (CT755Cell22.leafHi ⟨244, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨244, by decide⟩ i) (CT755Cell22.leafHi ⟨244, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3969 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨246, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨246, by decide⟩ i) (CT755Cell22.leafHi ⟨246, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨246, by decide⟩ i) (CT755Cell22.leafHi ⟨246, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3970 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨247, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨247, by decide⟩ i) (CT755Cell22.leafHi ⟨247, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨247, by decide⟩ i) (CT755Cell22.leafHi ⟨247, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3972 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨249, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨249, by decide⟩ i) (CT755Cell22.leafHi ⟨249, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨249, by decide⟩ i) (CT755Cell22.leafHi ⟨249, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3974 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨251, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨251, by decide⟩ i) (CT755Cell22.leafHi ⟨251, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨251, by decide⟩ i) (CT755Cell22.leafHi ⟨251, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3975 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨252, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨252, by decide⟩ i) (CT755Cell22.leafHi ⟨252, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨252, by decide⟩ i) (CT755Cell22.leafHi ⟨252, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3977 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨254, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨254, by decide⟩ i) (CT755Cell22.leafHi ⟨254, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨254, by decide⟩ i) (CT755Cell22.leafHi ⟨254, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3978 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨255, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨255, by decide⟩ i) (CT755Cell22.leafHi ⟨255, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨255, by decide⟩ i) (CT755Cell22.leafHi ⟨255, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3980 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨257, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨257, by decide⟩ i) (CT755Cell22.leafHi ⟨257, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨257, by decide⟩ i) (CT755Cell22.leafHi ⟨257, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3982 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨259, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨259, by decide⟩ i) (CT755Cell22.leafHi ⟨259, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨259, by decide⟩ i) (CT755Cell22.leafHi ⟨259, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3984 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨261, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨261, by decide⟩ i) (CT755Cell22.leafHi ⟨261, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨261, by decide⟩ i) (CT755Cell22.leafHi ⟨261, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3985 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨262, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨262, by decide⟩ i) (CT755Cell22.leafHi ⟨262, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨262, by decide⟩ i) (CT755Cell22.leafHi ⟨262, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3986 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨263, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨263, by decide⟩ i) (CT755Cell22.leafHi ⟨263, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨263, by decide⟩ i) (CT755Cell22.leafHi ⟨263, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3987 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨264, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨264, by decide⟩ i) (CT755Cell22.leafHi ⟨264, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨264, by decide⟩ i) (CT755Cell22.leafHi ⟨264, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3988 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨265, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨265, by decide⟩ i) (CT755Cell22.leafHi ⟨265, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨265, by decide⟩ i) (CT755Cell22.leafHi ⟨265, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3989 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨266, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨266, by decide⟩ i) (CT755Cell22.leafHi ⟨266, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨266, by decide⟩ i) (CT755Cell22.leafHi ⟨266, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3990 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨267, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨267, by decide⟩ i) (CT755Cell22.leafHi ⟨267, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨267, by decide⟩ i) (CT755Cell22.leafHi ⟨267, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3992 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨269, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨269, by decide⟩ i) (CT755Cell22.leafHi ⟨269, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨269, by decide⟩ i) (CT755Cell22.leafHi ⟨269, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3993 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨270, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨270, by decide⟩ i) (CT755Cell22.leafHi ⟨270, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨270, by decide⟩ i) (CT755Cell22.leafHi ⟨270, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3994 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨271, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨271, by decide⟩ i) (CT755Cell22.leafHi ⟨271, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨271, by decide⟩ i) (CT755Cell22.leafHi ⟨271, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3995 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨272, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨272, by decide⟩ i) (CT755Cell22.leafHi ⟨272, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨272, by decide⟩ i) (CT755Cell22.leafHi ⟨272, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3996 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨273, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨273, by decide⟩ i) (CT755Cell22.leafHi ⟨273, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨273, by decide⟩ i) (CT755Cell22.leafHi ⟨273, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3998 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨275, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨275, by decide⟩ i) (CT755Cell22.leafHi ⟨275, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨275, by decide⟩ i) (CT755Cell22.leafHi ⟨275, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_3999 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨276, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨276, by decide⟩ i) (CT755Cell22.leafHi ⟨276, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨276, by decide⟩ i) (CT755Cell22.leafHi ⟨276, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4000 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨277, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨277, by decide⟩ i) (CT755Cell22.leafHi ⟨277, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨277, by decide⟩ i) (CT755Cell22.leafHi ⟨277, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4001 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨278, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨278, by decide⟩ i) (CT755Cell22.leafHi ⟨278, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨278, by decide⟩ i) (CT755Cell22.leafHi ⟨278, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4002 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨279, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨279, by decide⟩ i) (CT755Cell22.leafHi ⟨279, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨279, by decide⟩ i) (CT755Cell22.leafHi ⟨279, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4004 (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨281, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell22.leafLo ⟨281, by decide⟩ i) (CT755Cell22.leafHi ⟨281, by decide⟩ i)) (fun i => halfQ (CT755Cell22.leafLo ⟨281, by decide⟩ i) (CT755Cell22.leafHi ⟨281, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- The cell leaves as one dispatch. -/
theorem all_leaves (j : Fin 282) : ∀ x : Fin 6 → ℝ,
    (CT755Cell22.leafB j).mem x → SB755.P x := by
  intro x hx
  fin_cases j
  · exact disj_main (leaf_hpos hx) (dxp_3723 x hx) (P2LmainB69.L3723.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3724 x hx) (P2LmainB69.L3724.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3725 x hx) (P2LmainB69.L3725.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3726 x hx) (P2LmainB69.L3726.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3727 x hx) (P2LmainB69.L3727.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3728 x hx) (P2LmainB69.L3728.target_pos x hx)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B1.L3729.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_3730 x hx) (P2LmainB69.L3730.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3731 x hx) (P2LmainB70.L3731.target_pos x hx)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B1.L3732.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_3733 x hx) (P2LmainB70.L3733.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3734 x hx) (P2LmainB70.L3734.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3735 x hx) (P2LmainB70.L3735.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3736 x hx) (P2LmainB70.L3736.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3737 x hx) (P2LmainB70.L3737.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3738 x hx) (P2LmainB70.L3738.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3739 x hx) (P2LmainB70.L3739.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3740 x hx) (P2LmainB70.L3740.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3741 x hx) (P2LmainB70.L3741.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3742 x hx) (P2LmainB70.L3742.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3743 x hx) (P2LmainB70.L3743.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3744 x hx) (P2LmainB70.L3744.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3745 x hx) (P2LmainB70.L3745.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3746 x hx) (P2LmainB70.L3746.target_pos x hx)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B1.L3747.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_3748 x hx) (P2LmainB70.L3748.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3749 x hx) (P2LmainB70.L3749.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3750 x hx) (P2LmainB70.L3750.target_pos x hx)
  · exact disj_s56 (by have h := P2Ls56B2.L3751.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B1.L3752.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_3753 x hx) (P2LmainB70.L3753.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3754 x hx) (P2LmainB70.L3754.target_pos x hx)
  · exact disj_s56 (by have h := P2Ls56B2.L3755.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B1.L3756.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_s56 (by have h := P2Ls56B2.L3757.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_3758 x hx) (P2LmainB70.L3758.target_pos x hx)
  · exact disj_s56 (by have h := P2Ls56B2.L3759.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_s56 (by have h := P2Ls56B2.L3760.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_3761 x hx) (P2LmainB70.L3761.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3762 x hx) (P2LmainB70.L3762.target_pos x hx)
  · exact disj_s56 (by have h := P2Ls56B2.L3763.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_s56 (by have h := P2Ls56B2.L3764.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_3765 x hx) (P2LmainB70.L3765.target_pos x hx)
  · exact disj_s56 (by have h := P2Ls56B2.L3766.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_s56 (by have h := P2Ls56B2.L3767.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_3768 x hx) (P2LmainB70.L3768.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3769 x hx) (P2LmainB71.L3769.target_pos x hx)
  · exact disj_s56 (by have h := P2Ls56B2.L3770.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_3771 x hx) (P2LmainB71.L3771.target_pos x hx)
  · exact disj_s56 (by have h := P2Ls56B2.L3772.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_3773 x hx) (P2LmainB71.L3773.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3774 x hx) (P2LmainB71.L3774.target_pos x hx)
  · exact disj_s56 (by have h := P2Ls56B2.L3775.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B1.L3776.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_3777 x hx) (P2LmainB71.L3777.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3778 x hx) (P2LmainB71.L3778.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3779 x hx) (P2LmainB71.L3779.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3780 x hx) (P2LmainB71.L3780.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3781 x hx) (P2LmainB71.L3781.target_pos x hx)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B1.L3782.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_3783 x hx) (P2LmainB71.L3783.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3784 x hx) (P2LmainB71.L3784.target_pos x hx)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B1.L3785.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_3786 x hx) (P2LmainB71.L3786.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3787 x hx) (P2LmainB71.L3787.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B8.L3788.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_3789 x hx) (P2LmainB71.L3789.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B8.L3790.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B1.L3791.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_3792 x hx) (P2LmainB71.L3792.target_pos x hx)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B1.L3793.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_3794 x hx) (P2LmainB71.L3794.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3795 x hx) (P2LmainB71.L3795.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3796 x hx) (P2LmainB71.L3796.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3797 x hx) (P2LmainB71.L3797.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3798 x hx) (P2LmainB71.L3798.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3799 x hx) (P2LmainB71.L3799.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3800 x hx) (P2LmainB71.L3800.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3801 x hx) (P2LmainB71.L3801.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3802 x hx) (P2LmainB71.L3802.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3803 x hx) (P2LmainB71.L3803.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3804 x hx) (P2LmainB72.L3804.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3805 x hx) (P2LmainB72.L3805.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3806 x hx) (P2LmainB72.L3806.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3807 x hx) (P2LmainB72.L3807.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B8.L3808.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_3809 x hx) (P2LmainB72.L3809.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3810 x hx) (P2LmainB72.L3810.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3811 x hx) (P2LmainB72.L3811.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3812 x hx) (P2LmainB72.L3812.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B8.L3813.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_3814 x hx) (P2LmainB72.L3814.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B8.L3815.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_3816 x hx) (P2LmainB72.L3816.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3817 x hx) (P2LmainB72.L3817.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3818 x hx) (P2LmainB72.L3818.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3819 x hx) (P2LmainB72.L3819.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3820 x hx) (P2LmainB72.L3820.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3821 x hx) (P2LmainB72.L3821.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3822 x hx) (P2LmainB72.L3822.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3823 x hx) (P2LmainB72.L3823.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3824 x hx) (P2LmainB72.L3824.target_pos x hx)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B1.L3825.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_3826 x hx) (P2LmainB72.L3826.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3827 x hx) (P2LmainB72.L3827.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3828 x hx) (P2LmainB72.L3828.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3829 x hx) (P2LmainB72.L3829.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3830 x hx) (P2LmainB72.L3830.target_pos x hx)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B1.L3831.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_3832 x hx) (P2LmainB72.L3832.target_pos x hx)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B1.L3833.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_3834 x hx) (P2LmainB72.L3834.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L3835.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B1.L3836.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_3837 x hx) (P2LmainB73.L3837.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B8.L3838.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B1.L3839.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_3840 x hx) (P2LmainB73.L3840.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L3841.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B1.L3842.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_3843 x hx) (P2LmainB73.L3843.target_pos x hx)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B1.L3844.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_3845 x hx) (P2LmainB73.L3845.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3846 x hx) (P2LmainB73.L3846.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L3847.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_3848 x hx) (P2LmainB73.L3848.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3849 x hx) (P2LmainB73.L3849.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3850 x hx) (P2LmainB73.L3850.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L3851.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_3852 x hx) (P2LmainB73.L3852.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3853 x hx) (P2LmainB73.L3853.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3854 x hx) (P2LmainB73.L3854.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L3855.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_3856 x hx) (P2LmainB73.L3856.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3857 x hx) (P2LmainB73.L3857.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3858 x hx) (P2LmainB73.L3858.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L3859.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_3860 x hx) (P2LmainB73.L3860.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3861 x hx) (P2LmainB73.L3861.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3862 x hx) (P2LmainB73.L3862.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3863 x hx) (P2LmainB73.L3863.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3864 x hx) (P2LmainB73.L3864.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B8.L3865.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_3866 x hx) (P2LmainB73.L3866.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B8.L3867.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_3868 x hx) (P2LmainB73.L3868.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3869 x hx) (P2LmainB73.L3869.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3870 x hx) (P2LmainB73.L3870.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3871 x hx) (P2LmainB73.L3871.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3872 x hx) (P2LmainB73.L3872.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B8.L3873.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_3874 x hx) (P2LmainB74.L3874.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B8.L3875.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_3876 x hx) (P2LmainB74.L3876.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3877 x hx) (P2LmainB74.L3877.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3878 x hx) (P2LmainB74.L3878.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3879 x hx) (P2LmainB74.L3879.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3880 x hx) (P2LmainB74.L3880.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3881 x hx) (P2LmainB74.L3881.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3882 x hx) (P2LmainB74.L3882.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3883 x hx) (P2LmainB74.L3883.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3884 x hx) (P2LmainB74.L3884.target_pos x hx)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B1.L3885.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_3886 x hx) (P2LmainB74.L3886.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3887 x hx) (P2LmainB74.L3887.target_pos x hx)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B1.L3888.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_3889 x hx) (P2LmainB74.L3889.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3890 x hx) (P2LmainB74.L3890.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3891 x hx) (P2LmainB74.L3891.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3892 x hx) (P2LmainB74.L3892.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3893 x hx) (P2LmainB74.L3893.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3894 x hx) (P2LmainB74.L3894.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3895 x hx) (P2LmainB74.L3895.target_pos x hx)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B1.L3896.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_s45 (by have h := P2Ls45B1.L3897.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_3898 x hx) (P2LmainB74.L3898.target_pos x hx)
  · exact disj_s45 (by have h := P2Ls45B1.L3899.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_3900 x hx) (P2LmainB74.L3900.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3901 x hx) (P2LmainB74.L3901.target_pos x hx)
  · exact disj_s45 (by have h := P2Ls45B1.L3902.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_s45 (by have h := P2Ls45B1.L3903.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_3904 x hx) (P2LmainB74.L3904.target_pos x hx)
  · exact disj_s45 (by have h := P2Ls45B1.L3905.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_3906 x hx) (P2LmainB74.L3906.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3907 x hx) (P2LmainB74.L3907.target_pos x hx)
  · exact disj_s45 (by have h := P2Ls45B1.L3908.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_3909 x hx) (P2LmainB75.L3909.target_pos x hx)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B1.L3910.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_3911 x hx) (P2LmainB75.L3911.target_pos x hx)
  · exact disj_s45 (by have h := P2Ls45B1.L3912.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_3913 x hx) (P2LmainB75.L3913.target_pos x hx)
  · exact disj_s45 (by have h := P2Ls45B1.L3914.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_3915 x hx) (P2LmainB75.L3915.target_pos x hx)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B1.L3916.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_s56 (by have h := P2Ls56B2.L3917.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_3918 x hx) (P2LmainB75.L3918.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3919 x hx) (P2LmainB75.L3919.target_pos x hx)
  · exact disj_s56 (by have h := P2Ls56B2.L3920.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B1.L3921.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_s56 (by have h := P2Ls56B2.L3922.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_3923 x hx) (P2LmainB75.L3923.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3924 x hx) (P2LmainB75.L3924.target_pos x hx)
  · exact disj_s56 (by have h := P2Ls56B2.L3925.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B1.L3926.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_3927 x hx) (P2LmainB75.L3927.target_pos x hx)
  · exact disj_s56 (by have h := P2Ls56B2.L3928.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_3929 x hx) (P2LmainB75.L3929.target_pos x hx)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B1.L3930.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_s56 (by have h := P2Ls56B2.L3931.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_3932 x hx) (P2LmainB75.L3932.target_pos x hx)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B1.L3933.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_s56 (by have h := P2Ls56B2.L3934.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_3935 x hx) (P2LmainB75.L3935.target_pos x hx)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B1.L3936.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_3937 x hx) (P2LmainB75.L3937.target_pos x hx)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B1.L3938.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_s45 (by have h := P2Ls45B1.L3939.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_3940 x hx) (P2LmainB75.L3940.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3941 x hx) (P2LmainB75.L3941.target_pos x hx)
  · exact disj_s45 (by have h := P2Ls45B1.L3942.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_3943 x hx) (P2LmainB75.L3943.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3944 x hx) (P2LmainB75.L3944.target_pos x hx)
  · exact disj_s45 (by have h := P2Ls45B1.L3945.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_s45 (by have h := P2Ls45B1.L3946.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_3947 x hx) (P2LmainB75.L3947.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3948 x hx) (P2LmainB75.L3948.target_pos x hx)
  · exact disj_s45 (by have h := P2Ls45B1.L3949.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B8.L3950.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_3951 x hx) (P2LmainB75.L3951.target_pos x hx)
  · exact disj_s45 (by have h := P2Ls45B1.L3952.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_3953 x hx) (P2LmainB75.L3953.target_pos x hx)
  · exact disj_s45 (by have h := P2Ls45B1.L3954.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B1.L3955.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_3956 x hx) (P2LmainB75.L3956.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3957 x hx) (P2LmainB75.L3957.target_pos x hx)
  · exact disj_s45 (by have h := P2Ls45B1.L3958.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_3959 x hx) (P2LmainB75.L3959.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3960 x hx) (P2LmainB75.L3960.target_pos x hx)
  · exact disj_s45 (by have h := P2Ls45B1.L3961.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_3962 x hx) (P2LmainB76.L3962.target_pos x hx)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B1.L3963.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_3964 x hx) (P2LmainB76.L3964.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3965 x hx) (P2LmainB76.L3965.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L3966.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_3967 x hx) (P2LmainB76.L3967.target_pos x hx)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B1.L3968.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_3969 x hx) (P2LmainB76.L3969.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3970 x hx) (P2LmainB76.L3970.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L3971.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_3972 x hx) (P2LmainB76.L3972.target_pos x hx)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B1.L3973.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_3974 x hx) (P2LmainB76.L3974.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3975 x hx) (P2LmainB76.L3975.target_pos x hx)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B1.L3976.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_3977 x hx) (P2LmainB76.L3977.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3978 x hx) (P2LmainB76.L3978.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B8.L3979.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_3980 x hx) (P2LmainB76.L3980.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B8.L3981.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_3982 x hx) (P2LmainB76.L3982.target_pos x hx)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B1.L3983.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_3984 x hx) (P2LmainB76.L3984.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3985 x hx) (P2LmainB76.L3985.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3986 x hx) (P2LmainB76.L3986.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3987 x hx) (P2LmainB76.L3987.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3988 x hx) (P2LmainB76.L3988.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3989 x hx) (P2LmainB76.L3989.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3990 x hx) (P2LmainB76.L3990.target_pos x hx)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B1.L3991.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_3992 x hx) (P2LmainB76.L3992.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3993 x hx) (P2LmainB76.L3993.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3994 x hx) (P2LmainB76.L3994.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3995 x hx) (P2LmainB76.L3995.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3996 x hx) (P2LmainB76.L3996.target_pos x hx)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B1.L3997.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_3998 x hx) (P2LmainB77.L3998.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_3999 x hx) (P2LmainB77.L3999.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_4000 x hx) (P2LmainB77.L4000.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_4001 x hx) (P2LmainB77.L4001.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_4002 x hx) (P2LmainB77.L4002.target_pos x hx)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B1.L4003.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4004 x hx) (P2LmainB77.L4004.target_pos x hx)

/-- **Cell cover**: the whole cell box satisfies the cover predicate. -/
theorem cell_cover (x : Fin 6 → ℝ) (hx : (SB755.cellBox 22).mem x) :
    SB755.P x :=
  CT755Cell22.coverTree_covers (fun j => all_leaves j) x hx

end

#print axioms cell_cover

end RT755Cell22
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
