/-
P2RT35 — lane `t11-222-srccompact-w1` (2026-12-07).

Cell 35: 216 leaves (main:102, c126:53, c135:43, s56:18).
Per-leaf disjunct dispatch + the cell cover through `CT755Cell35.coverTree`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.DeltaXTaylor
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Disj
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc126B5
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc126B6
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc135B10
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc135B11
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB130
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB131
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB132
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB133
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB134
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Ls56B4

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot755
namespace RT755Cell35

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero toQ_lt toQ_dZero)

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section

/-- Every cell leaf box has a strictly positive lower corner. -/
theorem leafLo_pos (j : Fin 216) (i : Fin 6) :
    (0 : ℚ) < ((CT755Cell35.leafLo j i).toQ) := by
  have h : (dZero.lt (CT755Cell35.leafLo j i)) = true := by
    revert j i
    decide +kernel
  have h2 := (toQ_lt dZero (CT755Cell35.leafLo j i)).mp h
  rwa [toQ_dZero] at h2

/-- `0 < x i` on any cell leaf box. -/
theorem leaf_hpos {j : Fin 216} {x : Fin 6 → ℝ}
    (hx : (CT755Cell35.leafB j).mem x) : ∀ i, 0 < x i :=
  fun i => lt_of_lt_of_le
    (show (0 : ℝ) < ((CT755Cell35.leafLo j i).toQ : ℝ) by
      exact_mod_cast leafLo_pos j i)
    (hx i).1

/-- `0 ≤ x i` on any cell leaf box. -/
theorem leaf_hnonneg {j : Fin 216} {x : Fin 6 → ℝ}
    (hx : (CT755Cell35.leafB j).mem x) : ∀ i, 0 ≤ x i :=
  fun i => le_of_lt (leaf_hpos hx i)

theorem dxp_6297 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨2, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨2, by decide⟩ i) (CT755Cell35.leafHi ⟨2, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨2, by decide⟩ i) (CT755Cell35.leafHi ⟨2, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6302 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨7, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨7, by decide⟩ i) (CT755Cell35.leafHi ⟨7, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨7, by decide⟩ i) (CT755Cell35.leafHi ⟨7, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6306 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨11, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨11, by decide⟩ i) (CT755Cell35.leafHi ⟨11, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨11, by decide⟩ i) (CT755Cell35.leafHi ⟨11, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6309 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨14, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨14, by decide⟩ i) (CT755Cell35.leafHi ⟨14, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨14, by decide⟩ i) (CT755Cell35.leafHi ⟨14, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6312 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨17, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨17, by decide⟩ i) (CT755Cell35.leafHi ⟨17, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨17, by decide⟩ i) (CT755Cell35.leafHi ⟨17, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6315 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨20, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨20, by decide⟩ i) (CT755Cell35.leafHi ⟨20, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨20, by decide⟩ i) (CT755Cell35.leafHi ⟨20, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6318 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨23, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨23, by decide⟩ i) (CT755Cell35.leafHi ⟨23, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨23, by decide⟩ i) (CT755Cell35.leafHi ⟨23, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6320 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨25, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨25, by decide⟩ i) (CT755Cell35.leafHi ⟨25, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨25, by decide⟩ i) (CT755Cell35.leafHi ⟨25, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6323 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨28, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨28, by decide⟩ i) (CT755Cell35.leafHi ⟨28, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨28, by decide⟩ i) (CT755Cell35.leafHi ⟨28, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6325 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨30, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨30, by decide⟩ i) (CT755Cell35.leafHi ⟨30, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨30, by decide⟩ i) (CT755Cell35.leafHi ⟨30, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6327 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨32, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨32, by decide⟩ i) (CT755Cell35.leafHi ⟨32, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨32, by decide⟩ i) (CT755Cell35.leafHi ⟨32, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6328 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨33, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨33, by decide⟩ i) (CT755Cell35.leafHi ⟨33, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨33, by decide⟩ i) (CT755Cell35.leafHi ⟨33, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6329 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨34, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨34, by decide⟩ i) (CT755Cell35.leafHi ⟨34, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨34, by decide⟩ i) (CT755Cell35.leafHi ⟨34, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6330 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨35, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨35, by decide⟩ i) (CT755Cell35.leafHi ⟨35, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨35, by decide⟩ i) (CT755Cell35.leafHi ⟨35, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6331 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨36, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨36, by decide⟩ i) (CT755Cell35.leafHi ⟨36, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨36, by decide⟩ i) (CT755Cell35.leafHi ⟨36, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6332 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨37, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨37, by decide⟩ i) (CT755Cell35.leafHi ⟨37, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨37, by decide⟩ i) (CT755Cell35.leafHi ⟨37, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6333 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨38, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨38, by decide⟩ i) (CT755Cell35.leafHi ⟨38, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨38, by decide⟩ i) (CT755Cell35.leafHi ⟨38, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6334 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨39, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨39, by decide⟩ i) (CT755Cell35.leafHi ⟨39, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨39, by decide⟩ i) (CT755Cell35.leafHi ⟨39, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6335 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨40, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨40, by decide⟩ i) (CT755Cell35.leafHi ⟨40, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨40, by decide⟩ i) (CT755Cell35.leafHi ⟨40, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6336 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨41, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨41, by decide⟩ i) (CT755Cell35.leafHi ⟨41, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨41, by decide⟩ i) (CT755Cell35.leafHi ⟨41, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6337 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨42, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨42, by decide⟩ i) (CT755Cell35.leafHi ⟨42, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨42, by decide⟩ i) (CT755Cell35.leafHi ⟨42, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6338 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨43, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨43, by decide⟩ i) (CT755Cell35.leafHi ⟨43, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨43, by decide⟩ i) (CT755Cell35.leafHi ⟨43, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6339 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨44, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨44, by decide⟩ i) (CT755Cell35.leafHi ⟨44, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨44, by decide⟩ i) (CT755Cell35.leafHi ⟨44, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6340 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨45, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨45, by decide⟩ i) (CT755Cell35.leafHi ⟨45, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨45, by decide⟩ i) (CT755Cell35.leafHi ⟨45, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6342 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨47, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨47, by decide⟩ i) (CT755Cell35.leafHi ⟨47, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨47, by decide⟩ i) (CT755Cell35.leafHi ⟨47, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6343 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨48, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨48, by decide⟩ i) (CT755Cell35.leafHi ⟨48, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨48, by decide⟩ i) (CT755Cell35.leafHi ⟨48, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6344 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨49, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨49, by decide⟩ i) (CT755Cell35.leafHi ⟨49, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨49, by decide⟩ i) (CT755Cell35.leafHi ⟨49, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6345 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨50, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨50, by decide⟩ i) (CT755Cell35.leafHi ⟨50, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨50, by decide⟩ i) (CT755Cell35.leafHi ⟨50, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6347 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨52, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨52, by decide⟩ i) (CT755Cell35.leafHi ⟨52, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨52, by decide⟩ i) (CT755Cell35.leafHi ⟨52, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6348 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨53, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨53, by decide⟩ i) (CT755Cell35.leafHi ⟨53, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨53, by decide⟩ i) (CT755Cell35.leafHi ⟨53, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6349 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨54, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨54, by decide⟩ i) (CT755Cell35.leafHi ⟨54, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨54, by decide⟩ i) (CT755Cell35.leafHi ⟨54, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6350 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨55, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨55, by decide⟩ i) (CT755Cell35.leafHi ⟨55, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨55, by decide⟩ i) (CT755Cell35.leafHi ⟨55, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6351 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨56, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨56, by decide⟩ i) (CT755Cell35.leafHi ⟨56, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨56, by decide⟩ i) (CT755Cell35.leafHi ⟨56, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6353 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨58, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨58, by decide⟩ i) (CT755Cell35.leafHi ⟨58, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨58, by decide⟩ i) (CT755Cell35.leafHi ⟨58, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6354 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨59, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨59, by decide⟩ i) (CT755Cell35.leafHi ⟨59, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨59, by decide⟩ i) (CT755Cell35.leafHi ⟨59, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6355 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨60, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨60, by decide⟩ i) (CT755Cell35.leafHi ⟨60, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨60, by decide⟩ i) (CT755Cell35.leafHi ⟨60, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6356 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨61, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨61, by decide⟩ i) (CT755Cell35.leafHi ⟨61, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨61, by decide⟩ i) (CT755Cell35.leafHi ⟨61, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6357 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨62, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨62, by decide⟩ i) (CT755Cell35.leafHi ⟨62, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨62, by decide⟩ i) (CT755Cell35.leafHi ⟨62, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6358 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨63, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨63, by decide⟩ i) (CT755Cell35.leafHi ⟨63, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨63, by decide⟩ i) (CT755Cell35.leafHi ⟨63, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6359 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨64, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨64, by decide⟩ i) (CT755Cell35.leafHi ⟨64, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨64, by decide⟩ i) (CT755Cell35.leafHi ⟨64, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6360 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨65, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨65, by decide⟩ i) (CT755Cell35.leafHi ⟨65, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨65, by decide⟩ i) (CT755Cell35.leafHi ⟨65, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6361 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨66, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨66, by decide⟩ i) (CT755Cell35.leafHi ⟨66, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨66, by decide⟩ i) (CT755Cell35.leafHi ⟨66, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6362 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨67, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨67, by decide⟩ i) (CT755Cell35.leafHi ⟨67, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨67, by decide⟩ i) (CT755Cell35.leafHi ⟨67, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6363 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨68, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨68, by decide⟩ i) (CT755Cell35.leafHi ⟨68, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨68, by decide⟩ i) (CT755Cell35.leafHi ⟨68, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6364 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨69, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨69, by decide⟩ i) (CT755Cell35.leafHi ⟨69, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨69, by decide⟩ i) (CT755Cell35.leafHi ⟨69, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6365 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨70, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨70, by decide⟩ i) (CT755Cell35.leafHi ⟨70, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨70, by decide⟩ i) (CT755Cell35.leafHi ⟨70, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6366 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨71, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨71, by decide⟩ i) (CT755Cell35.leafHi ⟨71, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨71, by decide⟩ i) (CT755Cell35.leafHi ⟨71, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6367 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨72, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨72, by decide⟩ i) (CT755Cell35.leafHi ⟨72, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨72, by decide⟩ i) (CT755Cell35.leafHi ⟨72, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6368 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨73, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨73, by decide⟩ i) (CT755Cell35.leafHi ⟨73, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨73, by decide⟩ i) (CT755Cell35.leafHi ⟨73, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6376 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨81, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨81, by decide⟩ i) (CT755Cell35.leafHi ⟨81, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨81, by decide⟩ i) (CT755Cell35.leafHi ⟨81, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6380 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨85, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨85, by decide⟩ i) (CT755Cell35.leafHi ⟨85, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨85, by decide⟩ i) (CT755Cell35.leafHi ⟨85, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6384 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨89, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨89, by decide⟩ i) (CT755Cell35.leafHi ⟨89, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨89, by decide⟩ i) (CT755Cell35.leafHi ⟨89, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6393 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨98, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨98, by decide⟩ i) (CT755Cell35.leafHi ⟨98, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨98, by decide⟩ i) (CT755Cell35.leafHi ⟨98, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6397 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨102, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨102, by decide⟩ i) (CT755Cell35.leafHi ⟨102, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨102, by decide⟩ i) (CT755Cell35.leafHi ⟨102, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6400 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨105, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨105, by decide⟩ i) (CT755Cell35.leafHi ⟨105, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨105, by decide⟩ i) (CT755Cell35.leafHi ⟨105, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6401 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨106, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨106, by decide⟩ i) (CT755Cell35.leafHi ⟨106, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨106, by decide⟩ i) (CT755Cell35.leafHi ⟨106, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6404 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨109, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨109, by decide⟩ i) (CT755Cell35.leafHi ⟨109, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨109, by decide⟩ i) (CT755Cell35.leafHi ⟨109, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6405 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨110, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨110, by decide⟩ i) (CT755Cell35.leafHi ⟨110, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨110, by decide⟩ i) (CT755Cell35.leafHi ⟨110, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6407 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨112, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨112, by decide⟩ i) (CT755Cell35.leafHi ⟨112, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨112, by decide⟩ i) (CT755Cell35.leafHi ⟨112, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6408 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨113, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨113, by decide⟩ i) (CT755Cell35.leafHi ⟨113, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨113, by decide⟩ i) (CT755Cell35.leafHi ⟨113, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6411 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨116, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨116, by decide⟩ i) (CT755Cell35.leafHi ⟨116, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨116, by decide⟩ i) (CT755Cell35.leafHi ⟨116, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6415 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨120, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨120, by decide⟩ i) (CT755Cell35.leafHi ⟨120, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨120, by decide⟩ i) (CT755Cell35.leafHi ⟨120, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6419 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨124, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨124, by decide⟩ i) (CT755Cell35.leafHi ⟨124, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨124, by decide⟩ i) (CT755Cell35.leafHi ⟨124, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6421 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨126, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨126, by decide⟩ i) (CT755Cell35.leafHi ⟨126, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨126, by decide⟩ i) (CT755Cell35.leafHi ⟨126, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6424 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨129, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨129, by decide⟩ i) (CT755Cell35.leafHi ⟨129, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨129, by decide⟩ i) (CT755Cell35.leafHi ⟨129, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6426 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨131, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨131, by decide⟩ i) (CT755Cell35.leafHi ⟨131, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨131, by decide⟩ i) (CT755Cell35.leafHi ⟨131, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6429 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨134, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨134, by decide⟩ i) (CT755Cell35.leafHi ⟨134, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨134, by decide⟩ i) (CT755Cell35.leafHi ⟨134, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6431 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨136, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨136, by decide⟩ i) (CT755Cell35.leafHi ⟨136, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨136, by decide⟩ i) (CT755Cell35.leafHi ⟨136, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6434 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨139, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨139, by decide⟩ i) (CT755Cell35.leafHi ⟨139, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨139, by decide⟩ i) (CT755Cell35.leafHi ⟨139, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6436 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨141, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨141, by decide⟩ i) (CT755Cell35.leafHi ⟨141, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨141, by decide⟩ i) (CT755Cell35.leafHi ⟨141, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6437 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨142, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨142, by decide⟩ i) (CT755Cell35.leafHi ⟨142, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨142, by decide⟩ i) (CT755Cell35.leafHi ⟨142, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6439 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨144, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨144, by decide⟩ i) (CT755Cell35.leafHi ⟨144, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨144, by decide⟩ i) (CT755Cell35.leafHi ⟨144, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6440 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨145, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨145, by decide⟩ i) (CT755Cell35.leafHi ⟨145, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨145, by decide⟩ i) (CT755Cell35.leafHi ⟨145, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6441 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨146, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨146, by decide⟩ i) (CT755Cell35.leafHi ⟨146, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨146, by decide⟩ i) (CT755Cell35.leafHi ⟨146, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6443 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨148, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨148, by decide⟩ i) (CT755Cell35.leafHi ⟨148, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨148, by decide⟩ i) (CT755Cell35.leafHi ⟨148, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6445 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨150, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨150, by decide⟩ i) (CT755Cell35.leafHi ⟨150, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨150, by decide⟩ i) (CT755Cell35.leafHi ⟨150, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6446 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨151, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨151, by decide⟩ i) (CT755Cell35.leafHi ⟨151, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨151, by decide⟩ i) (CT755Cell35.leafHi ⟨151, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6447 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨152, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨152, by decide⟩ i) (CT755Cell35.leafHi ⟨152, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨152, by decide⟩ i) (CT755Cell35.leafHi ⟨152, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6448 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨153, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨153, by decide⟩ i) (CT755Cell35.leafHi ⟨153, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨153, by decide⟩ i) (CT755Cell35.leafHi ⟨153, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6450 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨155, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨155, by decide⟩ i) (CT755Cell35.leafHi ⟨155, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨155, by decide⟩ i) (CT755Cell35.leafHi ⟨155, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6452 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨157, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨157, by decide⟩ i) (CT755Cell35.leafHi ⟨157, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨157, by decide⟩ i) (CT755Cell35.leafHi ⟨157, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6453 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨158, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨158, by decide⟩ i) (CT755Cell35.leafHi ⟨158, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨158, by decide⟩ i) (CT755Cell35.leafHi ⟨158, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6455 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨160, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨160, by decide⟩ i) (CT755Cell35.leafHi ⟨160, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨160, by decide⟩ i) (CT755Cell35.leafHi ⟨160, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6458 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨163, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨163, by decide⟩ i) (CT755Cell35.leafHi ⟨163, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨163, by decide⟩ i) (CT755Cell35.leafHi ⟨163, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6460 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨165, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨165, by decide⟩ i) (CT755Cell35.leafHi ⟨165, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨165, by decide⟩ i) (CT755Cell35.leafHi ⟨165, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6462 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨167, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨167, by decide⟩ i) (CT755Cell35.leafHi ⟨167, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨167, by decide⟩ i) (CT755Cell35.leafHi ⟨167, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6463 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨168, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨168, by decide⟩ i) (CT755Cell35.leafHi ⟨168, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨168, by decide⟩ i) (CT755Cell35.leafHi ⟨168, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6467 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨172, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨172, by decide⟩ i) (CT755Cell35.leafHi ⟨172, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨172, by decide⟩ i) (CT755Cell35.leafHi ⟨172, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6471 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨176, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨176, by decide⟩ i) (CT755Cell35.leafHi ⟨176, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨176, by decide⟩ i) (CT755Cell35.leafHi ⟨176, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6485 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨190, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨190, by decide⟩ i) (CT755Cell35.leafHi ⟨190, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨190, by decide⟩ i) (CT755Cell35.leafHi ⟨190, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6488 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨193, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨193, by decide⟩ i) (CT755Cell35.leafHi ⟨193, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨193, by decide⟩ i) (CT755Cell35.leafHi ⟨193, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6491 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨196, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨196, by decide⟩ i) (CT755Cell35.leafHi ⟨196, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨196, by decide⟩ i) (CT755Cell35.leafHi ⟨196, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6494 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨199, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨199, by decide⟩ i) (CT755Cell35.leafHi ⟨199, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨199, by decide⟩ i) (CT755Cell35.leafHi ⟨199, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6497 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨202, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨202, by decide⟩ i) (CT755Cell35.leafHi ⟨202, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨202, by decide⟩ i) (CT755Cell35.leafHi ⟨202, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6499 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨204, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨204, by decide⟩ i) (CT755Cell35.leafHi ⟨204, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨204, by decide⟩ i) (CT755Cell35.leafHi ⟨204, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6502 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨207, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨207, by decide⟩ i) (CT755Cell35.leafHi ⟨207, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨207, by decide⟩ i) (CT755Cell35.leafHi ⟨207, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6504 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨209, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨209, by decide⟩ i) (CT755Cell35.leafHi ⟨209, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨209, by decide⟩ i) (CT755Cell35.leafHi ⟨209, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6506 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨211, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨211, by decide⟩ i) (CT755Cell35.leafHi ⟨211, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨211, by decide⟩ i) (CT755Cell35.leafHi ⟨211, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6507 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨212, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨212, by decide⟩ i) (CT755Cell35.leafHi ⟨212, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨212, by decide⟩ i) (CT755Cell35.leafHi ⟨212, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6508 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨213, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨213, by decide⟩ i) (CT755Cell35.leafHi ⟨213, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨213, by decide⟩ i) (CT755Cell35.leafHi ⟨213, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6509 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨214, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨214, by decide⟩ i) (CT755Cell35.leafHi ⟨214, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨214, by decide⟩ i) (CT755Cell35.leafHi ⟨214, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_6510 (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨215, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell35.leafLo ⟨215, by decide⟩ i) (CT755Cell35.leafHi ⟨215, by decide⟩ i)) (fun i => halfQ (CT755Cell35.leafLo ⟨215, by decide⟩ i) (CT755Cell35.leafHi ⟨215, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- The cell leaves as one dispatch. -/
theorem all_leaves (j : Fin 216) : ∀ x : Fin 6 → ℝ,
    (CT755Cell35.leafB j).mem x → SB755.P x := by
  intro x hx
  fin_cases j
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B5.L6295.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B5.L6296.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6297 x hx) (P2LmainB130.L6297.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B5.L6298.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B10.L6299.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B5.L6300.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B5.L6301.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6302 x hx) (P2LmainB130.L6302.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B5.L6303.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B10.L6304.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B5.L6305.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6306 x hx) (P2LmainB130.L6306.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B5.L6307.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B5.L6308.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6309 x hx) (P2LmainB130.L6309.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6310.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6311.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6312 x hx) (P2LmainB130.L6312.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6313.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6314.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6315 x hx) (P2LmainB130.L6315.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6316.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B10.L6317.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6318 x hx) (P2LmainB130.L6318.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B10.L6319.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6320 x hx) (P2LmainB130.L6320.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B10.L6321.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B10.L6322.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6323 x hx) (P2LmainB130.L6323.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B10.L6324.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6325 x hx) (P2LmainB131.L6325.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B10.L6326.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6327 x hx) (P2LmainB131.L6327.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6328 x hx) (P2LmainB131.L6328.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6329 x hx) (P2LmainB131.L6329.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6330 x hx) (P2LmainB131.L6330.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6331 x hx) (P2LmainB131.L6331.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6332 x hx) (P2LmainB131.L6332.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6333 x hx) (P2LmainB131.L6333.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6334 x hx) (P2LmainB131.L6334.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6335 x hx) (P2LmainB131.L6335.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6336 x hx) (P2LmainB131.L6336.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6337 x hx) (P2LmainB131.L6337.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6338 x hx) (P2LmainB131.L6338.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6339 x hx) (P2LmainB131.L6339.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6340 x hx) (P2LmainB131.L6340.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6341.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6342 x hx) (P2LmainB131.L6342.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6343 x hx) (P2LmainB131.L6343.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6344 x hx) (P2LmainB131.L6344.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6345 x hx) (P2LmainB131.L6345.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6346.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6347 x hx) (P2LmainB131.L6347.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6348 x hx) (P2LmainB131.L6348.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6349 x hx) (P2LmainB131.L6349.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6350 x hx) (P2LmainB131.L6350.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6351 x hx) (P2LmainB131.L6351.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6352.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6353 x hx) (P2LmainB131.L6353.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6354 x hx) (P2LmainB132.L6354.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6355 x hx) (P2LmainB132.L6355.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6356 x hx) (P2LmainB132.L6356.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6357 x hx) (P2LmainB132.L6357.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6358 x hx) (P2LmainB132.L6358.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6359 x hx) (P2LmainB132.L6359.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6360 x hx) (P2LmainB132.L6360.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6361 x hx) (P2LmainB132.L6361.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6362 x hx) (P2LmainB132.L6362.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6363 x hx) (P2LmainB132.L6363.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6364 x hx) (P2LmainB132.L6364.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6365 x hx) (P2LmainB132.L6365.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6366 x hx) (P2LmainB132.L6366.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6367 x hx) (P2LmainB132.L6367.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6368 x hx) (P2LmainB132.L6368.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6369.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_s56 (by have h := P2Ls56B4.L6370.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B10.L6371.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_s56 (by have h := P2Ls56B4.L6372.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B10.L6373.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_s56 (by have h := P2Ls56B4.L6374.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6375.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6376 x hx) (P2LmainB132.L6376.target_pos x hx)
  · exact disj_s56 (by have h := P2Ls56B4.L6377.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_s56 (by have h := P2Ls56B4.L6378.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6379.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6380 x hx) (P2LmainB132.L6380.target_pos x hx)
  · exact disj_s56 (by have h := P2Ls56B4.L6381.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_s56 (by have h := P2Ls56B4.L6382.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6383.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6384 x hx) (P2LmainB132.L6384.target_pos x hx)
  · exact disj_s56 (by have h := P2Ls56B4.L6385.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_s56 (by have h := P2Ls56B4.L6386.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6387.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6388.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6389.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_s56 (by have h := P2Ls56B4.L6390.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_s56 (by have h := P2Ls56B4.L6391.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6392.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6393 x hx) (P2LmainB132.L6393.target_pos x hx)
  · exact disj_s56 (by have h := P2Ls56B4.L6394.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_s56 (by have h := P2Ls56B4.L6395.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6396.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6397 x hx) (P2LmainB132.L6397.target_pos x hx)
  · exact disj_s56 (by have h := P2Ls56B4.L6398.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_s56 (by have h := P2Ls56B4.L6399.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6400 x hx) (P2LmainB132.L6400.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6401 x hx) (P2LmainB132.L6401.target_pos x hx)
  · exact disj_s56 (by have h := P2Ls56B4.L6402.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_s56 (by have h := P2Ls56B4.L6403.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6404 x hx) (P2LmainB132.L6404.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6405 x hx) (P2LmainB132.L6405.target_pos x hx)
  · exact disj_s56 (by have h := P2Ls56B4.L6406.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6407 x hx) (P2LmainB132.L6407.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6408 x hx) (P2LmainB133.L6408.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B10.L6409.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6410.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6411 x hx) (P2LmainB133.L6411.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6412.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B10.L6413.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6414.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6415 x hx) (P2LmainB133.L6415.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6416.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B10.L6417.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B10.L6418.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6419 x hx) (P2LmainB133.L6419.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B10.L6420.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6421 x hx) (P2LmainB133.L6421.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B10.L6422.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B10.L6423.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6424 x hx) (P2LmainB133.L6424.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B10.L6425.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6426 x hx) (P2LmainB133.L6426.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B10.L6427.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B10.L6428.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6429 x hx) (P2LmainB133.L6429.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B10.L6430.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6431 x hx) (P2LmainB133.L6431.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B10.L6432.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B10.L6433.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6434 x hx) (P2LmainB133.L6434.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B10.L6435.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6436 x hx) (P2LmainB133.L6436.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6437 x hx) (P2LmainB133.L6437.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B10.L6438.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6439 x hx) (P2LmainB133.L6439.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6440 x hx) (P2LmainB133.L6440.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6441 x hx) (P2LmainB133.L6441.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B10.L6442.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6443 x hx) (P2LmainB133.L6443.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B10.L6444.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6445 x hx) (P2LmainB133.L6445.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6446 x hx) (P2LmainB133.L6446.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6447 x hx) (P2LmainB133.L6447.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6448 x hx) (P2LmainB133.L6448.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B10.L6449.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6450 x hx) (P2LmainB133.L6450.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B10.L6451.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6452 x hx) (P2LmainB133.L6452.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6453 x hx) (P2LmainB133.L6453.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B10.L6454.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6455 x hx) (P2LmainB133.L6455.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B10.L6456.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B10.L6457.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6458 x hx) (P2LmainB133.L6458.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L6459.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6460 x hx) (P2LmainB134.L6460.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L6461.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6462 x hx) (P2LmainB134.L6462.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6463 x hx) (P2LmainB134.L6463.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6464.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L6465.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6466.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6467 x hx) (P2LmainB134.L6467.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6468.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L6469.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6470.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6471 x hx) (P2LmainB134.L6471.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6472.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L6473.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6474.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6475.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6476.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6477.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L6478.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6479.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6480.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6481.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6482.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L6483.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6484.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6485 x hx) (P2LmainB134.L6485.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6486.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6487.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6488 x hx) (P2LmainB134.L6488.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6489.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6490.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6491 x hx) (P2LmainB134.L6491.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6492.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6493.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6494 x hx) (P2LmainB134.L6494.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6495.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L6496.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6497 x hx) (P2LmainB134.L6497.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6498.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6499 x hx) (P2LmainB134.L6499.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L6500.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L6501.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6502 x hx) (P2LmainB134.L6502.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B6.L6503.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6504 x hx) (P2LmainB134.L6504.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L6505.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_6506 x hx) (P2LmainB134.L6506.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6507 x hx) (P2LmainB134.L6507.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6508 x hx) (P2LmainB134.L6508.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6509 x hx) (P2LmainB134.L6509.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_6510 x hx) (P2LmainB134.L6510.target_pos x hx)

/-- **Cell cover**: the whole cell box satisfies the cover predicate. -/
theorem cell_cover (x : Fin 6 → ℝ) (hx : (SB755.cellBox 35).mem x) :
    SB755.P x :=
  CT755Cell35.coverTree_covers (fun j => all_leaves j) x hx

end

#print axioms cell_cover

end RT755Cell35
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
