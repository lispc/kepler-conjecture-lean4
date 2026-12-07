/-
P2RT25 — lane `t11-222-srccompact-w1` (2026-12-07).

Cell 25: 299 leaves (main:144, c126:94, c135:4, s45:29, s56:28).
Per-leaf disjunct dispatch + the cell cover through `CT755Cell25.coverTree`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.DeltaXTaylor
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Disj
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc126B3
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc126B4
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc135B9
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB84
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB85
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB86
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB87
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB88
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB89
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB90
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Ls45B2
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Ls56B3

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot755
namespace RT755Cell25

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero toQ_lt toQ_dZero)

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section

/-- Every cell leaf box has a strictly positive lower corner. -/
theorem leafLo_pos (j : Fin 299) (i : Fin 6) :
    (0 : ℚ) < ((CT755Cell25.leafLo j i).toQ) := by
  have h : (dZero.lt (CT755Cell25.leafLo j i)) = true := by
    revert j i
    decide +kernel
  have h2 := (toQ_lt dZero (CT755Cell25.leafLo j i)).mp h
  rwa [toQ_dZero] at h2

/-- `0 < x i` on any cell leaf box. -/
theorem leaf_hpos {j : Fin 299} {x : Fin 6 → ℝ}
    (hx : (CT755Cell25.leafB j).mem x) : ∀ i, 0 < x i :=
  fun i => lt_of_lt_of_le
    (show (0 : ℝ) < ((CT755Cell25.leafLo j i).toQ : ℝ) by
      exact_mod_cast leafLo_pos j i)
    (hx i).1

/-- `0 ≤ x i` on any cell leaf box. -/
theorem leaf_hnonneg {j : Fin 299} {x : Fin 6 → ℝ}
    (hx : (CT755Cell25.leafB j).mem x) : ∀ i, 0 ≤ x i :=
  fun i => le_of_lt (leaf_hpos hx i)

theorem dxp_4321 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨1, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨1, by decide⟩ i) (CT755Cell25.leafHi ⟨1, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨1, by decide⟩ i) (CT755Cell25.leafHi ⟨1, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4324 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨4, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨4, by decide⟩ i) (CT755Cell25.leafHi ⟨4, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨4, by decide⟩ i) (CT755Cell25.leafHi ⟨4, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4327 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨7, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨7, by decide⟩ i) (CT755Cell25.leafHi ⟨7, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨7, by decide⟩ i) (CT755Cell25.leafHi ⟨7, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4330 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨10, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨10, by decide⟩ i) (CT755Cell25.leafHi ⟨10, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨10, by decide⟩ i) (CT755Cell25.leafHi ⟨10, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4332 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨12, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨12, by decide⟩ i) (CT755Cell25.leafHi ⟨12, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨12, by decide⟩ i) (CT755Cell25.leafHi ⟨12, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4334 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨14, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨14, by decide⟩ i) (CT755Cell25.leafHi ⟨14, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨14, by decide⟩ i) (CT755Cell25.leafHi ⟨14, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4336 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨16, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨16, by decide⟩ i) (CT755Cell25.leafHi ⟨16, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨16, by decide⟩ i) (CT755Cell25.leafHi ⟨16, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4338 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨18, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨18, by decide⟩ i) (CT755Cell25.leafHi ⟨18, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨18, by decide⟩ i) (CT755Cell25.leafHi ⟨18, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4340 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨20, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨20, by decide⟩ i) (CT755Cell25.leafHi ⟨20, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨20, by decide⟩ i) (CT755Cell25.leafHi ⟨20, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4341 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨21, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨21, by decide⟩ i) (CT755Cell25.leafHi ⟨21, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨21, by decide⟩ i) (CT755Cell25.leafHi ⟨21, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4342 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨22, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨22, by decide⟩ i) (CT755Cell25.leafHi ⟨22, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨22, by decide⟩ i) (CT755Cell25.leafHi ⟨22, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4343 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨23, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨23, by decide⟩ i) (CT755Cell25.leafHi ⟨23, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨23, by decide⟩ i) (CT755Cell25.leafHi ⟨23, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4344 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨24, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨24, by decide⟩ i) (CT755Cell25.leafHi ⟨24, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨24, by decide⟩ i) (CT755Cell25.leafHi ⟨24, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4345 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨25, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨25, by decide⟩ i) (CT755Cell25.leafHi ⟨25, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨25, by decide⟩ i) (CT755Cell25.leafHi ⟨25, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4346 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨26, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨26, by decide⟩ i) (CT755Cell25.leafHi ⟨26, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨26, by decide⟩ i) (CT755Cell25.leafHi ⟨26, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4347 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨27, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨27, by decide⟩ i) (CT755Cell25.leafHi ⟨27, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨27, by decide⟩ i) (CT755Cell25.leafHi ⟨27, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4348 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨28, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨28, by decide⟩ i) (CT755Cell25.leafHi ⟨28, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨28, by decide⟩ i) (CT755Cell25.leafHi ⟨28, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4349 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨29, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨29, by decide⟩ i) (CT755Cell25.leafHi ⟨29, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨29, by decide⟩ i) (CT755Cell25.leafHi ⟨29, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4350 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨30, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨30, by decide⟩ i) (CT755Cell25.leafHi ⟨30, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨30, by decide⟩ i) (CT755Cell25.leafHi ⟨30, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4351 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨31, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨31, by decide⟩ i) (CT755Cell25.leafHi ⟨31, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨31, by decide⟩ i) (CT755Cell25.leafHi ⟨31, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4352 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨32, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨32, by decide⟩ i) (CT755Cell25.leafHi ⟨32, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨32, by decide⟩ i) (CT755Cell25.leafHi ⟨32, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4353 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨33, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨33, by decide⟩ i) (CT755Cell25.leafHi ⟨33, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨33, by decide⟩ i) (CT755Cell25.leafHi ⟨33, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4356 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨36, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨36, by decide⟩ i) (CT755Cell25.leafHi ⟨36, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨36, by decide⟩ i) (CT755Cell25.leafHi ⟨36, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4360 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨40, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨40, by decide⟩ i) (CT755Cell25.leafHi ⟨40, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨40, by decide⟩ i) (CT755Cell25.leafHi ⟨40, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4363 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨43, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨43, by decide⟩ i) (CT755Cell25.leafHi ⟨43, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨43, by decide⟩ i) (CT755Cell25.leafHi ⟨43, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4365 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨45, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨45, by decide⟩ i) (CT755Cell25.leafHi ⟨45, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨45, by decide⟩ i) (CT755Cell25.leafHi ⟨45, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4367 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨47, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨47, by decide⟩ i) (CT755Cell25.leafHi ⟨47, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨47, by decide⟩ i) (CT755Cell25.leafHi ⟨47, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4371 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨51, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨51, by decide⟩ i) (CT755Cell25.leafHi ⟨51, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨51, by decide⟩ i) (CT755Cell25.leafHi ⟨51, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4373 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨53, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨53, by decide⟩ i) (CT755Cell25.leafHi ⟨53, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨53, by decide⟩ i) (CT755Cell25.leafHi ⟨53, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4375 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨55, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨55, by decide⟩ i) (CT755Cell25.leafHi ⟨55, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨55, by decide⟩ i) (CT755Cell25.leafHi ⟨55, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4376 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨56, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨56, by decide⟩ i) (CT755Cell25.leafHi ⟨56, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨56, by decide⟩ i) (CT755Cell25.leafHi ⟨56, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4377 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨57, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨57, by decide⟩ i) (CT755Cell25.leafHi ⟨57, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨57, by decide⟩ i) (CT755Cell25.leafHi ⟨57, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4379 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨59, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨59, by decide⟩ i) (CT755Cell25.leafHi ⟨59, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨59, by decide⟩ i) (CT755Cell25.leafHi ⟨59, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4382 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨62, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨62, by decide⟩ i) (CT755Cell25.leafHi ⟨62, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨62, by decide⟩ i) (CT755Cell25.leafHi ⟨62, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4385 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨65, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨65, by decide⟩ i) (CT755Cell25.leafHi ⟨65, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨65, by decide⟩ i) (CT755Cell25.leafHi ⟨65, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4388 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨68, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨68, by decide⟩ i) (CT755Cell25.leafHi ⟨68, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨68, by decide⟩ i) (CT755Cell25.leafHi ⟨68, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4390 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨70, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨70, by decide⟩ i) (CT755Cell25.leafHi ⟨70, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨70, by decide⟩ i) (CT755Cell25.leafHi ⟨70, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4393 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨73, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨73, by decide⟩ i) (CT755Cell25.leafHi ⟨73, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨73, by decide⟩ i) (CT755Cell25.leafHi ⟨73, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4396 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨76, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨76, by decide⟩ i) (CT755Cell25.leafHi ⟨76, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨76, by decide⟩ i) (CT755Cell25.leafHi ⟨76, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4399 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨79, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨79, by decide⟩ i) (CT755Cell25.leafHi ⟨79, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨79, by decide⟩ i) (CT755Cell25.leafHi ⟨79, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4401 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨81, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨81, by decide⟩ i) (CT755Cell25.leafHi ⟨81, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨81, by decide⟩ i) (CT755Cell25.leafHi ⟨81, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4402 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨82, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨82, by decide⟩ i) (CT755Cell25.leafHi ⟨82, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨82, by decide⟩ i) (CT755Cell25.leafHi ⟨82, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4403 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨83, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨83, by decide⟩ i) (CT755Cell25.leafHi ⟨83, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨83, by decide⟩ i) (CT755Cell25.leafHi ⟨83, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4405 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨85, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨85, by decide⟩ i) (CT755Cell25.leafHi ⟨85, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨85, by decide⟩ i) (CT755Cell25.leafHi ⟨85, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4406 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨86, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨86, by decide⟩ i) (CT755Cell25.leafHi ⟨86, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨86, by decide⟩ i) (CT755Cell25.leafHi ⟨86, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4407 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨87, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨87, by decide⟩ i) (CT755Cell25.leafHi ⟨87, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨87, by decide⟩ i) (CT755Cell25.leafHi ⟨87, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4408 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨88, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨88, by decide⟩ i) (CT755Cell25.leafHi ⟨88, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨88, by decide⟩ i) (CT755Cell25.leafHi ⟨88, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4410 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨90, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨90, by decide⟩ i) (CT755Cell25.leafHi ⟨90, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨90, by decide⟩ i) (CT755Cell25.leafHi ⟨90, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4412 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨92, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨92, by decide⟩ i) (CT755Cell25.leafHi ⟨92, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨92, by decide⟩ i) (CT755Cell25.leafHi ⟨92, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4413 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨93, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨93, by decide⟩ i) (CT755Cell25.leafHi ⟨93, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨93, by decide⟩ i) (CT755Cell25.leafHi ⟨93, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4414 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨94, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨94, by decide⟩ i) (CT755Cell25.leafHi ⟨94, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨94, by decide⟩ i) (CT755Cell25.leafHi ⟨94, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4415 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨95, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨95, by decide⟩ i) (CT755Cell25.leafHi ⟨95, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨95, by decide⟩ i) (CT755Cell25.leafHi ⟨95, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4416 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨96, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨96, by decide⟩ i) (CT755Cell25.leafHi ⟨96, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨96, by decide⟩ i) (CT755Cell25.leafHi ⟨96, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4417 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨97, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨97, by decide⟩ i) (CT755Cell25.leafHi ⟨97, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨97, by decide⟩ i) (CT755Cell25.leafHi ⟨97, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4418 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨98, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨98, by decide⟩ i) (CT755Cell25.leafHi ⟨98, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨98, by decide⟩ i) (CT755Cell25.leafHi ⟨98, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4419 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨99, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨99, by decide⟩ i) (CT755Cell25.leafHi ⟨99, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨99, by decide⟩ i) (CT755Cell25.leafHi ⟨99, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4420 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨100, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨100, by decide⟩ i) (CT755Cell25.leafHi ⟨100, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨100, by decide⟩ i) (CT755Cell25.leafHi ⟨100, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4421 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨101, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨101, by decide⟩ i) (CT755Cell25.leafHi ⟨101, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨101, by decide⟩ i) (CT755Cell25.leafHi ⟨101, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4422 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨102, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨102, by decide⟩ i) (CT755Cell25.leafHi ⟨102, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨102, by decide⟩ i) (CT755Cell25.leafHi ⟨102, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4423 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨103, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨103, by decide⟩ i) (CT755Cell25.leafHi ⟨103, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨103, by decide⟩ i) (CT755Cell25.leafHi ⟨103, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4424 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨104, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨104, by decide⟩ i) (CT755Cell25.leafHi ⟨104, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨104, by decide⟩ i) (CT755Cell25.leafHi ⟨104, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4425 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨105, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨105, by decide⟩ i) (CT755Cell25.leafHi ⟨105, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨105, by decide⟩ i) (CT755Cell25.leafHi ⟨105, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4426 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨106, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨106, by decide⟩ i) (CT755Cell25.leafHi ⟨106, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨106, by decide⟩ i) (CT755Cell25.leafHi ⟨106, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4427 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨107, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨107, by decide⟩ i) (CT755Cell25.leafHi ⟨107, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨107, by decide⟩ i) (CT755Cell25.leafHi ⟨107, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4428 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨108, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨108, by decide⟩ i) (CT755Cell25.leafHi ⟨108, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨108, by decide⟩ i) (CT755Cell25.leafHi ⟨108, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4429 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨109, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨109, by decide⟩ i) (CT755Cell25.leafHi ⟨109, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨109, by decide⟩ i) (CT755Cell25.leafHi ⟨109, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4432 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨112, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨112, by decide⟩ i) (CT755Cell25.leafHi ⟨112, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨112, by decide⟩ i) (CT755Cell25.leafHi ⟨112, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4435 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨115, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨115, by decide⟩ i) (CT755Cell25.leafHi ⟨115, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨115, by decide⟩ i) (CT755Cell25.leafHi ⟨115, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4438 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨118, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨118, by decide⟩ i) (CT755Cell25.leafHi ⟨118, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨118, by decide⟩ i) (CT755Cell25.leafHi ⟨118, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4441 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨121, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨121, by decide⟩ i) (CT755Cell25.leafHi ⟨121, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨121, by decide⟩ i) (CT755Cell25.leafHi ⟨121, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4443 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨123, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨123, by decide⟩ i) (CT755Cell25.leafHi ⟨123, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨123, by decide⟩ i) (CT755Cell25.leafHi ⟨123, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4444 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨124, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨124, by decide⟩ i) (CT755Cell25.leafHi ⟨124, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨124, by decide⟩ i) (CT755Cell25.leafHi ⟨124, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4446 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨126, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨126, by decide⟩ i) (CT755Cell25.leafHi ⟨126, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨126, by decide⟩ i) (CT755Cell25.leafHi ⟨126, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4448 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨128, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨128, by decide⟩ i) (CT755Cell25.leafHi ⟨128, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨128, by decide⟩ i) (CT755Cell25.leafHi ⟨128, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4451 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨131, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨131, by decide⟩ i) (CT755Cell25.leafHi ⟨131, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨131, by decide⟩ i) (CT755Cell25.leafHi ⟨131, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4454 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨134, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨134, by decide⟩ i) (CT755Cell25.leafHi ⟨134, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨134, by decide⟩ i) (CT755Cell25.leafHi ⟨134, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4457 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨137, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨137, by decide⟩ i) (CT755Cell25.leafHi ⟨137, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨137, by decide⟩ i) (CT755Cell25.leafHi ⟨137, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4460 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨140, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨140, by decide⟩ i) (CT755Cell25.leafHi ⟨140, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨140, by decide⟩ i) (CT755Cell25.leafHi ⟨140, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4462 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨142, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨142, by decide⟩ i) (CT755Cell25.leafHi ⟨142, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨142, by decide⟩ i) (CT755Cell25.leafHi ⟨142, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4463 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨143, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨143, by decide⟩ i) (CT755Cell25.leafHi ⟨143, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨143, by decide⟩ i) (CT755Cell25.leafHi ⟨143, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4465 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨145, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨145, by decide⟩ i) (CT755Cell25.leafHi ⟨145, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨145, by decide⟩ i) (CT755Cell25.leafHi ⟨145, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4467 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨147, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨147, by decide⟩ i) (CT755Cell25.leafHi ⟨147, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨147, by decide⟩ i) (CT755Cell25.leafHi ⟨147, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4469 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨149, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨149, by decide⟩ i) (CT755Cell25.leafHi ⟨149, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨149, by decide⟩ i) (CT755Cell25.leafHi ⟨149, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4470 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨150, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨150, by decide⟩ i) (CT755Cell25.leafHi ⟨150, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨150, by decide⟩ i) (CT755Cell25.leafHi ⟨150, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4471 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨151, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨151, by decide⟩ i) (CT755Cell25.leafHi ⟨151, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨151, by decide⟩ i) (CT755Cell25.leafHi ⟨151, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4472 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨152, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨152, by decide⟩ i) (CT755Cell25.leafHi ⟨152, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨152, by decide⟩ i) (CT755Cell25.leafHi ⟨152, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4484 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨164, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨164, by decide⟩ i) (CT755Cell25.leafHi ⟨164, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨164, by decide⟩ i) (CT755Cell25.leafHi ⟨164, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4486 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨166, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨166, by decide⟩ i) (CT755Cell25.leafHi ⟨166, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨166, by decide⟩ i) (CT755Cell25.leafHi ⟨166, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4487 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨167, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨167, by decide⟩ i) (CT755Cell25.leafHi ⟨167, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨167, by decide⟩ i) (CT755Cell25.leafHi ⟨167, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4489 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨169, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨169, by decide⟩ i) (CT755Cell25.leafHi ⟨169, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨169, by decide⟩ i) (CT755Cell25.leafHi ⟨169, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4492 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨172, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨172, by decide⟩ i) (CT755Cell25.leafHi ⟨172, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨172, by decide⟩ i) (CT755Cell25.leafHi ⟨172, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4494 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨174, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨174, by decide⟩ i) (CT755Cell25.leafHi ⟨174, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨174, by decide⟩ i) (CT755Cell25.leafHi ⟨174, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4495 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨175, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨175, by decide⟩ i) (CT755Cell25.leafHi ⟨175, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨175, by decide⟩ i) (CT755Cell25.leafHi ⟨175, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4497 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨177, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨177, by decide⟩ i) (CT755Cell25.leafHi ⟨177, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨177, by decide⟩ i) (CT755Cell25.leafHi ⟨177, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4499 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨179, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨179, by decide⟩ i) (CT755Cell25.leafHi ⟨179, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨179, by decide⟩ i) (CT755Cell25.leafHi ⟨179, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4500 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨180, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨180, by decide⟩ i) (CT755Cell25.leafHi ⟨180, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨180, by decide⟩ i) (CT755Cell25.leafHi ⟨180, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4504 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨184, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨184, by decide⟩ i) (CT755Cell25.leafHi ⟨184, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨184, by decide⟩ i) (CT755Cell25.leafHi ⟨184, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4508 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨188, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨188, by decide⟩ i) (CT755Cell25.leafHi ⟨188, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨188, by decide⟩ i) (CT755Cell25.leafHi ⟨188, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4511 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨191, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨191, by decide⟩ i) (CT755Cell25.leafHi ⟨191, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨191, by decide⟩ i) (CT755Cell25.leafHi ⟨191, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4514 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨194, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨194, by decide⟩ i) (CT755Cell25.leafHi ⟨194, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨194, by decide⟩ i) (CT755Cell25.leafHi ⟨194, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4518 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨198, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨198, by decide⟩ i) (CT755Cell25.leafHi ⟨198, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨198, by decide⟩ i) (CT755Cell25.leafHi ⟨198, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4522 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨202, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨202, by decide⟩ i) (CT755Cell25.leafHi ⟨202, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨202, by decide⟩ i) (CT755Cell25.leafHi ⟨202, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4525 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨205, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨205, by decide⟩ i) (CT755Cell25.leafHi ⟨205, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨205, by decide⟩ i) (CT755Cell25.leafHi ⟨205, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4528 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨208, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨208, by decide⟩ i) (CT755Cell25.leafHi ⟨208, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨208, by decide⟩ i) (CT755Cell25.leafHi ⟨208, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4530 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨210, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨210, by decide⟩ i) (CT755Cell25.leafHi ⟨210, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨210, by decide⟩ i) (CT755Cell25.leafHi ⟨210, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4532 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨212, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨212, by decide⟩ i) (CT755Cell25.leafHi ⟨212, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨212, by decide⟩ i) (CT755Cell25.leafHi ⟨212, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4533 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨213, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨213, by decide⟩ i) (CT755Cell25.leafHi ⟨213, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨213, by decide⟩ i) (CT755Cell25.leafHi ⟨213, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4545 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨225, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨225, by decide⟩ i) (CT755Cell25.leafHi ⟨225, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨225, by decide⟩ i) (CT755Cell25.leafHi ⟨225, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4546 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨226, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨226, by decide⟩ i) (CT755Cell25.leafHi ⟨226, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨226, by decide⟩ i) (CT755Cell25.leafHi ⟨226, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4549 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨229, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨229, by decide⟩ i) (CT755Cell25.leafHi ⟨229, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨229, by decide⟩ i) (CT755Cell25.leafHi ⟨229, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4551 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨231, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨231, by decide⟩ i) (CT755Cell25.leafHi ⟨231, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨231, by decide⟩ i) (CT755Cell25.leafHi ⟨231, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4552 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨232, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨232, by decide⟩ i) (CT755Cell25.leafHi ⟨232, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨232, by decide⟩ i) (CT755Cell25.leafHi ⟨232, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4555 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨235, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨235, by decide⟩ i) (CT755Cell25.leafHi ⟨235, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨235, by decide⟩ i) (CT755Cell25.leafHi ⟨235, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4556 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨236, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨236, by decide⟩ i) (CT755Cell25.leafHi ⟨236, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨236, by decide⟩ i) (CT755Cell25.leafHi ⟨236, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4558 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨238, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨238, by decide⟩ i) (CT755Cell25.leafHi ⟨238, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨238, by decide⟩ i) (CT755Cell25.leafHi ⟨238, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4559 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨239, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨239, by decide⟩ i) (CT755Cell25.leafHi ⟨239, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨239, by decide⟩ i) (CT755Cell25.leafHi ⟨239, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4561 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨241, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨241, by decide⟩ i) (CT755Cell25.leafHi ⟨241, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨241, by decide⟩ i) (CT755Cell25.leafHi ⟨241, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4562 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨242, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨242, by decide⟩ i) (CT755Cell25.leafHi ⟨242, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨242, by decide⟩ i) (CT755Cell25.leafHi ⟨242, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4564 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨244, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨244, by decide⟩ i) (CT755Cell25.leafHi ⟨244, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨244, by decide⟩ i) (CT755Cell25.leafHi ⟨244, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4566 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨246, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨246, by decide⟩ i) (CT755Cell25.leafHi ⟨246, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨246, by decide⟩ i) (CT755Cell25.leafHi ⟨246, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4569 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨249, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨249, by decide⟩ i) (CT755Cell25.leafHi ⟨249, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨249, by decide⟩ i) (CT755Cell25.leafHi ⟨249, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4572 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨252, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨252, by decide⟩ i) (CT755Cell25.leafHi ⟨252, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨252, by decide⟩ i) (CT755Cell25.leafHi ⟨252, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4575 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨255, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨255, by decide⟩ i) (CT755Cell25.leafHi ⟨255, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨255, by decide⟩ i) (CT755Cell25.leafHi ⟨255, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4578 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨258, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨258, by decide⟩ i) (CT755Cell25.leafHi ⟨258, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨258, by decide⟩ i) (CT755Cell25.leafHi ⟨258, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4580 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨260, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨260, by decide⟩ i) (CT755Cell25.leafHi ⟨260, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨260, by decide⟩ i) (CT755Cell25.leafHi ⟨260, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4582 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨262, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨262, by decide⟩ i) (CT755Cell25.leafHi ⟨262, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨262, by decide⟩ i) (CT755Cell25.leafHi ⟨262, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4584 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨264, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨264, by decide⟩ i) (CT755Cell25.leafHi ⟨264, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨264, by decide⟩ i) (CT755Cell25.leafHi ⟨264, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4587 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨267, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨267, by decide⟩ i) (CT755Cell25.leafHi ⟨267, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨267, by decide⟩ i) (CT755Cell25.leafHi ⟨267, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4590 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨270, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨270, by decide⟩ i) (CT755Cell25.leafHi ⟨270, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨270, by decide⟩ i) (CT755Cell25.leafHi ⟨270, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4593 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨273, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨273, by decide⟩ i) (CT755Cell25.leafHi ⟨273, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨273, by decide⟩ i) (CT755Cell25.leafHi ⟨273, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4596 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨276, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨276, by decide⟩ i) (CT755Cell25.leafHi ⟨276, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨276, by decide⟩ i) (CT755Cell25.leafHi ⟨276, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4599 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨279, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨279, by decide⟩ i) (CT755Cell25.leafHi ⟨279, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨279, by decide⟩ i) (CT755Cell25.leafHi ⟨279, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4601 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨281, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨281, by decide⟩ i) (CT755Cell25.leafHi ⟨281, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨281, by decide⟩ i) (CT755Cell25.leafHi ⟨281, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4603 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨283, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨283, by decide⟩ i) (CT755Cell25.leafHi ⟨283, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨283, by decide⟩ i) (CT755Cell25.leafHi ⟨283, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4605 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨285, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨285, by decide⟩ i) (CT755Cell25.leafHi ⟨285, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨285, by decide⟩ i) (CT755Cell25.leafHi ⟨285, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4608 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨288, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨288, by decide⟩ i) (CT755Cell25.leafHi ⟨288, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨288, by decide⟩ i) (CT755Cell25.leafHi ⟨288, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4610 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨290, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨290, by decide⟩ i) (CT755Cell25.leafHi ⟨290, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨290, by decide⟩ i) (CT755Cell25.leafHi ⟨290, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4611 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨291, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨291, by decide⟩ i) (CT755Cell25.leafHi ⟨291, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨291, by decide⟩ i) (CT755Cell25.leafHi ⟨291, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4612 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨292, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨292, by decide⟩ i) (CT755Cell25.leafHi ⟨292, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨292, by decide⟩ i) (CT755Cell25.leafHi ⟨292, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4613 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨293, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨293, by decide⟩ i) (CT755Cell25.leafHi ⟨293, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨293, by decide⟩ i) (CT755Cell25.leafHi ⟨293, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4614 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨294, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨294, by decide⟩ i) (CT755Cell25.leafHi ⟨294, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨294, by decide⟩ i) (CT755Cell25.leafHi ⟨294, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4615 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨295, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨295, by decide⟩ i) (CT755Cell25.leafHi ⟨295, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨295, by decide⟩ i) (CT755Cell25.leafHi ⟨295, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4617 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨297, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨297, by decide⟩ i) (CT755Cell25.leafHi ⟨297, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨297, by decide⟩ i) (CT755Cell25.leafHi ⟨297, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_4618 (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨298, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell25.leafLo ⟨298, by decide⟩ i) (CT755Cell25.leafHi ⟨298, by decide⟩ i)) (fun i => halfQ (CT755Cell25.leafLo ⟨298, by decide⟩ i) (CT755Cell25.leafHi ⟨298, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- The cell leaves as one dispatch. -/
theorem all_leaves (j : Fin 299) : ∀ x : Fin 6 → ℝ,
    (CT755Cell25.leafB j).mem x → SB755.P x := by
  intro x hx
  fin_cases j
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4320.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4321 x hx) (P2LmainB84.L4321.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4322.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4323.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4324 x hx) (P2LmainB84.L4324.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4325.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4326.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4327 x hx) (P2LmainB84.L4327.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4328.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4329.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4330 x hx) (P2LmainB84.L4330.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4331.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4332 x hx) (P2LmainB84.L4332.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4333.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4334 x hx) (P2LmainB84.L4334.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4335.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4336 x hx) (P2LmainB84.L4336.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4337.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4338 x hx) (P2LmainB85.L4338.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4339.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4340 x hx) (P2LmainB85.L4340.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_4341 x hx) (P2LmainB85.L4341.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_4342 x hx) (P2LmainB85.L4342.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_4343 x hx) (P2LmainB85.L4343.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_4344 x hx) (P2LmainB85.L4344.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_4345 x hx) (P2LmainB85.L4345.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_4346 x hx) (P2LmainB85.L4346.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_4347 x hx) (P2LmainB85.L4347.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_4348 x hx) (P2LmainB85.L4348.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_4349 x hx) (P2LmainB85.L4349.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_4350 x hx) (P2LmainB85.L4350.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_4351 x hx) (P2LmainB85.L4351.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_4352 x hx) (P2LmainB85.L4352.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_4353 x hx) (P2LmainB85.L4353.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4354.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_s56 (by have h := P2Ls56B3.L4355.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4356 x hx) (P2LmainB85.L4356.target_pos x hx)
  · exact disj_s56 (by have h := P2Ls56B3.L4357.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_s56 (by have h := P2Ls56B3.L4358.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4359.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4360 x hx) (P2LmainB85.L4360.target_pos x hx)
  · exact disj_s56 (by have h := P2Ls56B3.L4361.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_s56 (by have h := P2Ls56B3.L4362.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4363 x hx) (P2LmainB85.L4363.target_pos x hx)
  · exact disj_s56 (by have h := P2Ls56B3.L4364.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4365 x hx) (P2LmainB85.L4365.target_pos x hx)
  · exact disj_s56 (by have h := P2Ls56B3.L4366.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4367 x hx) (P2LmainB85.L4367.target_pos x hx)
  · exact disj_s56 (by have h := P2Ls56B3.L4368.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_s56 (by have h := P2Ls56B3.L4369.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4370.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4371 x hx) (P2LmainB85.L4371.target_pos x hx)
  · exact disj_s56 (by have h := P2Ls56B3.L4372.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4373 x hx) (P2LmainB85.L4373.target_pos x hx)
  · exact disj_s56 (by have h := P2Ls56B3.L4374.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4375 x hx) (P2LmainB85.L4375.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_4376 x hx) (P2LmainB85.L4376.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_4377 x hx) (P2LmainB85.L4377.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4378.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4379 x hx) (P2LmainB86.L4379.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4380.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4381.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4382 x hx) (P2LmainB86.L4382.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4383.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4384.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4385 x hx) (P2LmainB86.L4385.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4386.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4387.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4388 x hx) (P2LmainB86.L4388.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4389.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4390 x hx) (P2LmainB86.L4390.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4391.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4392.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4393 x hx) (P2LmainB86.L4393.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4394.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4395.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4396 x hx) (P2LmainB86.L4396.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4397.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4398.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4399 x hx) (P2LmainB86.L4399.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4400.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4401 x hx) (P2LmainB86.L4401.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_4402 x hx) (P2LmainB86.L4402.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_4403 x hx) (P2LmainB86.L4403.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B9.L4404.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4405 x hx) (P2LmainB86.L4405.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_4406 x hx) (P2LmainB86.L4406.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_4407 x hx) (P2LmainB86.L4407.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_4408 x hx) (P2LmainB86.L4408.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B9.L4409.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4410 x hx) (P2LmainB86.L4410.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B9.L4411.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4412 x hx) (P2LmainB86.L4412.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_4413 x hx) (P2LmainB86.L4413.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_4414 x hx) (P2LmainB86.L4414.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_4415 x hx) (P2LmainB86.L4415.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_4416 x hx) (P2LmainB86.L4416.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_4417 x hx) (P2LmainB86.L4417.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_4418 x hx) (P2LmainB86.L4418.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_4419 x hx) (P2LmainB86.L4419.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_4420 x hx) (P2LmainB86.L4420.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_4421 x hx) (P2LmainB87.L4421.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_4422 x hx) (P2LmainB87.L4422.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_4423 x hx) (P2LmainB87.L4423.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_4424 x hx) (P2LmainB87.L4424.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_4425 x hx) (P2LmainB87.L4425.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_4426 x hx) (P2LmainB87.L4426.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_4427 x hx) (P2LmainB87.L4427.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_4428 x hx) (P2LmainB87.L4428.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_4429 x hx) (P2LmainB87.L4429.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4430.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4431.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4432 x hx) (P2LmainB87.L4432.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4433.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4434.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4435 x hx) (P2LmainB87.L4435.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4436.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4437.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4438 x hx) (P2LmainB87.L4438.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4439.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4440.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4441 x hx) (P2LmainB87.L4441.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4442.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4443 x hx) (P2LmainB87.L4443.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_4444 x hx) (P2LmainB87.L4444.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4445.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4446 x hx) (P2LmainB87.L4446.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4447.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4448 x hx) (P2LmainB87.L4448.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4449.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4450.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4451 x hx) (P2LmainB87.L4451.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4452.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4453.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4454 x hx) (P2LmainB87.L4454.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4455.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4456.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4457 x hx) (P2LmainB87.L4457.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4458.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4459.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4460 x hx) (P2LmainB87.L4460.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4461.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4462 x hx) (P2LmainB87.L4462.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_4463 x hx) (P2LmainB87.L4463.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4464.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4465 x hx) (P2LmainB87.L4465.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4466.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4467 x hx) (P2LmainB87.L4467.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4468.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4469 x hx) (P2LmainB88.L4469.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_4470 x hx) (P2LmainB88.L4470.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_4471 x hx) (P2LmainB88.L4471.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_4472 x hx) (P2LmainB88.L4472.target_pos x hx)
  · exact disj_s45 (by have h := P2Ls45B2.L4473.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4474.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_s45 (by have h := P2Ls45B2.L4475.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4476.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_s45 (by have h := P2Ls45B2.L4477.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_s45 (by have h := P2Ls45B2.L4478.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4479.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_s45 (by have h := P2Ls45B2.L4480.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4481.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_s45 (by have h := P2Ls45B2.L4482.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_s45 (by have h := P2Ls45B2.L4483.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4484 x hx) (P2LmainB88.L4484.target_pos x hx)
  · exact disj_s45 (by have h := P2Ls45B2.L4485.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4486 x hx) (P2LmainB88.L4486.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_4487 x hx) (P2LmainB88.L4487.target_pos x hx)
  · exact disj_s45 (by have h := P2Ls45B2.L4488.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4489 x hx) (P2LmainB88.L4489.target_pos x hx)
  · exact disj_s45 (by have h := P2Ls45B2.L4490.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_s45 (by have h := P2Ls45B2.L4491.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4492 x hx) (P2LmainB88.L4492.target_pos x hx)
  · exact disj_s45 (by have h := P2Ls45B2.L4493.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4494 x hx) (P2LmainB88.L4494.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_4495 x hx) (P2LmainB88.L4495.target_pos x hx)
  · exact disj_s45 (by have h := P2Ls45B2.L4496.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4497 x hx) (P2LmainB88.L4497.target_pos x hx)
  · exact disj_s45 (by have h := P2Ls45B2.L4498.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4499 x hx) (P2LmainB88.L4499.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_4500 x hx) (P2LmainB88.L4500.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4501.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_s56 (by have h := P2Ls56B3.L4502.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4503.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4504 x hx) (P2LmainB88.L4504.target_pos x hx)
  · exact disj_s56 (by have h := P2Ls56B3.L4505.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_s56 (by have h := P2Ls56B3.L4506.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4507.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4508 x hx) (P2LmainB88.L4508.target_pos x hx)
  · exact disj_s56 (by have h := P2Ls56B3.L4509.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_s56 (by have h := P2Ls56B3.L4510.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4511 x hx) (P2LmainB88.L4511.target_pos x hx)
  · exact disj_s56 (by have h := P2Ls56B3.L4512.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_s56 (by have h := P2Ls56B3.L4513.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4514 x hx) (P2LmainB88.L4514.target_pos x hx)
  · exact disj_s56 (by have h := P2Ls56B3.L4515.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_s56 (by have h := P2Ls56B3.L4516.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4517.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4518 x hx) (P2LmainB88.L4518.target_pos x hx)
  · exact disj_s56 (by have h := P2Ls56B3.L4519.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_s56 (by have h := P2Ls56B3.L4520.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4521.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4522 x hx) (P2LmainB88.L4522.target_pos x hx)
  · exact disj_s56 (by have h := P2Ls56B3.L4523.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_s56 (by have h := P2Ls56B3.L4524.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4525 x hx) (P2LmainB88.L4525.target_pos x hx)
  · exact disj_s56 (by have h := P2Ls56B3.L4526.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_s56 (by have h := P2Ls56B3.L4527.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4528 x hx) (P2LmainB88.L4528.target_pos x hx)
  · exact disj_s56 (by have h := P2Ls56B3.L4529.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4530 x hx) (P2LmainB88.L4530.target_pos x hx)
  · exact disj_s56 (by have h := P2Ls56B3.L4531.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4532 x hx) (P2LmainB88.L4532.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_4533 x hx) (P2LmainB88.L4533.target_pos x hx)
  · exact disj_s45 (by have h := P2Ls45B2.L4534.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4535.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_s45 (by have h := P2Ls45B2.L4536.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4537.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_s45 (by have h := P2Ls45B2.L4538.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_s45 (by have h := P2Ls45B2.L4539.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4540.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_s45 (by have h := P2Ls45B2.L4541.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4542.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_s45 (by have h := P2Ls45B2.L4543.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_s45 (by have h := P2Ls45B2.L4544.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4545 x hx) (P2LmainB89.L4545.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_4546 x hx) (P2LmainB89.L4546.target_pos x hx)
  · exact disj_s45 (by have h := P2Ls45B2.L4547.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B9.L4548.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4549 x hx) (P2LmainB89.L4549.target_pos x hx)
  · exact disj_s45 (by have h := P2Ls45B2.L4550.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4551 x hx) (P2LmainB89.L4551.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_4552 x hx) (P2LmainB89.L4552.target_pos x hx)
  · exact disj_s45 (by have h := P2Ls45B2.L4553.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_s45 (by have h := P2Ls45B2.L4554.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4555 x hx) (P2LmainB89.L4555.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_4556 x hx) (P2LmainB89.L4556.target_pos x hx)
  · exact disj_s45 (by have h := P2Ls45B2.L4557.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4558 x hx) (P2LmainB89.L4558.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_4559 x hx) (P2LmainB89.L4559.target_pos x hx)
  · exact disj_s45 (by have h := P2Ls45B2.L4560.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4561 x hx) (P2LmainB89.L4561.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_4562 x hx) (P2LmainB89.L4562.target_pos x hx)
  · exact disj_s45 (by have h := P2Ls45B2.L4563.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4564 x hx) (P2LmainB89.L4564.target_pos x hx)
  · exact disj_s45 (by have h := P2Ls45B2.L4565.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4566 x hx) (P2LmainB89.L4566.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4567.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4568.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4569 x hx) (P2LmainB89.L4569.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4570.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4571.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4572 x hx) (P2LmainB89.L4572.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4573.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4574.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4575 x hx) (P2LmainB89.L4575.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4576.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4577.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4578 x hx) (P2LmainB89.L4578.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4579.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4580 x hx) (P2LmainB89.L4580.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4581.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4582 x hx) (P2LmainB89.L4582.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4583.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4584 x hx) (P2LmainB89.L4584.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4585.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4586.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4587 x hx) (P2LmainB89.L4587.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4588.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4589.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4590 x hx) (P2LmainB89.L4590.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4591.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4592.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4593 x hx) (P2LmainB89.L4593.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4594.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4595.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4596 x hx) (P2LmainB89.L4596.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4597.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B3.L4598.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4599 x hx) (P2LmainB89.L4599.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B4.L4600.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4601 x hx) (P2LmainB90.L4601.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B4.L4602.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4603 x hx) (P2LmainB90.L4603.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B4.L4604.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4605 x hx) (P2LmainB90.L4605.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B4.L4606.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B4.L4607.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4608 x hx) (P2LmainB90.L4608.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B4.L4609.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4610 x hx) (P2LmainB90.L4610.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_4611 x hx) (P2LmainB90.L4611.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_4612 x hx) (P2LmainB90.L4612.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_4613 x hx) (P2LmainB90.L4613.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_4614 x hx) (P2LmainB90.L4614.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_4615 x hx) (P2LmainB90.L4615.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B4.L4616.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_4617 x hx) (P2LmainB90.L4617.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_4618 x hx) (P2LmainB90.L4618.target_pos x hx)

/-- **Cell cover**: the whole cell box satisfies the cover predicate. -/
theorem cell_cover (x : Fin 6 → ℝ) (hx : (SB755.cellBox 25).mem x) :
    SB755.P x :=
  CT755Cell25.coverTree_covers (fun j => all_leaves j) x hx

end

#print axioms cell_cover

end RT755Cell25
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
