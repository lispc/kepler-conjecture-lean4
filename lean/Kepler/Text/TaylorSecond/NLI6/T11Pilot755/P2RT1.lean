/-
P2RT1 — lane `t11-222-srccompact-w1` (2026-12-07).

Cell 1: 169 leaves (main:51, c234:32, c126:24, c135:41, s45:21).
Per-leaf disjunct dispatch + the cell cover through `CT755Cell1.coverTree`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.DeltaXTaylor
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Disj
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc126B0
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc135B0
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc234B0
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB3
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB4
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB5
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Ls45B0

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot755
namespace RT755Cell1

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero toQ_lt toQ_dZero)

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section

/-- Every cell leaf box has a strictly positive lower corner. -/
theorem leafLo_pos (j : Fin 169) (i : Fin 6) :
    (0 : ℚ) < ((CT755Cell1.leafLo j i).toQ) := by
  have h : (dZero.lt (CT755Cell1.leafLo j i)) = true := by
    revert j i
    decide +kernel
  have h2 := (toQ_lt dZero (CT755Cell1.leafLo j i)).mp h
  rwa [toQ_dZero] at h2

/-- `0 < x i` on any cell leaf box. -/
theorem leaf_hpos {j : Fin 169} {x : Fin 6 → ℝ}
    (hx : (CT755Cell1.leafB j).mem x) : ∀ i, 0 < x i :=
  fun i => lt_of_lt_of_le
    (show (0 : ℝ) < ((CT755Cell1.leafLo j i).toQ : ℝ) by
      exact_mod_cast leafLo_pos j i)
    (hx i).1

/-- `0 ≤ x i` on any cell leaf box. -/
theorem leaf_hnonneg {j : Fin 169} {x : Fin 6 → ℝ}
    (hx : (CT755Cell1.leafB j).mem x) : ∀ i, 0 ≤ x i :=
  fun i => le_of_lt (leaf_hpos hx i)

theorem dxp_416 (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨30, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell1.leafLo ⟨30, by decide⟩ i) (CT755Cell1.leafHi ⟨30, by decide⟩ i)) (fun i => halfQ (CT755Cell1.leafLo ⟨30, by decide⟩ i) (CT755Cell1.leafHi ⟨30, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_418 (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨32, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell1.leafLo ⟨32, by decide⟩ i) (CT755Cell1.leafHi ⟨32, by decide⟩ i)) (fun i => halfQ (CT755Cell1.leafLo ⟨32, by decide⟩ i) (CT755Cell1.leafHi ⟨32, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_422 (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨36, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell1.leafLo ⟨36, by decide⟩ i) (CT755Cell1.leafHi ⟨36, by decide⟩ i)) (fun i => halfQ (CT755Cell1.leafLo ⟨36, by decide⟩ i) (CT755Cell1.leafHi ⟨36, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_424 (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨38, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell1.leafLo ⟨38, by decide⟩ i) (CT755Cell1.leafHi ⟨38, by decide⟩ i)) (fun i => halfQ (CT755Cell1.leafLo ⟨38, by decide⟩ i) (CT755Cell1.leafHi ⟨38, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_425 (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨39, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell1.leafLo ⟨39, by decide⟩ i) (CT755Cell1.leafHi ⟨39, by decide⟩ i)) (fun i => halfQ (CT755Cell1.leafLo ⟨39, by decide⟩ i) (CT755Cell1.leafHi ⟨39, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_426 (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨40, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell1.leafLo ⟨40, by decide⟩ i) (CT755Cell1.leafHi ⟨40, by decide⟩ i)) (fun i => halfQ (CT755Cell1.leafLo ⟨40, by decide⟩ i) (CT755Cell1.leafHi ⟨40, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_437 (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨51, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell1.leafLo ⟨51, by decide⟩ i) (CT755Cell1.leafHi ⟨51, by decide⟩ i)) (fun i => halfQ (CT755Cell1.leafLo ⟨51, by decide⟩ i) (CT755Cell1.leafHi ⟨51, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_439 (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨53, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell1.leafLo ⟨53, by decide⟩ i) (CT755Cell1.leafHi ⟨53, by decide⟩ i)) (fun i => halfQ (CT755Cell1.leafLo ⟨53, by decide⟩ i) (CT755Cell1.leafHi ⟨53, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_452 (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨66, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell1.leafLo ⟨66, by decide⟩ i) (CT755Cell1.leafHi ⟨66, by decide⟩ i)) (fun i => halfQ (CT755Cell1.leafLo ⟨66, by decide⟩ i) (CT755Cell1.leafHi ⟨66, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_453 (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨67, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell1.leafLo ⟨67, by decide⟩ i) (CT755Cell1.leafHi ⟨67, by decide⟩ i)) (fun i => halfQ (CT755Cell1.leafLo ⟨67, by decide⟩ i) (CT755Cell1.leafHi ⟨67, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_456 (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨70, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell1.leafLo ⟨70, by decide⟩ i) (CT755Cell1.leafHi ⟨70, by decide⟩ i)) (fun i => halfQ (CT755Cell1.leafLo ⟨70, by decide⟩ i) (CT755Cell1.leafHi ⟨70, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_459 (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨73, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell1.leafLo ⟨73, by decide⟩ i) (CT755Cell1.leafHi ⟨73, by decide⟩ i)) (fun i => halfQ (CT755Cell1.leafLo ⟨73, by decide⟩ i) (CT755Cell1.leafHi ⟨73, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_461 (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨75, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell1.leafLo ⟨75, by decide⟩ i) (CT755Cell1.leafHi ⟨75, by decide⟩ i)) (fun i => halfQ (CT755Cell1.leafLo ⟨75, by decide⟩ i) (CT755Cell1.leafHi ⟨75, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_462 (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨76, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell1.leafLo ⟨76, by decide⟩ i) (CT755Cell1.leafHi ⟨76, by decide⟩ i)) (fun i => halfQ (CT755Cell1.leafLo ⟨76, by decide⟩ i) (CT755Cell1.leafHi ⟨76, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_463 (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨77, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell1.leafLo ⟨77, by decide⟩ i) (CT755Cell1.leafHi ⟨77, by decide⟩ i)) (fun i => halfQ (CT755Cell1.leafLo ⟨77, by decide⟩ i) (CT755Cell1.leafHi ⟨77, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_466 (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨80, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell1.leafLo ⟨80, by decide⟩ i) (CT755Cell1.leafHi ⟨80, by decide⟩ i)) (fun i => halfQ (CT755Cell1.leafLo ⟨80, by decide⟩ i) (CT755Cell1.leafHi ⟨80, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_469 (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨83, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell1.leafLo ⟨83, by decide⟩ i) (CT755Cell1.leafHi ⟨83, by decide⟩ i)) (fun i => halfQ (CT755Cell1.leafLo ⟨83, by decide⟩ i) (CT755Cell1.leafHi ⟨83, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_472 (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨86, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell1.leafLo ⟨86, by decide⟩ i) (CT755Cell1.leafHi ⟨86, by decide⟩ i)) (fun i => halfQ (CT755Cell1.leafLo ⟨86, by decide⟩ i) (CT755Cell1.leafHi ⟨86, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_474 (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨88, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell1.leafLo ⟨88, by decide⟩ i) (CT755Cell1.leafHi ⟨88, by decide⟩ i)) (fun i => halfQ (CT755Cell1.leafLo ⟨88, by decide⟩ i) (CT755Cell1.leafHi ⟨88, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_476 (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨90, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell1.leafLo ⟨90, by decide⟩ i) (CT755Cell1.leafHi ⟨90, by decide⟩ i)) (fun i => halfQ (CT755Cell1.leafLo ⟨90, by decide⟩ i) (CT755Cell1.leafHi ⟨90, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_487 (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨101, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell1.leafLo ⟨101, by decide⟩ i) (CT755Cell1.leafHi ⟨101, by decide⟩ i)) (fun i => halfQ (CT755Cell1.leafLo ⟨101, by decide⟩ i) (CT755Cell1.leafHi ⟨101, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_490 (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨104, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell1.leafLo ⟨104, by decide⟩ i) (CT755Cell1.leafHi ⟨104, by decide⟩ i)) (fun i => halfQ (CT755Cell1.leafLo ⟨104, by decide⟩ i) (CT755Cell1.leafHi ⟨104, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_494 (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨108, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell1.leafLo ⟨108, by decide⟩ i) (CT755Cell1.leafHi ⟨108, by decide⟩ i)) (fun i => halfQ (CT755Cell1.leafLo ⟨108, by decide⟩ i) (CT755Cell1.leafHi ⟨108, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_495 (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨109, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell1.leafLo ⟨109, by decide⟩ i) (CT755Cell1.leafHi ⟨109, by decide⟩ i)) (fun i => halfQ (CT755Cell1.leafLo ⟨109, by decide⟩ i) (CT755Cell1.leafHi ⟨109, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_497 (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨111, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell1.leafLo ⟨111, by decide⟩ i) (CT755Cell1.leafHi ⟨111, by decide⟩ i)) (fun i => halfQ (CT755Cell1.leafLo ⟨111, by decide⟩ i) (CT755Cell1.leafHi ⟨111, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_498 (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨112, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell1.leafLo ⟨112, by decide⟩ i) (CT755Cell1.leafHi ⟨112, by decide⟩ i)) (fun i => halfQ (CT755Cell1.leafLo ⟨112, by decide⟩ i) (CT755Cell1.leafHi ⟨112, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_499 (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨113, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell1.leafLo ⟨113, by decide⟩ i) (CT755Cell1.leafHi ⟨113, by decide⟩ i)) (fun i => halfQ (CT755Cell1.leafLo ⟨113, by decide⟩ i) (CT755Cell1.leafHi ⟨113, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_500 (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨114, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell1.leafLo ⟨114, by decide⟩ i) (CT755Cell1.leafHi ⟨114, by decide⟩ i)) (fun i => halfQ (CT755Cell1.leafLo ⟨114, by decide⟩ i) (CT755Cell1.leafHi ⟨114, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_502 (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨116, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell1.leafLo ⟨116, by decide⟩ i) (CT755Cell1.leafHi ⟨116, by decide⟩ i)) (fun i => halfQ (CT755Cell1.leafLo ⟨116, by decide⟩ i) (CT755Cell1.leafHi ⟨116, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_512 (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨126, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell1.leafLo ⟨126, by decide⟩ i) (CT755Cell1.leafHi ⟨126, by decide⟩ i)) (fun i => halfQ (CT755Cell1.leafLo ⟨126, by decide⟩ i) (CT755Cell1.leafHi ⟨126, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_513 (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨127, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell1.leafLo ⟨127, by decide⟩ i) (CT755Cell1.leafHi ⟨127, by decide⟩ i)) (fun i => halfQ (CT755Cell1.leafLo ⟨127, by decide⟩ i) (CT755Cell1.leafHi ⟨127, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_514 (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨128, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell1.leafLo ⟨128, by decide⟩ i) (CT755Cell1.leafHi ⟨128, by decide⟩ i)) (fun i => halfQ (CT755Cell1.leafLo ⟨128, by decide⟩ i) (CT755Cell1.leafHi ⟨128, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_515 (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨129, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell1.leafLo ⟨129, by decide⟩ i) (CT755Cell1.leafHi ⟨129, by decide⟩ i)) (fun i => halfQ (CT755Cell1.leafLo ⟨129, by decide⟩ i) (CT755Cell1.leafHi ⟨129, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_516 (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨130, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell1.leafLo ⟨130, by decide⟩ i) (CT755Cell1.leafHi ⟨130, by decide⟩ i)) (fun i => halfQ (CT755Cell1.leafLo ⟨130, by decide⟩ i) (CT755Cell1.leafHi ⟨130, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_517 (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨131, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell1.leafLo ⟨131, by decide⟩ i) (CT755Cell1.leafHi ⟨131, by decide⟩ i)) (fun i => halfQ (CT755Cell1.leafLo ⟨131, by decide⟩ i) (CT755Cell1.leafHi ⟨131, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_518 (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨132, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell1.leafLo ⟨132, by decide⟩ i) (CT755Cell1.leafHi ⟨132, by decide⟩ i)) (fun i => halfQ (CT755Cell1.leafLo ⟨132, by decide⟩ i) (CT755Cell1.leafHi ⟨132, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_520 (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨134, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell1.leafLo ⟨134, by decide⟩ i) (CT755Cell1.leafHi ⟨134, by decide⟩ i)) (fun i => halfQ (CT755Cell1.leafLo ⟨134, by decide⟩ i) (CT755Cell1.leafHi ⟨134, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_522 (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨136, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell1.leafLo ⟨136, by decide⟩ i) (CT755Cell1.leafHi ⟨136, by decide⟩ i)) (fun i => halfQ (CT755Cell1.leafLo ⟨136, by decide⟩ i) (CT755Cell1.leafHi ⟨136, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_523 (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨137, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell1.leafLo ⟨137, by decide⟩ i) (CT755Cell1.leafHi ⟨137, by decide⟩ i)) (fun i => halfQ (CT755Cell1.leafLo ⟨137, by decide⟩ i) (CT755Cell1.leafHi ⟨137, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_524 (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨138, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell1.leafLo ⟨138, by decide⟩ i) (CT755Cell1.leafHi ⟨138, by decide⟩ i)) (fun i => halfQ (CT755Cell1.leafLo ⟨138, by decide⟩ i) (CT755Cell1.leafHi ⟨138, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_525 (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨139, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell1.leafLo ⟨139, by decide⟩ i) (CT755Cell1.leafHi ⟨139, by decide⟩ i)) (fun i => halfQ (CT755Cell1.leafLo ⟨139, by decide⟩ i) (CT755Cell1.leafHi ⟨139, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_527 (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨141, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell1.leafLo ⟨141, by decide⟩ i) (CT755Cell1.leafHi ⟨141, by decide⟩ i)) (fun i => halfQ (CT755Cell1.leafLo ⟨141, by decide⟩ i) (CT755Cell1.leafHi ⟨141, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_528 (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨142, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell1.leafLo ⟨142, by decide⟩ i) (CT755Cell1.leafHi ⟨142, by decide⟩ i)) (fun i => halfQ (CT755Cell1.leafLo ⟨142, by decide⟩ i) (CT755Cell1.leafHi ⟨142, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_529 (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨143, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell1.leafLo ⟨143, by decide⟩ i) (CT755Cell1.leafHi ⟨143, by decide⟩ i)) (fun i => halfQ (CT755Cell1.leafLo ⟨143, by decide⟩ i) (CT755Cell1.leafHi ⟨143, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_531 (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨145, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell1.leafLo ⟨145, by decide⟩ i) (CT755Cell1.leafHi ⟨145, by decide⟩ i)) (fun i => halfQ (CT755Cell1.leafLo ⟨145, by decide⟩ i) (CT755Cell1.leafHi ⟨145, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_532 (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨146, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell1.leafLo ⟨146, by decide⟩ i) (CT755Cell1.leafHi ⟨146, by decide⟩ i)) (fun i => halfQ (CT755Cell1.leafLo ⟨146, by decide⟩ i) (CT755Cell1.leafHi ⟨146, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_534 (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨148, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell1.leafLo ⟨148, by decide⟩ i) (CT755Cell1.leafHi ⟨148, by decide⟩ i)) (fun i => halfQ (CT755Cell1.leafLo ⟨148, by decide⟩ i) (CT755Cell1.leafHi ⟨148, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_536 (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨150, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell1.leafLo ⟨150, by decide⟩ i) (CT755Cell1.leafHi ⟨150, by decide⟩ i)) (fun i => halfQ (CT755Cell1.leafLo ⟨150, by decide⟩ i) (CT755Cell1.leafHi ⟨150, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_538 (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨152, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell1.leafLo ⟨152, by decide⟩ i) (CT755Cell1.leafHi ⟨152, by decide⟩ i)) (fun i => halfQ (CT755Cell1.leafLo ⟨152, by decide⟩ i) (CT755Cell1.leafHi ⟨152, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_539 (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨153, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell1.leafLo ⟨153, by decide⟩ i) (CT755Cell1.leafHi ⟨153, by decide⟩ i)) (fun i => halfQ (CT755Cell1.leafLo ⟨153, by decide⟩ i) (CT755Cell1.leafHi ⟨153, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_540 (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨154, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell1.leafLo ⟨154, by decide⟩ i) (CT755Cell1.leafHi ⟨154, by decide⟩ i)) (fun i => halfQ (CT755Cell1.leafLo ⟨154, by decide⟩ i) (CT755Cell1.leafHi ⟨154, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- The cell leaves as one dispatch. -/
theorem all_leaves (j : Fin 169) : ∀ x : Fin 6 → ℝ,
    (CT755Cell1.leafB j).mem x → SB755.P x := by
  intro x hx
  fin_cases j
  · exact disj_s45 (by have h := P2Ls45B0.L386.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_s45 (by have h := P2Ls45B0.L387.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B0.L388.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B0.L389.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B0.L390.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B0.L391.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_s45 (by have h := P2Ls45B0.L392.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B0.L393.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B0.L394.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B0.L395.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B0.L396.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B0.L397.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B0.L398.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B0.L399.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B0.L400.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B0.L401.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B0.L402.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B0.L403.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B0.L404.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B0.L405.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_s45 (by have h := P2Ls45B0.L406.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B0.L407.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B0.L408.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B0.L409.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B0.L410.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B0.L411.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B0.L412.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_s45 (by have h := P2Ls45B0.L413.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B0.L414.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B0.L415.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_416 x hx) (P2LmainB3.L416.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B0.L417.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_418 x hx) (P2LmainB3.L418.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B0.L419.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_s45 (by have h := P2Ls45B0.L420.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B0.L421.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_422 x hx) (P2LmainB3.L422.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B0.L423.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_424 x hx) (P2LmainB3.L424.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_425 x hx) (P2LmainB4.L425.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_426 x hx) (P2LmainB4.L426.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B0.L427.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B0.L428.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B0.L429.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B0.L430.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_s45 (by have h := P2Ls45B0.L431.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B0.L432.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B0.L433.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_s45 (by have h := P2Ls45B0.L434.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B0.L435.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_s45 (by have h := P2Ls45B0.L436.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_437 x hx) (P2LmainB4.L437.target_pos x hx)
  · exact disj_s45 (by have h := P2Ls45B0.L438.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_439 x hx) (P2LmainB4.L439.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B0.L440.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B0.L441.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_s45 (by have h := P2Ls45B0.L442.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B0.L443.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B0.L444.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B0.L445.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B0.L446.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B0.L447.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B0.L448.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B0.L449.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_s45 (by have h := P2Ls45B0.L450.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B0.L451.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_452 x hx) (P2LmainB4.L452.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_453 x hx) (P2LmainB4.L453.target_pos x hx)
  · exact disj_s45 (by have h := P2Ls45B0.L454.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B0.L455.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_456 x hx) (P2LmainB4.L456.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B0.L457.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B0.L458.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_459 x hx) (P2LmainB4.L459.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B0.L460.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_461 x hx) (P2LmainB4.L461.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_462 x hx) (P2LmainB4.L462.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_463 x hx) (P2LmainB4.L463.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B0.L464.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B0.L465.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_466 x hx) (P2LmainB4.L466.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B0.L467.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B0.L468.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_469 x hx) (P2LmainB4.L469.target_pos x hx)
  · exact disj_s45 (by have h := P2Ls45B0.L470.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B0.L471.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_472 x hx) (P2LmainB4.L472.target_pos x hx)
  · exact disj_s45 (by have h := P2Ls45B0.L473.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_474 x hx) (P2LmainB4.L474.target_pos x hx)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B0.L475.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_476 x hx) (P2LmainB4.L476.target_pos x hx)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B0.L477.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B0.L478.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B0.L479.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B0.L480.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B0.L481.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B0.L482.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B0.L483.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B0.L484.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_s45 (by have h := P2Ls45B0.L485.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B0.L486.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_487 x hx) (P2LmainB4.L487.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B0.L488.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_s45 (by have h := P2Ls45B0.L489.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_490 x hx) (P2LmainB4.L490.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B0.L491.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B0.L492.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B0.L493.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_494 x hx) (P2LmainB4.L494.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_495 x hx) (P2LmainB4.L495.target_pos x hx)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B0.L496.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_497 x hx) (P2LmainB4.L497.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_498 x hx) (P2LmainB4.L498.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_499 x hx) (P2LmainB4.L499.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_500 x hx) (P2LmainB4.L500.target_pos x hx)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B0.L501.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_502 x hx) (P2LmainB4.L502.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B0.L503.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B0.L504.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B0.L505.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B0.L506.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B0.L507.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B0.L508.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B0.L509.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B0.L510.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_s45 (by have h := P2Ls45B0.L511.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_512 x hx) (P2LmainB5.L512.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_513 x hx) (P2LmainB5.L513.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_514 x hx) (P2LmainB5.L514.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_515 x hx) (P2LmainB5.L515.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_516 x hx) (P2LmainB5.L516.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_517 x hx) (P2LmainB5.L517.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_518 x hx) (P2LmainB5.L518.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B0.L519.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_520 x hx) (P2LmainB5.L520.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B0.L521.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_522 x hx) (P2LmainB5.L522.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_523 x hx) (P2LmainB5.L523.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_524 x hx) (P2LmainB5.L524.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_525 x hx) (P2LmainB5.L525.target_pos x hx)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B0.L526.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_527 x hx) (P2LmainB5.L527.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_528 x hx) (P2LmainB5.L528.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_529 x hx) (P2LmainB5.L529.target_pos x hx)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B0.L530.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_531 x hx) (P2LmainB5.L531.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_532 x hx) (P2LmainB5.L532.target_pos x hx)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B0.L533.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_534 x hx) (P2LmainB5.L534.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B0.L535.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_536 x hx) (P2LmainB5.L536.target_pos x hx)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B0.L537.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_538 x hx) (P2LmainB5.L538.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_539 x hx) (P2LmainB5.L539.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_540 x hx) (P2LmainB5.L540.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B0.L541.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B0.L542.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_s45 (by have h := P2Ls45B0.L543.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B0.L544.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B0.L545.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B0.L546.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B0.L547.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B0.L548.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_s45 (by have h := P2Ls45B0.L549.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B0.L550.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B0.L551.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B0.L552.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B0.L553.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_s45 (by have h := P2Ls45B0.L554.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)

/-- **Cell cover**: the whole cell box satisfies the cover predicate. -/
theorem cell_cover (x : Fin 6 → ℝ) (hx : (SB755.cellBox 1).mem x) :
    SB755.P x :=
  CT755Cell1.coverTree_covers (fun j => all_leaves j) x hx

end

#print axioms cell_cover

end RT755Cell1
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
