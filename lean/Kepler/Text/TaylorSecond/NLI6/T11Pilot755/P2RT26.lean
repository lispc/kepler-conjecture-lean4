/-
P2RT26 — lane `t11-222-land-w1` (2026-12-06).

Cell 26: 442 leaves (main:175, c234:47, c126:98, c135:61, s45:28, s56:33).
Per-leaf disjunct dispatch + the cell cover through `CT755Cell26.coverTree`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.DeltaXTaylor
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Disj
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc126B4
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc126B5
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc135B10
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc135B9
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc234B1
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc234B2
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB90
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB91
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB92
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB93
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB94
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB95
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB96
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB97
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Ls45B2
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Ls56B3

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot755
namespace RT755Cell26

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero toQ_lt toQ_dZero)

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section

/-- Every cell leaf box has a strictly positive lower corner. -/
theorem leafLo_pos (j : Fin 442) (i : Fin 6) :
    (0 : ℚ) < ((CT755Cell26.leafLo j i).toQ) := by
  have h : (dZero.lt (CT755Cell26.leafLo j i)) = true := by
    revert j i
    decide +kernel
  have h2 := (toQ_lt dZero (CT755Cell26.leafLo j i)).mp h
  rwa [toQ_dZero] at h2

/-- Leaf 4621 (main, cell 26 pos 2): `deltaX > 0` on the leaf box. -/
theorem dxp_4621 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨2, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨2, by decide⟩ i)
      (CT755Cell26.leafHi ⟨2, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨2, by decide⟩ i)
      (CT755Cell26.leafHi ⟨2, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4627 (main, cell 26 pos 8): `deltaX > 0` on the leaf box. -/
theorem dxp_4627 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨8, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨8, by decide⟩ i)
      (CT755Cell26.leafHi ⟨8, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨8, by decide⟩ i)
      (CT755Cell26.leafHi ⟨8, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4631 (main, cell 26 pos 12): `deltaX > 0` on the leaf box. -/
theorem dxp_4631 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨12, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨12, by decide⟩ i)
      (CT755Cell26.leafHi ⟨12, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨12, by decide⟩ i)
      (CT755Cell26.leafHi ⟨12, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4635 (main, cell 26 pos 16): `deltaX > 0` on the leaf box. -/
theorem dxp_4635 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨16, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨16, by decide⟩ i)
      (CT755Cell26.leafHi ⟨16, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨16, by decide⟩ i)
      (CT755Cell26.leafHi ⟨16, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4639 (main, cell 26 pos 20): `deltaX > 0` on the leaf box. -/
theorem dxp_4639 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨20, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨20, by decide⟩ i)
      (CT755Cell26.leafHi ⟨20, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨20, by decide⟩ i)
      (CT755Cell26.leafHi ⟨20, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4642 (main, cell 26 pos 23): `deltaX > 0` on the leaf box. -/
theorem dxp_4642 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨23, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨23, by decide⟩ i)
      (CT755Cell26.leafHi ⟨23, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨23, by decide⟩ i)
      (CT755Cell26.leafHi ⟨23, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4643 (main, cell 26 pos 24): `deltaX > 0` on the leaf box. -/
theorem dxp_4643 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨24, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨24, by decide⟩ i)
      (CT755Cell26.leafHi ⟨24, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨24, by decide⟩ i)
      (CT755Cell26.leafHi ⟨24, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4645 (main, cell 26 pos 26): `deltaX > 0` on the leaf box. -/
theorem dxp_4645 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨26, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨26, by decide⟩ i)
      (CT755Cell26.leafHi ⟨26, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨26, by decide⟩ i)
      (CT755Cell26.leafHi ⟨26, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4646 (main, cell 26 pos 27): `deltaX > 0` on the leaf box. -/
theorem dxp_4646 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨27, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨27, by decide⟩ i)
      (CT755Cell26.leafHi ⟨27, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨27, by decide⟩ i)
      (CT755Cell26.leafHi ⟨27, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4649 (main, cell 26 pos 30): `deltaX > 0` on the leaf box. -/
theorem dxp_4649 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨30, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨30, by decide⟩ i)
      (CT755Cell26.leafHi ⟨30, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨30, by decide⟩ i)
      (CT755Cell26.leafHi ⟨30, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4650 (main, cell 26 pos 31): `deltaX > 0` on the leaf box. -/
theorem dxp_4650 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨31, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨31, by decide⟩ i)
      (CT755Cell26.leafHi ⟨31, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨31, by decide⟩ i)
      (CT755Cell26.leafHi ⟨31, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4652 (main, cell 26 pos 33): `deltaX > 0` on the leaf box. -/
theorem dxp_4652 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨33, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨33, by decide⟩ i)
      (CT755Cell26.leafHi ⟨33, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨33, by decide⟩ i)
      (CT755Cell26.leafHi ⟨33, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4653 (main, cell 26 pos 34): `deltaX > 0` on the leaf box. -/
theorem dxp_4653 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨34, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨34, by decide⟩ i)
      (CT755Cell26.leafHi ⟨34, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨34, by decide⟩ i)
      (CT755Cell26.leafHi ⟨34, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4655 (main, cell 26 pos 36): `deltaX > 0` on the leaf box. -/
theorem dxp_4655 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨36, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨36, by decide⟩ i)
      (CT755Cell26.leafHi ⟨36, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨36, by decide⟩ i)
      (CT755Cell26.leafHi ⟨36, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4656 (main, cell 26 pos 37): `deltaX > 0` on the leaf box. -/
theorem dxp_4656 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨37, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨37, by decide⟩ i)
      (CT755Cell26.leafHi ⟨37, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨37, by decide⟩ i)
      (CT755Cell26.leafHi ⟨37, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4657 (main, cell 26 pos 38): `deltaX > 0` on the leaf box. -/
theorem dxp_4657 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨38, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨38, by decide⟩ i)
      (CT755Cell26.leafHi ⟨38, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨38, by decide⟩ i)
      (CT755Cell26.leafHi ⟨38, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4658 (main, cell 26 pos 39): `deltaX > 0` on the leaf box. -/
theorem dxp_4658 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨39, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨39, by decide⟩ i)
      (CT755Cell26.leafHi ⟨39, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨39, by decide⟩ i)
      (CT755Cell26.leafHi ⟨39, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4659 (main, cell 26 pos 40): `deltaX > 0` on the leaf box. -/
theorem dxp_4659 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨40, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨40, by decide⟩ i)
      (CT755Cell26.leafHi ⟨40, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨40, by decide⟩ i)
      (CT755Cell26.leafHi ⟨40, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4660 (main, cell 26 pos 41): `deltaX > 0` on the leaf box. -/
theorem dxp_4660 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨41, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨41, by decide⟩ i)
      (CT755Cell26.leafHi ⟨41, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨41, by decide⟩ i)
      (CT755Cell26.leafHi ⟨41, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4661 (main, cell 26 pos 42): `deltaX > 0` on the leaf box. -/
theorem dxp_4661 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨42, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨42, by decide⟩ i)
      (CT755Cell26.leafHi ⟨42, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨42, by decide⟩ i)
      (CT755Cell26.leafHi ⟨42, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4662 (main, cell 26 pos 43): `deltaX > 0` on the leaf box. -/
theorem dxp_4662 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨43, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨43, by decide⟩ i)
      (CT755Cell26.leafHi ⟨43, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨43, by decide⟩ i)
      (CT755Cell26.leafHi ⟨43, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4663 (main, cell 26 pos 44): `deltaX > 0` on the leaf box. -/
theorem dxp_4663 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨44, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨44, by decide⟩ i)
      (CT755Cell26.leafHi ⟨44, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨44, by decide⟩ i)
      (CT755Cell26.leafHi ⟨44, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4664 (main, cell 26 pos 45): `deltaX > 0` on the leaf box. -/
theorem dxp_4664 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨45, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨45, by decide⟩ i)
      (CT755Cell26.leafHi ⟨45, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨45, by decide⟩ i)
      (CT755Cell26.leafHi ⟨45, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4665 (main, cell 26 pos 46): `deltaX > 0` on the leaf box. -/
theorem dxp_4665 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨46, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨46, by decide⟩ i)
      (CT755Cell26.leafHi ⟨46, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨46, by decide⟩ i)
      (CT755Cell26.leafHi ⟨46, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4666 (main, cell 26 pos 47): `deltaX > 0` on the leaf box. -/
theorem dxp_4666 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨47, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨47, by decide⟩ i)
      (CT755Cell26.leafHi ⟨47, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨47, by decide⟩ i)
      (CT755Cell26.leafHi ⟨47, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4667 (main, cell 26 pos 48): `deltaX > 0` on the leaf box. -/
theorem dxp_4667 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨48, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨48, by decide⟩ i)
      (CT755Cell26.leafHi ⟨48, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨48, by decide⟩ i)
      (CT755Cell26.leafHi ⟨48, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4668 (main, cell 26 pos 49): `deltaX > 0` on the leaf box. -/
theorem dxp_4668 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨49, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨49, by decide⟩ i)
      (CT755Cell26.leafHi ⟨49, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨49, by decide⟩ i)
      (CT755Cell26.leafHi ⟨49, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4670 (main, cell 26 pos 51): `deltaX > 0` on the leaf box. -/
theorem dxp_4670 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨51, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨51, by decide⟩ i)
      (CT755Cell26.leafHi ⟨51, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨51, by decide⟩ i)
      (CT755Cell26.leafHi ⟨51, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4671 (main, cell 26 pos 52): `deltaX > 0` on the leaf box. -/
theorem dxp_4671 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨52, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨52, by decide⟩ i)
      (CT755Cell26.leafHi ⟨52, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨52, by decide⟩ i)
      (CT755Cell26.leafHi ⟨52, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4673 (main, cell 26 pos 54): `deltaX > 0` on the leaf box. -/
theorem dxp_4673 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨54, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨54, by decide⟩ i)
      (CT755Cell26.leafHi ⟨54, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨54, by decide⟩ i)
      (CT755Cell26.leafHi ⟨54, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4675 (main, cell 26 pos 56): `deltaX > 0` on the leaf box. -/
theorem dxp_4675 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨56, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨56, by decide⟩ i)
      (CT755Cell26.leafHi ⟨56, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨56, by decide⟩ i)
      (CT755Cell26.leafHi ⟨56, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4677 (main, cell 26 pos 58): `deltaX > 0` on the leaf box. -/
theorem dxp_4677 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨58, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨58, by decide⟩ i)
      (CT755Cell26.leafHi ⟨58, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨58, by decide⟩ i)
      (CT755Cell26.leafHi ⟨58, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4679 (main, cell 26 pos 60): `deltaX > 0` on the leaf box. -/
theorem dxp_4679 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨60, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨60, by decide⟩ i)
      (CT755Cell26.leafHi ⟨60, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨60, by decide⟩ i)
      (CT755Cell26.leafHi ⟨60, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4681 (main, cell 26 pos 62): `deltaX > 0` on the leaf box. -/
theorem dxp_4681 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨62, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨62, by decide⟩ i)
      (CT755Cell26.leafHi ⟨62, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨62, by decide⟩ i)
      (CT755Cell26.leafHi ⟨62, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4683 (main, cell 26 pos 64): `deltaX > 0` on the leaf box. -/
theorem dxp_4683 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨64, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨64, by decide⟩ i)
      (CT755Cell26.leafHi ⟨64, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨64, by decide⟩ i)
      (CT755Cell26.leafHi ⟨64, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4685 (main, cell 26 pos 66): `deltaX > 0` on the leaf box. -/
theorem dxp_4685 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨66, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨66, by decide⟩ i)
      (CT755Cell26.leafHi ⟨66, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨66, by decide⟩ i)
      (CT755Cell26.leafHi ⟨66, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4687 (main, cell 26 pos 68): `deltaX > 0` on the leaf box. -/
theorem dxp_4687 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨68, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨68, by decide⟩ i)
      (CT755Cell26.leafHi ⟨68, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨68, by decide⟩ i)
      (CT755Cell26.leafHi ⟨68, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4689 (main, cell 26 pos 70): `deltaX > 0` on the leaf box. -/
theorem dxp_4689 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨70, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨70, by decide⟩ i)
      (CT755Cell26.leafHi ⟨70, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨70, by decide⟩ i)
      (CT755Cell26.leafHi ⟨70, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4690 (main, cell 26 pos 71): `deltaX > 0` on the leaf box. -/
theorem dxp_4690 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨71, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨71, by decide⟩ i)
      (CT755Cell26.leafHi ⟨71, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨71, by decide⟩ i)
      (CT755Cell26.leafHi ⟨71, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4691 (main, cell 26 pos 72): `deltaX > 0` on the leaf box. -/
theorem dxp_4691 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨72, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨72, by decide⟩ i)
      (CT755Cell26.leafHi ⟨72, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨72, by decide⟩ i)
      (CT755Cell26.leafHi ⟨72, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4692 (main, cell 26 pos 73): `deltaX > 0` on the leaf box. -/
theorem dxp_4692 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨73, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨73, by decide⟩ i)
      (CT755Cell26.leafHi ⟨73, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨73, by decide⟩ i)
      (CT755Cell26.leafHi ⟨73, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4693 (main, cell 26 pos 74): `deltaX > 0` on the leaf box. -/
theorem dxp_4693 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨74, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨74, by decide⟩ i)
      (CT755Cell26.leafHi ⟨74, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨74, by decide⟩ i)
      (CT755Cell26.leafHi ⟨74, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4694 (main, cell 26 pos 75): `deltaX > 0` on the leaf box. -/
theorem dxp_4694 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨75, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨75, by decide⟩ i)
      (CT755Cell26.leafHi ⟨75, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨75, by decide⟩ i)
      (CT755Cell26.leafHi ⟨75, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4695 (main, cell 26 pos 76): `deltaX > 0` on the leaf box. -/
theorem dxp_4695 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨76, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨76, by decide⟩ i)
      (CT755Cell26.leafHi ⟨76, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨76, by decide⟩ i)
      (CT755Cell26.leafHi ⟨76, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4696 (main, cell 26 pos 77): `deltaX > 0` on the leaf box. -/
theorem dxp_4696 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨77, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨77, by decide⟩ i)
      (CT755Cell26.leafHi ⟨77, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨77, by decide⟩ i)
      (CT755Cell26.leafHi ⟨77, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4697 (main, cell 26 pos 78): `deltaX > 0` on the leaf box. -/
theorem dxp_4697 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨78, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨78, by decide⟩ i)
      (CT755Cell26.leafHi ⟨78, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨78, by decide⟩ i)
      (CT755Cell26.leafHi ⟨78, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4698 (main, cell 26 pos 79): `deltaX > 0` on the leaf box. -/
theorem dxp_4698 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨79, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨79, by decide⟩ i)
      (CT755Cell26.leafHi ⟨79, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨79, by decide⟩ i)
      (CT755Cell26.leafHi ⟨79, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4700 (main, cell 26 pos 81): `deltaX > 0` on the leaf box. -/
theorem dxp_4700 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨81, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨81, by decide⟩ i)
      (CT755Cell26.leafHi ⟨81, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨81, by decide⟩ i)
      (CT755Cell26.leafHi ⟨81, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4701 (main, cell 26 pos 82): `deltaX > 0` on the leaf box. -/
theorem dxp_4701 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨82, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨82, by decide⟩ i)
      (CT755Cell26.leafHi ⟨82, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨82, by decide⟩ i)
      (CT755Cell26.leafHi ⟨82, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4702 (main, cell 26 pos 83): `deltaX > 0` on the leaf box. -/
theorem dxp_4702 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨83, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨83, by decide⟩ i)
      (CT755Cell26.leafHi ⟨83, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨83, by decide⟩ i)
      (CT755Cell26.leafHi ⟨83, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4703 (main, cell 26 pos 84): `deltaX > 0` on the leaf box. -/
theorem dxp_4703 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨84, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨84, by decide⟩ i)
      (CT755Cell26.leafHi ⟨84, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨84, by decide⟩ i)
      (CT755Cell26.leafHi ⟨84, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4705 (main, cell 26 pos 86): `deltaX > 0` on the leaf box. -/
theorem dxp_4705 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨86, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨86, by decide⟩ i)
      (CT755Cell26.leafHi ⟨86, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨86, by decide⟩ i)
      (CT755Cell26.leafHi ⟨86, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4706 (main, cell 26 pos 87): `deltaX > 0` on the leaf box. -/
theorem dxp_4706 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨87, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨87, by decide⟩ i)
      (CT755Cell26.leafHi ⟨87, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨87, by decide⟩ i)
      (CT755Cell26.leafHi ⟨87, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4707 (main, cell 26 pos 88): `deltaX > 0` on the leaf box. -/
theorem dxp_4707 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨88, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨88, by decide⟩ i)
      (CT755Cell26.leafHi ⟨88, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨88, by decide⟩ i)
      (CT755Cell26.leafHi ⟨88, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4708 (main, cell 26 pos 89): `deltaX > 0` on the leaf box. -/
theorem dxp_4708 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨89, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨89, by decide⟩ i)
      (CT755Cell26.leafHi ⟨89, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨89, by decide⟩ i)
      (CT755Cell26.leafHi ⟨89, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4709 (main, cell 26 pos 90): `deltaX > 0` on the leaf box. -/
theorem dxp_4709 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨90, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨90, by decide⟩ i)
      (CT755Cell26.leafHi ⟨90, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨90, by decide⟩ i)
      (CT755Cell26.leafHi ⟨90, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4710 (main, cell 26 pos 91): `deltaX > 0` on the leaf box. -/
theorem dxp_4710 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨91, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨91, by decide⟩ i)
      (CT755Cell26.leafHi ⟨91, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨91, by decide⟩ i)
      (CT755Cell26.leafHi ⟨91, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4711 (main, cell 26 pos 92): `deltaX > 0` on the leaf box. -/
theorem dxp_4711 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨92, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨92, by decide⟩ i)
      (CT755Cell26.leafHi ⟨92, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨92, by decide⟩ i)
      (CT755Cell26.leafHi ⟨92, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4712 (main, cell 26 pos 93): `deltaX > 0` on the leaf box. -/
theorem dxp_4712 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨93, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨93, by decide⟩ i)
      (CT755Cell26.leafHi ⟨93, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨93, by decide⟩ i)
      (CT755Cell26.leafHi ⟨93, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4713 (main, cell 26 pos 94): `deltaX > 0` on the leaf box. -/
theorem dxp_4713 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨94, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨94, by decide⟩ i)
      (CT755Cell26.leafHi ⟨94, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨94, by decide⟩ i)
      (CT755Cell26.leafHi ⟨94, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4714 (main, cell 26 pos 95): `deltaX > 0` on the leaf box. -/
theorem dxp_4714 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨95, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨95, by decide⟩ i)
      (CT755Cell26.leafHi ⟨95, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨95, by decide⟩ i)
      (CT755Cell26.leafHi ⟨95, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4715 (main, cell 26 pos 96): `deltaX > 0` on the leaf box. -/
theorem dxp_4715 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨96, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨96, by decide⟩ i)
      (CT755Cell26.leafHi ⟨96, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨96, by decide⟩ i)
      (CT755Cell26.leafHi ⟨96, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4716 (main, cell 26 pos 97): `deltaX > 0` on the leaf box. -/
theorem dxp_4716 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨97, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨97, by decide⟩ i)
      (CT755Cell26.leafHi ⟨97, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨97, by decide⟩ i)
      (CT755Cell26.leafHi ⟨97, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4717 (main, cell 26 pos 98): `deltaX > 0` on the leaf box. -/
theorem dxp_4717 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨98, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨98, by decide⟩ i)
      (CT755Cell26.leafHi ⟨98, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨98, by decide⟩ i)
      (CT755Cell26.leafHi ⟨98, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4718 (main, cell 26 pos 99): `deltaX > 0` on the leaf box. -/
theorem dxp_4718 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨99, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨99, by decide⟩ i)
      (CT755Cell26.leafHi ⟨99, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨99, by decide⟩ i)
      (CT755Cell26.leafHi ⟨99, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4719 (main, cell 26 pos 100): `deltaX > 0` on the leaf box. -/
theorem dxp_4719 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨100, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨100, by decide⟩ i)
      (CT755Cell26.leafHi ⟨100, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨100, by decide⟩ i)
      (CT755Cell26.leafHi ⟨100, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4720 (main, cell 26 pos 101): `deltaX > 0` on the leaf box. -/
theorem dxp_4720 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨101, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨101, by decide⟩ i)
      (CT755Cell26.leafHi ⟨101, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨101, by decide⟩ i)
      (CT755Cell26.leafHi ⟨101, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4721 (main, cell 26 pos 102): `deltaX > 0` on the leaf box. -/
theorem dxp_4721 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨102, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨102, by decide⟩ i)
      (CT755Cell26.leafHi ⟨102, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨102, by decide⟩ i)
      (CT755Cell26.leafHi ⟨102, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4722 (main, cell 26 pos 103): `deltaX > 0` on the leaf box. -/
theorem dxp_4722 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨103, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨103, by decide⟩ i)
      (CT755Cell26.leafHi ⟨103, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨103, by decide⟩ i)
      (CT755Cell26.leafHi ⟨103, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4723 (main, cell 26 pos 104): `deltaX > 0` on the leaf box. -/
theorem dxp_4723 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨104, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨104, by decide⟩ i)
      (CT755Cell26.leafHi ⟨104, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨104, by decide⟩ i)
      (CT755Cell26.leafHi ⟨104, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4724 (main, cell 26 pos 105): `deltaX > 0` on the leaf box. -/
theorem dxp_4724 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨105, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨105, by decide⟩ i)
      (CT755Cell26.leafHi ⟨105, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨105, by decide⟩ i)
      (CT755Cell26.leafHi ⟨105, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4725 (main, cell 26 pos 106): `deltaX > 0` on the leaf box. -/
theorem dxp_4725 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨106, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨106, by decide⟩ i)
      (CT755Cell26.leafHi ⟨106, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨106, by decide⟩ i)
      (CT755Cell26.leafHi ⟨106, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4726 (main, cell 26 pos 107): `deltaX > 0` on the leaf box. -/
theorem dxp_4726 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨107, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨107, by decide⟩ i)
      (CT755Cell26.leafHi ⟨107, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨107, by decide⟩ i)
      (CT755Cell26.leafHi ⟨107, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4727 (main, cell 26 pos 108): `deltaX > 0` on the leaf box. -/
theorem dxp_4727 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨108, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨108, by decide⟩ i)
      (CT755Cell26.leafHi ⟨108, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨108, by decide⟩ i)
      (CT755Cell26.leafHi ⟨108, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4735 (main, cell 26 pos 116): `deltaX > 0` on the leaf box. -/
theorem dxp_4735 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨116, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨116, by decide⟩ i)
      (CT755Cell26.leafHi ⟨116, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨116, by decide⟩ i)
      (CT755Cell26.leafHi ⟨116, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4739 (main, cell 26 pos 120): `deltaX > 0` on the leaf box. -/
theorem dxp_4739 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨120, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨120, by decide⟩ i)
      (CT755Cell26.leafHi ⟨120, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨120, by decide⟩ i)
      (CT755Cell26.leafHi ⟨120, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4749 (main, cell 26 pos 130): `deltaX > 0` on the leaf box. -/
theorem dxp_4749 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨130, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨130, by decide⟩ i)
      (CT755Cell26.leafHi ⟨130, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨130, by decide⟩ i)
      (CT755Cell26.leafHi ⟨130, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4753 (main, cell 26 pos 134): `deltaX > 0` on the leaf box. -/
theorem dxp_4753 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨134, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨134, by decide⟩ i)
      (CT755Cell26.leafHi ⟨134, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨134, by decide⟩ i)
      (CT755Cell26.leafHi ⟨134, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4757 (main, cell 26 pos 138): `deltaX > 0` on the leaf box. -/
theorem dxp_4757 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨138, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨138, by decide⟩ i)
      (CT755Cell26.leafHi ⟨138, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨138, by decide⟩ i)
      (CT755Cell26.leafHi ⟨138, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4758 (main, cell 26 pos 139): `deltaX > 0` on the leaf box. -/
theorem dxp_4758 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨139, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨139, by decide⟩ i)
      (CT755Cell26.leafHi ⟨139, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨139, by decide⟩ i)
      (CT755Cell26.leafHi ⟨139, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4762 (main, cell 26 pos 143): `deltaX > 0` on the leaf box. -/
theorem dxp_4762 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨143, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨143, by decide⟩ i)
      (CT755Cell26.leafHi ⟨143, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨143, by decide⟩ i)
      (CT755Cell26.leafHi ⟨143, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4763 (main, cell 26 pos 144): `deltaX > 0` on the leaf box. -/
theorem dxp_4763 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨144, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨144, by decide⟩ i)
      (CT755Cell26.leafHi ⟨144, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨144, by decide⟩ i)
      (CT755Cell26.leafHi ⟨144, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4766 (main, cell 26 pos 147): `deltaX > 0` on the leaf box. -/
theorem dxp_4766 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨147, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨147, by decide⟩ i)
      (CT755Cell26.leafHi ⟨147, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨147, by decide⟩ i)
      (CT755Cell26.leafHi ⟨147, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4769 (main, cell 26 pos 150): `deltaX > 0` on the leaf box. -/
theorem dxp_4769 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨150, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨150, by decide⟩ i)
      (CT755Cell26.leafHi ⟨150, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨150, by decide⟩ i)
      (CT755Cell26.leafHi ⟨150, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4774 (main, cell 26 pos 155): `deltaX > 0` on the leaf box. -/
theorem dxp_4774 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨155, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨155, by decide⟩ i)
      (CT755Cell26.leafHi ⟨155, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨155, by decide⟩ i)
      (CT755Cell26.leafHi ⟨155, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4779 (main, cell 26 pos 160): `deltaX > 0` on the leaf box. -/
theorem dxp_4779 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨160, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨160, by decide⟩ i)
      (CT755Cell26.leafHi ⟨160, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨160, by decide⟩ i)
      (CT755Cell26.leafHi ⟨160, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4784 (main, cell 26 pos 165): `deltaX > 0` on the leaf box. -/
theorem dxp_4784 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨165, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨165, by decide⟩ i)
      (CT755Cell26.leafHi ⟨165, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨165, by decide⟩ i)
      (CT755Cell26.leafHi ⟨165, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4786 (main, cell 26 pos 167): `deltaX > 0` on the leaf box. -/
theorem dxp_4786 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨167, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨167, by decide⟩ i)
      (CT755Cell26.leafHi ⟨167, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨167, by decide⟩ i)
      (CT755Cell26.leafHi ⟨167, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4789 (main, cell 26 pos 170): `deltaX > 0` on the leaf box. -/
theorem dxp_4789 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨170, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨170, by decide⟩ i)
      (CT755Cell26.leafHi ⟨170, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨170, by decide⟩ i)
      (CT755Cell26.leafHi ⟨170, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4791 (main, cell 26 pos 172): `deltaX > 0` on the leaf box. -/
theorem dxp_4791 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨172, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨172, by decide⟩ i)
      (CT755Cell26.leafHi ⟨172, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨172, by decide⟩ i)
      (CT755Cell26.leafHi ⟨172, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4795 (main, cell 26 pos 176): `deltaX > 0` on the leaf box. -/
theorem dxp_4795 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨176, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨176, by decide⟩ i)
      (CT755Cell26.leafHi ⟨176, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨176, by decide⟩ i)
      (CT755Cell26.leafHi ⟨176, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4798 (main, cell 26 pos 179): `deltaX > 0` on the leaf box. -/
theorem dxp_4798 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨179, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨179, by decide⟩ i)
      (CT755Cell26.leafHi ⟨179, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨179, by decide⟩ i)
      (CT755Cell26.leafHi ⟨179, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4801 (main, cell 26 pos 182): `deltaX > 0` on the leaf box. -/
theorem dxp_4801 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨182, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨182, by decide⟩ i)
      (CT755Cell26.leafHi ⟨182, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨182, by decide⟩ i)
      (CT755Cell26.leafHi ⟨182, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4802 (main, cell 26 pos 183): `deltaX > 0` on the leaf box. -/
theorem dxp_4802 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨183, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨183, by decide⟩ i)
      (CT755Cell26.leafHi ⟨183, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨183, by decide⟩ i)
      (CT755Cell26.leafHi ⟨183, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4804 (main, cell 26 pos 185): `deltaX > 0` on the leaf box. -/
theorem dxp_4804 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨185, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨185, by decide⟩ i)
      (CT755Cell26.leafHi ⟨185, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨185, by decide⟩ i)
      (CT755Cell26.leafHi ⟨185, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4805 (main, cell 26 pos 186): `deltaX > 0` on the leaf box. -/
theorem dxp_4805 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨186, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨186, by decide⟩ i)
      (CT755Cell26.leafHi ⟨186, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨186, by decide⟩ i)
      (CT755Cell26.leafHi ⟨186, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4807 (main, cell 26 pos 188): `deltaX > 0` on the leaf box. -/
theorem dxp_4807 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨188, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨188, by decide⟩ i)
      (CT755Cell26.leafHi ⟨188, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨188, by decide⟩ i)
      (CT755Cell26.leafHi ⟨188, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4809 (main, cell 26 pos 190): `deltaX > 0` on the leaf box. -/
theorem dxp_4809 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨190, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨190, by decide⟩ i)
      (CT755Cell26.leafHi ⟨190, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨190, by decide⟩ i)
      (CT755Cell26.leafHi ⟨190, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4810 (main, cell 26 pos 191): `deltaX > 0` on the leaf box. -/
theorem dxp_4810 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨191, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨191, by decide⟩ i)
      (CT755Cell26.leafHi ⟨191, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨191, by decide⟩ i)
      (CT755Cell26.leafHi ⟨191, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4811 (main, cell 26 pos 192): `deltaX > 0` on the leaf box. -/
theorem dxp_4811 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨192, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨192, by decide⟩ i)
      (CT755Cell26.leafHi ⟨192, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨192, by decide⟩ i)
      (CT755Cell26.leafHi ⟨192, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4812 (main, cell 26 pos 193): `deltaX > 0` on the leaf box. -/
theorem dxp_4812 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨193, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨193, by decide⟩ i)
      (CT755Cell26.leafHi ⟨193, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨193, by decide⟩ i)
      (CT755Cell26.leafHi ⟨193, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4814 (main, cell 26 pos 195): `deltaX > 0` on the leaf box. -/
theorem dxp_4814 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨195, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨195, by decide⟩ i)
      (CT755Cell26.leafHi ⟨195, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨195, by decide⟩ i)
      (CT755Cell26.leafHi ⟨195, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4815 (main, cell 26 pos 196): `deltaX > 0` on the leaf box. -/
theorem dxp_4815 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨196, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨196, by decide⟩ i)
      (CT755Cell26.leafHi ⟨196, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨196, by decide⟩ i)
      (CT755Cell26.leafHi ⟨196, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4817 (main, cell 26 pos 198): `deltaX > 0` on the leaf box. -/
theorem dxp_4817 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨198, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨198, by decide⟩ i)
      (CT755Cell26.leafHi ⟨198, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨198, by decide⟩ i)
      (CT755Cell26.leafHi ⟨198, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4819 (main, cell 26 pos 200): `deltaX > 0` on the leaf box. -/
theorem dxp_4819 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨200, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨200, by decide⟩ i)
      (CT755Cell26.leafHi ⟨200, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨200, by decide⟩ i)
      (CT755Cell26.leafHi ⟨200, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4820 (main, cell 26 pos 201): `deltaX > 0` on the leaf box. -/
theorem dxp_4820 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨201, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨201, by decide⟩ i)
      (CT755Cell26.leafHi ⟨201, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨201, by decide⟩ i)
      (CT755Cell26.leafHi ⟨201, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4822 (main, cell 26 pos 203): `deltaX > 0` on the leaf box. -/
theorem dxp_4822 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨203, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨203, by decide⟩ i)
      (CT755Cell26.leafHi ⟨203, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨203, by decide⟩ i)
      (CT755Cell26.leafHi ⟨203, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4824 (main, cell 26 pos 205): `deltaX > 0` on the leaf box. -/
theorem dxp_4824 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨205, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨205, by decide⟩ i)
      (CT755Cell26.leafHi ⟨205, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨205, by decide⟩ i)
      (CT755Cell26.leafHi ⟨205, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4827 (main, cell 26 pos 208): `deltaX > 0` on the leaf box. -/
theorem dxp_4827 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨208, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨208, by decide⟩ i)
      (CT755Cell26.leafHi ⟨208, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨208, by decide⟩ i)
      (CT755Cell26.leafHi ⟨208, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4829 (main, cell 26 pos 210): `deltaX > 0` on the leaf box. -/
theorem dxp_4829 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨210, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨210, by decide⟩ i)
      (CT755Cell26.leafHi ⟨210, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨210, by decide⟩ i)
      (CT755Cell26.leafHi ⟨210, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4831 (main, cell 26 pos 212): `deltaX > 0` on the leaf box. -/
theorem dxp_4831 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨212, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨212, by decide⟩ i)
      (CT755Cell26.leafHi ⟨212, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨212, by decide⟩ i)
      (CT755Cell26.leafHi ⟨212, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4832 (main, cell 26 pos 213): `deltaX > 0` on the leaf box. -/
theorem dxp_4832 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨213, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨213, by decide⟩ i)
      (CT755Cell26.leafHi ⟨213, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨213, by decide⟩ i)
      (CT755Cell26.leafHi ⟨213, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4833 (main, cell 26 pos 214): `deltaX > 0` on the leaf box. -/
theorem dxp_4833 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨214, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨214, by decide⟩ i)
      (CT755Cell26.leafHi ⟨214, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨214, by decide⟩ i)
      (CT755Cell26.leafHi ⟨214, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4834 (main, cell 26 pos 215): `deltaX > 0` on the leaf box. -/
theorem dxp_4834 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨215, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨215, by decide⟩ i)
      (CT755Cell26.leafHi ⟨215, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨215, by decide⟩ i)
      (CT755Cell26.leafHi ⟨215, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4835 (main, cell 26 pos 216): `deltaX > 0` on the leaf box. -/
theorem dxp_4835 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨216, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨216, by decide⟩ i)
      (CT755Cell26.leafHi ⟨216, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨216, by decide⟩ i)
      (CT755Cell26.leafHi ⟨216, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4836 (main, cell 26 pos 217): `deltaX > 0` on the leaf box. -/
theorem dxp_4836 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨217, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨217, by decide⟩ i)
      (CT755Cell26.leafHi ⟨217, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨217, by decide⟩ i)
      (CT755Cell26.leafHi ⟨217, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4838 (main, cell 26 pos 219): `deltaX > 0` on the leaf box. -/
theorem dxp_4838 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨219, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨219, by decide⟩ i)
      (CT755Cell26.leafHi ⟨219, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨219, by decide⟩ i)
      (CT755Cell26.leafHi ⟨219, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4842 (main, cell 26 pos 223): `deltaX > 0` on the leaf box. -/
theorem dxp_4842 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨223, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨223, by decide⟩ i)
      (CT755Cell26.leafHi ⟨223, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨223, by decide⟩ i)
      (CT755Cell26.leafHi ⟨223, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4857 (main, cell 26 pos 238): `deltaX > 0` on the leaf box. -/
theorem dxp_4857 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨238, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨238, by decide⟩ i)
      (CT755Cell26.leafHi ⟨238, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨238, by decide⟩ i)
      (CT755Cell26.leafHi ⟨238, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4872 (main, cell 26 pos 253): `deltaX > 0` on the leaf box. -/
theorem dxp_4872 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨253, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨253, by decide⟩ i)
      (CT755Cell26.leafHi ⟨253, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨253, by decide⟩ i)
      (CT755Cell26.leafHi ⟨253, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4875 (main, cell 26 pos 256): `deltaX > 0` on the leaf box. -/
theorem dxp_4875 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨256, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨256, by decide⟩ i)
      (CT755Cell26.leafHi ⟨256, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨256, by decide⟩ i)
      (CT755Cell26.leafHi ⟨256, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4878 (main, cell 26 pos 259): `deltaX > 0` on the leaf box. -/
theorem dxp_4878 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨259, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨259, by decide⟩ i)
      (CT755Cell26.leafHi ⟨259, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨259, by decide⟩ i)
      (CT755Cell26.leafHi ⟨259, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4879 (main, cell 26 pos 260): `deltaX > 0` on the leaf box. -/
theorem dxp_4879 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨260, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨260, by decide⟩ i)
      (CT755Cell26.leafHi ⟨260, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨260, by decide⟩ i)
      (CT755Cell26.leafHi ⟨260, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4882 (main, cell 26 pos 263): `deltaX > 0` on the leaf box. -/
theorem dxp_4882 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨263, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨263, by decide⟩ i)
      (CT755Cell26.leafHi ⟨263, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨263, by decide⟩ i)
      (CT755Cell26.leafHi ⟨263, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4884 (main, cell 26 pos 265): `deltaX > 0` on the leaf box. -/
theorem dxp_4884 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨265, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨265, by decide⟩ i)
      (CT755Cell26.leafHi ⟨265, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨265, by decide⟩ i)
      (CT755Cell26.leafHi ⟨265, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4886 (main, cell 26 pos 267): `deltaX > 0` on the leaf box. -/
theorem dxp_4886 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨267, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨267, by decide⟩ i)
      (CT755Cell26.leafHi ⟨267, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨267, by decide⟩ i)
      (CT755Cell26.leafHi ⟨267, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4888 (main, cell 26 pos 269): `deltaX > 0` on the leaf box. -/
theorem dxp_4888 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨269, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨269, by decide⟩ i)
      (CT755Cell26.leafHi ⟨269, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨269, by decide⟩ i)
      (CT755Cell26.leafHi ⟨269, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4890 (main, cell 26 pos 271): `deltaX > 0` on the leaf box. -/
theorem dxp_4890 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨271, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨271, by decide⟩ i)
      (CT755Cell26.leafHi ⟨271, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨271, by decide⟩ i)
      (CT755Cell26.leafHi ⟨271, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4891 (main, cell 26 pos 272): `deltaX > 0` on the leaf box. -/
theorem dxp_4891 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨272, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨272, by decide⟩ i)
      (CT755Cell26.leafHi ⟨272, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨272, by decide⟩ i)
      (CT755Cell26.leafHi ⟨272, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4892 (main, cell 26 pos 273): `deltaX > 0` on the leaf box. -/
theorem dxp_4892 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨273, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨273, by decide⟩ i)
      (CT755Cell26.leafHi ⟨273, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨273, by decide⟩ i)
      (CT755Cell26.leafHi ⟨273, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4894 (main, cell 26 pos 275): `deltaX > 0` on the leaf box. -/
theorem dxp_4894 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨275, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨275, by decide⟩ i)
      (CT755Cell26.leafHi ⟨275, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨275, by decide⟩ i)
      (CT755Cell26.leafHi ⟨275, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4896 (main, cell 26 pos 277): `deltaX > 0` on the leaf box. -/
theorem dxp_4896 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨277, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨277, by decide⟩ i)
      (CT755Cell26.leafHi ⟨277, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨277, by decide⟩ i)
      (CT755Cell26.leafHi ⟨277, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4898 (main, cell 26 pos 279): `deltaX > 0` on the leaf box. -/
theorem dxp_4898 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨279, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨279, by decide⟩ i)
      (CT755Cell26.leafHi ⟨279, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨279, by decide⟩ i)
      (CT755Cell26.leafHi ⟨279, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4908 (main, cell 26 pos 289): `deltaX > 0` on the leaf box. -/
theorem dxp_4908 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨289, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨289, by decide⟩ i)
      (CT755Cell26.leafHi ⟨289, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨289, by decide⟩ i)
      (CT755Cell26.leafHi ⟨289, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4913 (main, cell 26 pos 294): `deltaX > 0` on the leaf box. -/
theorem dxp_4913 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨294, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨294, by decide⟩ i)
      (CT755Cell26.leafHi ⟨294, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨294, by decide⟩ i)
      (CT755Cell26.leafHi ⟨294, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4914 (main, cell 26 pos 295): `deltaX > 0` on the leaf box. -/
theorem dxp_4914 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨295, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨295, by decide⟩ i)
      (CT755Cell26.leafHi ⟨295, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨295, by decide⟩ i)
      (CT755Cell26.leafHi ⟨295, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4917 (main, cell 26 pos 298): `deltaX > 0` on the leaf box. -/
theorem dxp_4917 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨298, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨298, by decide⟩ i)
      (CT755Cell26.leafHi ⟨298, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨298, by decide⟩ i)
      (CT755Cell26.leafHi ⟨298, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4918 (main, cell 26 pos 299): `deltaX > 0` on the leaf box. -/
theorem dxp_4918 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨299, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨299, by decide⟩ i)
      (CT755Cell26.leafHi ⟨299, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨299, by decide⟩ i)
      (CT755Cell26.leafHi ⟨299, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4923 (main, cell 26 pos 304): `deltaX > 0` on the leaf box. -/
theorem dxp_4923 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨304, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨304, by decide⟩ i)
      (CT755Cell26.leafHi ⟨304, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨304, by decide⟩ i)
      (CT755Cell26.leafHi ⟨304, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4924 (main, cell 26 pos 305): `deltaX > 0` on the leaf box. -/
theorem dxp_4924 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨305, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨305, by decide⟩ i)
      (CT755Cell26.leafHi ⟨305, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨305, by decide⟩ i)
      (CT755Cell26.leafHi ⟨305, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4927 (main, cell 26 pos 308): `deltaX > 0` on the leaf box. -/
theorem dxp_4927 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨308, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨308, by decide⟩ i)
      (CT755Cell26.leafHi ⟨308, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨308, by decide⟩ i)
      (CT755Cell26.leafHi ⟨308, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4928 (main, cell 26 pos 309): `deltaX > 0` on the leaf box. -/
theorem dxp_4928 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨309, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨309, by decide⟩ i)
      (CT755Cell26.leafHi ⟨309, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨309, by decide⟩ i)
      (CT755Cell26.leafHi ⟨309, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4932 (main, cell 26 pos 313): `deltaX > 0` on the leaf box. -/
theorem dxp_4932 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨313, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨313, by decide⟩ i)
      (CT755Cell26.leafHi ⟨313, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨313, by decide⟩ i)
      (CT755Cell26.leafHi ⟨313, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4933 (main, cell 26 pos 314): `deltaX > 0` on the leaf box. -/
theorem dxp_4933 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨314, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨314, by decide⟩ i)
      (CT755Cell26.leafHi ⟨314, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨314, by decide⟩ i)
      (CT755Cell26.leafHi ⟨314, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4936 (main, cell 26 pos 317): `deltaX > 0` on the leaf box. -/
theorem dxp_4936 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨317, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨317, by decide⟩ i)
      (CT755Cell26.leafHi ⟨317, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨317, by decide⟩ i)
      (CT755Cell26.leafHi ⟨317, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4937 (main, cell 26 pos 318): `deltaX > 0` on the leaf box. -/
theorem dxp_4937 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨318, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨318, by decide⟩ i)
      (CT755Cell26.leafHi ⟨318, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨318, by decide⟩ i)
      (CT755Cell26.leafHi ⟨318, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4939 (main, cell 26 pos 320): `deltaX > 0` on the leaf box. -/
theorem dxp_4939 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨320, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨320, by decide⟩ i)
      (CT755Cell26.leafHi ⟨320, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨320, by decide⟩ i)
      (CT755Cell26.leafHi ⟨320, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4941 (main, cell 26 pos 322): `deltaX > 0` on the leaf box. -/
theorem dxp_4941 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨322, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨322, by decide⟩ i)
      (CT755Cell26.leafHi ⟨322, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨322, by decide⟩ i)
      (CT755Cell26.leafHi ⟨322, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4966 (main, cell 26 pos 347): `deltaX > 0` on the leaf box. -/
theorem dxp_4966 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨347, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨347, by decide⟩ i)
      (CT755Cell26.leafHi ⟨347, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨347, by decide⟩ i)
      (CT755Cell26.leafHi ⟨347, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4968 (main, cell 26 pos 349): `deltaX > 0` on the leaf box. -/
theorem dxp_4968 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨349, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨349, by decide⟩ i)
      (CT755Cell26.leafHi ⟨349, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨349, by decide⟩ i)
      (CT755Cell26.leafHi ⟨349, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4972 (main, cell 26 pos 353): `deltaX > 0` on the leaf box. -/
theorem dxp_4972 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨353, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨353, by decide⟩ i)
      (CT755Cell26.leafHi ⟨353, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨353, by decide⟩ i)
      (CT755Cell26.leafHi ⟨353, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4973 (main, cell 26 pos 354): `deltaX > 0` on the leaf box. -/
theorem dxp_4973 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨354, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨354, by decide⟩ i)
      (CT755Cell26.leafHi ⟨354, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨354, by decide⟩ i)
      (CT755Cell26.leafHi ⟨354, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4976 (main, cell 26 pos 357): `deltaX > 0` on the leaf box. -/
theorem dxp_4976 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨357, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨357, by decide⟩ i)
      (CT755Cell26.leafHi ⟨357, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨357, by decide⟩ i)
      (CT755Cell26.leafHi ⟨357, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4977 (main, cell 26 pos 358): `deltaX > 0` on the leaf box. -/
theorem dxp_4977 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨358, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨358, by decide⟩ i)
      (CT755Cell26.leafHi ⟨358, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨358, by decide⟩ i)
      (CT755Cell26.leafHi ⟨358, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4987 (main, cell 26 pos 368): `deltaX > 0` on the leaf box. -/
theorem dxp_4987 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨368, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨368, by decide⟩ i)
      (CT755Cell26.leafHi ⟨368, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨368, by decide⟩ i)
      (CT755Cell26.leafHi ⟨368, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4988 (main, cell 26 pos 369): `deltaX > 0` on the leaf box. -/
theorem dxp_4988 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨369, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨369, by decide⟩ i)
      (CT755Cell26.leafHi ⟨369, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨369, by decide⟩ i)
      (CT755Cell26.leafHi ⟨369, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4994 (main, cell 26 pos 375): `deltaX > 0` on the leaf box. -/
theorem dxp_4994 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨375, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨375, by decide⟩ i)
      (CT755Cell26.leafHi ⟨375, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨375, by decide⟩ i)
      (CT755Cell26.leafHi ⟨375, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4996 (main, cell 26 pos 377): `deltaX > 0` on the leaf box. -/
theorem dxp_4996 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨377, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨377, by decide⟩ i)
      (CT755Cell26.leafHi ⟨377, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨377, by decide⟩ i)
      (CT755Cell26.leafHi ⟨377, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5000 (main, cell 26 pos 381): `deltaX > 0` on the leaf box. -/
theorem dxp_5000 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨381, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨381, by decide⟩ i)
      (CT755Cell26.leafHi ⟨381, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨381, by decide⟩ i)
      (CT755Cell26.leafHi ⟨381, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5005 (main, cell 26 pos 386): `deltaX > 0` on the leaf box. -/
theorem dxp_5005 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨386, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨386, by decide⟩ i)
      (CT755Cell26.leafHi ⟨386, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨386, by decide⟩ i)
      (CT755Cell26.leafHi ⟨386, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5009 (main, cell 26 pos 390): `deltaX > 0` on the leaf box. -/
theorem dxp_5009 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨390, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨390, by decide⟩ i)
      (CT755Cell26.leafHi ⟨390, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨390, by decide⟩ i)
      (CT755Cell26.leafHi ⟨390, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5010 (main, cell 26 pos 391): `deltaX > 0` on the leaf box. -/
theorem dxp_5010 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨391, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨391, by decide⟩ i)
      (CT755Cell26.leafHi ⟨391, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨391, by decide⟩ i)
      (CT755Cell26.leafHi ⟨391, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5013 (main, cell 26 pos 394): `deltaX > 0` on the leaf box. -/
theorem dxp_5013 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨394, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨394, by decide⟩ i)
      (CT755Cell26.leafHi ⟨394, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨394, by decide⟩ i)
      (CT755Cell26.leafHi ⟨394, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5039 (main, cell 26 pos 420): `deltaX > 0` on the leaf box. -/
theorem dxp_5039 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨420, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨420, by decide⟩ i)
      (CT755Cell26.leafHi ⟨420, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨420, by decide⟩ i)
      (CT755Cell26.leafHi ⟨420, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5042 (main, cell 26 pos 423): `deltaX > 0` on the leaf box. -/
theorem dxp_5042 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨423, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨423, by decide⟩ i)
      (CT755Cell26.leafHi ⟨423, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨423, by decide⟩ i)
      (CT755Cell26.leafHi ⟨423, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5045 (main, cell 26 pos 426): `deltaX > 0` on the leaf box. -/
theorem dxp_5045 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨426, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨426, by decide⟩ i)
      (CT755Cell26.leafHi ⟨426, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨426, by decide⟩ i)
      (CT755Cell26.leafHi ⟨426, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5046 (main, cell 26 pos 427): `deltaX > 0` on the leaf box. -/
theorem dxp_5046 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨427, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨427, by decide⟩ i)
      (CT755Cell26.leafHi ⟨427, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨427, by decide⟩ i)
      (CT755Cell26.leafHi ⟨427, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5048 (main, cell 26 pos 429): `deltaX > 0` on the leaf box. -/
theorem dxp_5048 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨429, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨429, by decide⟩ i)
      (CT755Cell26.leafHi ⟨429, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨429, by decide⟩ i)
      (CT755Cell26.leafHi ⟨429, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5050 (main, cell 26 pos 431): `deltaX > 0` on the leaf box. -/
theorem dxp_5050 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨431, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨431, by decide⟩ i)
      (CT755Cell26.leafHi ⟨431, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨431, by decide⟩ i)
      (CT755Cell26.leafHi ⟨431, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5052 (main, cell 26 pos 433): `deltaX > 0` on the leaf box. -/
theorem dxp_5052 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨433, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨433, by decide⟩ i)
      (CT755Cell26.leafHi ⟨433, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨433, by decide⟩ i)
      (CT755Cell26.leafHi ⟨433, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5053 (main, cell 26 pos 434): `deltaX > 0` on the leaf box. -/
theorem dxp_5053 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨434, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨434, by decide⟩ i)
      (CT755Cell26.leafHi ⟨434, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨434, by decide⟩ i)
      (CT755Cell26.leafHi ⟨434, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5054 (main, cell 26 pos 435): `deltaX > 0` on the leaf box. -/
theorem dxp_5054 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨435, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨435, by decide⟩ i)
      (CT755Cell26.leafHi ⟨435, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨435, by decide⟩ i)
      (CT755Cell26.leafHi ⟨435, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5056 (main, cell 26 pos 437): `deltaX > 0` on the leaf box. -/
theorem dxp_5056 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨437, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨437, by decide⟩ i)
      (CT755Cell26.leafHi ⟨437, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨437, by decide⟩ i)
      (CT755Cell26.leafHi ⟨437, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5058 (main, cell 26 pos 439): `deltaX > 0` on the leaf box. -/
theorem dxp_5058 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨439, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨439, by decide⟩ i)
      (CT755Cell26.leafHi ⟨439, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨439, by decide⟩ i)
      (CT755Cell26.leafHi ⟨439, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5060 (main, cell 26 pos 441): `deltaX > 0` on the leaf box. -/
theorem dxp_5060 (x : Fin 6 → ℝ)
    (hx : (CT755Cell26.leafB ⟨441, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell26.leafLo ⟨441, by decide⟩ i)
      (CT755Cell26.leafHi ⟨441, by decide⟩ i))
    (fun i => halfQ (CT755Cell26.leafLo ⟨441, by decide⟩ i)
      (CT755Cell26.leafHi ⟨441, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- The cell leaves as one dispatch. -/
theorem all_leaves (j : Fin 442) : ∀ x : Fin 6 → ℝ,
    (CT755Cell26.leafB j).mem x → SB755.P x := by
  intro x hx
  fin_cases j
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨0, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨0, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4619.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨1, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨1, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B1.L4620.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨2, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨2, by decide⟩ i)
        (hx i).1)
      (dxp_4621 x hx)
      (P2LmainB90.L4621.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨3, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨3, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4622.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨4, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨4, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4623.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨5, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨5, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B1.L4624.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨6, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨6, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4625.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨7, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨7, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4626.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨8, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨8, by decide⟩ i)
        (hx i).1)
      (dxp_4627 x hx)
      (P2LmainB90.L4627.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨9, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨9, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4628.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨10, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨10, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4629.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨11, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨11, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4630.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨12, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨12, by decide⟩ i)
        (hx i).1)
      (dxp_4631 x hx)
      (P2LmainB90.L4631.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨13, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨13, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4632.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨14, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨14, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4633.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨15, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨15, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4634.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨16, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨16, by decide⟩ i)
        (hx i).1)
      (dxp_4635 x hx)
      (P2LmainB90.L4635.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨17, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨17, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4636.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨18, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨18, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4637.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨19, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨19, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4638.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨20, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨20, by decide⟩ i)
        (hx i).1)
      (dxp_4639 x hx)
      (P2LmainB90.L4639.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨21, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨21, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4640.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨22, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨22, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4641.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨23, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨23, by decide⟩ i)
        (hx i).1)
      (dxp_4642 x hx)
      (P2LmainB90.L4642.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨24, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨24, by decide⟩ i)
        (hx i).1)
      (dxp_4643 x hx)
      (P2LmainB90.L4643.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨25, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨25, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4644.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨26, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨26, by decide⟩ i)
        (hx i).1)
      (dxp_4645 x hx)
      (P2LmainB90.L4645.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨27, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨27, by decide⟩ i)
        (hx i).1)
      (dxp_4646 x hx)
      (P2LmainB90.L4646.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨28, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨28, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4647.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨29, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨29, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4648.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨30, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨30, by decide⟩ i)
        (hx i).1)
      (dxp_4649 x hx)
      (P2LmainB90.L4649.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨31, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨31, by decide⟩ i)
        (hx i).1)
      (dxp_4650 x hx)
      (P2LmainB90.L4650.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨32, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨32, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4651.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨33, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨33, by decide⟩ i)
        (hx i).1)
      (dxp_4652 x hx)
      (P2LmainB90.L4652.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨34, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨34, by decide⟩ i)
        (hx i).1)
      (dxp_4653 x hx)
      (P2LmainB90.L4653.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨35, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨35, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4654.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨36, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨36, by decide⟩ i)
        (hx i).1)
      (dxp_4655 x hx)
      (P2LmainB91.L4655.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨37, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨37, by decide⟩ i)
        (hx i).1)
      (dxp_4656 x hx)
      (P2LmainB91.L4656.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨38, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨38, by decide⟩ i)
        (hx i).1)
      (dxp_4657 x hx)
      (P2LmainB91.L4657.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨39, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨39, by decide⟩ i)
        (hx i).1)
      (dxp_4658 x hx)
      (P2LmainB91.L4658.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨40, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨40, by decide⟩ i)
        (hx i).1)
      (dxp_4659 x hx)
      (P2LmainB91.L4659.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨41, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨41, by decide⟩ i)
        (hx i).1)
      (dxp_4660 x hx)
      (P2LmainB91.L4660.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨42, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨42, by decide⟩ i)
        (hx i).1)
      (dxp_4661 x hx)
      (P2LmainB91.L4661.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨43, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨43, by decide⟩ i)
        (hx i).1)
      (dxp_4662 x hx)
      (P2LmainB91.L4662.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨44, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨44, by decide⟩ i)
        (hx i).1)
      (dxp_4663 x hx)
      (P2LmainB91.L4663.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨45, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨45, by decide⟩ i)
        (hx i).1)
      (dxp_4664 x hx)
      (P2LmainB91.L4664.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨46, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨46, by decide⟩ i)
        (hx i).1)
      (dxp_4665 x hx)
      (P2LmainB91.L4665.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨47, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨47, by decide⟩ i)
        (hx i).1)
      (dxp_4666 x hx)
      (P2LmainB91.L4666.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨48, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨48, by decide⟩ i)
        (hx i).1)
      (dxp_4667 x hx)
      (P2LmainB91.L4667.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨49, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨49, by decide⟩ i)
        (hx i).1)
      (dxp_4668 x hx)
      (P2LmainB91.L4668.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨50, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨50, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4669.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨51, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨51, by decide⟩ i)
        (hx i).1)
      (dxp_4670 x hx)
      (P2LmainB91.L4670.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨52, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨52, by decide⟩ i)
        (hx i).1)
      (dxp_4671 x hx)
      (P2LmainB91.L4671.target_pos x hx)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨53, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨53, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B1.L4672.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨54, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨54, by decide⟩ i)
        (hx i).1)
      (dxp_4673 x hx)
      (P2LmainB91.L4673.target_pos x hx)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨55, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨55, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B1.L4674.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨56, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨56, by decide⟩ i)
        (hx i).1)
      (dxp_4675 x hx)
      (P2LmainB91.L4675.target_pos x hx)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨57, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨57, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B1.L4676.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨58, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨58, by decide⟩ i)
        (hx i).1)
      (dxp_4677 x hx)
      (P2LmainB91.L4677.target_pos x hx)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨59, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨59, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B1.L4678.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨60, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨60, by decide⟩ i)
        (hx i).1)
      (dxp_4679 x hx)
      (P2LmainB91.L4679.target_pos x hx)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨61, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨61, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B1.L4680.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨62, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨62, by decide⟩ i)
        (hx i).1)
      (dxp_4681 x hx)
      (P2LmainB91.L4681.target_pos x hx)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨63, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨63, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B1.L4682.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨64, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨64, by decide⟩ i)
        (hx i).1)
      (dxp_4683 x hx)
      (P2LmainB91.L4683.target_pos x hx)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨65, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨65, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B1.L4684.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨66, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨66, by decide⟩ i)
        (hx i).1)
      (dxp_4685 x hx)
      (P2LmainB91.L4685.target_pos x hx)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨67, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨67, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B1.L4686.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨68, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨68, by decide⟩ i)
        (hx i).1)
      (dxp_4687 x hx)
      (P2LmainB91.L4687.target_pos x hx)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨69, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨69, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B1.L4688.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨70, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨70, by decide⟩ i)
        (hx i).1)
      (dxp_4689 x hx)
      (P2LmainB91.L4689.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨71, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨71, by decide⟩ i)
        (hx i).1)
      (dxp_4690 x hx)
      (P2LmainB92.L4690.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨72, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨72, by decide⟩ i)
        (hx i).1)
      (dxp_4691 x hx)
      (P2LmainB92.L4691.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨73, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨73, by decide⟩ i)
        (hx i).1)
      (dxp_4692 x hx)
      (P2LmainB92.L4692.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨74, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨74, by decide⟩ i)
        (hx i).1)
      (dxp_4693 x hx)
      (P2LmainB92.L4693.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨75, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨75, by decide⟩ i)
        (hx i).1)
      (dxp_4694 x hx)
      (P2LmainB92.L4694.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨76, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨76, by decide⟩ i)
        (hx i).1)
      (dxp_4695 x hx)
      (P2LmainB92.L4695.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨77, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨77, by decide⟩ i)
        (hx i).1)
      (dxp_4696 x hx)
      (P2LmainB92.L4696.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨78, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨78, by decide⟩ i)
        (hx i).1)
      (dxp_4697 x hx)
      (P2LmainB92.L4697.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨79, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨79, by decide⟩ i)
        (hx i).1)
      (dxp_4698 x hx)
      (P2LmainB92.L4698.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨80, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨80, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4699.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨81, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨81, by decide⟩ i)
        (hx i).1)
      (dxp_4700 x hx)
      (P2LmainB92.L4700.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨82, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨82, by decide⟩ i)
        (hx i).1)
      (dxp_4701 x hx)
      (P2LmainB92.L4701.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨83, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨83, by decide⟩ i)
        (hx i).1)
      (dxp_4702 x hx)
      (P2LmainB92.L4702.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨84, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨84, by decide⟩ i)
        (hx i).1)
      (dxp_4703 x hx)
      (P2LmainB92.L4703.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨85, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨85, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4704.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨86, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨86, by decide⟩ i)
        (hx i).1)
      (dxp_4705 x hx)
      (P2LmainB92.L4705.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨87, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨87, by decide⟩ i)
        (hx i).1)
      (dxp_4706 x hx)
      (P2LmainB92.L4706.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨88, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨88, by decide⟩ i)
        (hx i).1)
      (dxp_4707 x hx)
      (P2LmainB92.L4707.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨89, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨89, by decide⟩ i)
        (hx i).1)
      (dxp_4708 x hx)
      (P2LmainB92.L4708.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨90, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨90, by decide⟩ i)
        (hx i).1)
      (dxp_4709 x hx)
      (P2LmainB92.L4709.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨91, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨91, by decide⟩ i)
        (hx i).1)
      (dxp_4710 x hx)
      (P2LmainB92.L4710.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨92, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨92, by decide⟩ i)
        (hx i).1)
      (dxp_4711 x hx)
      (P2LmainB92.L4711.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨93, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨93, by decide⟩ i)
        (hx i).1)
      (dxp_4712 x hx)
      (P2LmainB92.L4712.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨94, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨94, by decide⟩ i)
        (hx i).1)
      (dxp_4713 x hx)
      (P2LmainB92.L4713.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨95, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨95, by decide⟩ i)
        (hx i).1)
      (dxp_4714 x hx)
      (P2LmainB92.L4714.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨96, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨96, by decide⟩ i)
        (hx i).1)
      (dxp_4715 x hx)
      (P2LmainB92.L4715.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨97, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨97, by decide⟩ i)
        (hx i).1)
      (dxp_4716 x hx)
      (P2LmainB92.L4716.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨98, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨98, by decide⟩ i)
        (hx i).1)
      (dxp_4717 x hx)
      (P2LmainB93.L4717.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨99, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨99, by decide⟩ i)
        (hx i).1)
      (dxp_4718 x hx)
      (P2LmainB93.L4718.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨100, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨100, by decide⟩ i)
        (hx i).1)
      (dxp_4719 x hx)
      (P2LmainB93.L4719.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨101, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨101, by decide⟩ i)
        (hx i).1)
      (dxp_4720 x hx)
      (P2LmainB93.L4720.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨102, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨102, by decide⟩ i)
        (hx i).1)
      (dxp_4721 x hx)
      (P2LmainB93.L4721.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨103, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨103, by decide⟩ i)
        (hx i).1)
      (dxp_4722 x hx)
      (P2LmainB93.L4722.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨104, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨104, by decide⟩ i)
        (hx i).1)
      (dxp_4723 x hx)
      (P2LmainB93.L4723.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨105, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨105, by decide⟩ i)
        (hx i).1)
      (dxp_4724 x hx)
      (P2LmainB93.L4724.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨106, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨106, by decide⟩ i)
        (hx i).1)
      (dxp_4725 x hx)
      (P2LmainB93.L4725.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨107, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨107, by decide⟩ i)
        (hx i).1)
      (dxp_4726 x hx)
      (P2LmainB93.L4726.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨108, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨108, by decide⟩ i)
        (hx i).1)
      (dxp_4727 x hx)
      (P2LmainB93.L4727.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨109, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨109, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4728.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L4729.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨111, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨111, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4730.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L4731.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨113, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨113, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4732.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L4733.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨115, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨115, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4734.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨116, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨116, by decide⟩ i)
        (hx i).1)
      (dxp_4735 x hx)
      (P2LmainB93.L4735.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L4736.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L4737.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨119, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨119, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4738.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨120, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨120, by decide⟩ i)
        (hx i).1)
      (dxp_4739 x hx)
      (P2LmainB93.L4739.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L4740.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L4741.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨123, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨123, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4742.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨124, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨124, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B2.L4743.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨125, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨125, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4744.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L4745.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨127, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨127, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B2.L4746.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L4747.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨129, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨129, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4748.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨130, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨130, by decide⟩ i)
        (hx i).1)
      (dxp_4749 x hx)
      (P2LmainB93.L4749.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L4750.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L4751.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨133, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨133, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4752.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨134, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨134, by decide⟩ i)
        (hx i).1)
      (dxp_4753 x hx)
      (P2LmainB93.L4753.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L4754.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L4755.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨137, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨137, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4756.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨138, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨138, by decide⟩ i)
        (hx i).1)
      (dxp_4757 x hx)
      (P2LmainB93.L4757.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨139, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨139, by decide⟩ i)
        (hx i).1)
      (dxp_4758 x hx)
      (P2LmainB93.L4758.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L4759.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L4760.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨142, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨142, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4761.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨143, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨143, by decide⟩ i)
        (hx i).1)
      (dxp_4762 x hx)
      (P2LmainB93.L4762.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨144, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨144, by decide⟩ i)
        (hx i).1)
      (dxp_4763 x hx)
      (P2LmainB93.L4763.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L4764.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L4765.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨147, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨147, by decide⟩ i)
        (hx i).1)
      (dxp_4766 x hx)
      (P2LmainB93.L4766.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L4767.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L4768.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨150, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨150, by decide⟩ i)
        (hx i).1)
      (dxp_4769 x hx)
      (P2LmainB93.L4769.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L4770.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨152, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨152, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4771.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨153, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨153, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4772.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨154, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨154, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4773.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨155, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨155, by decide⟩ i)
        (hx i).1)
      (dxp_4774 x hx)
      (P2LmainB93.L4774.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨156, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨156, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4775.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨157, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨157, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4776.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨158, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨158, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4777.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨159, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨159, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4778.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨160, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨160, by decide⟩ i)
        (hx i).1)
      (dxp_4779 x hx)
      (P2LmainB93.L4779.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨161, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨161, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4780.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨162, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨162, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4781.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨163, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨163, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4782.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨164, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨164, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4783.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨165, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨165, by decide⟩ i)
        (hx i).1)
      (dxp_4784 x hx)
      (P2LmainB93.L4784.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨166, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨166, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4785.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨167, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨167, by decide⟩ i)
        (hx i).1)
      (dxp_4786 x hx)
      (P2LmainB93.L4786.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨168, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨168, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4787.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨169, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨169, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4788.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨170, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨170, by decide⟩ i)
        (hx i).1)
      (dxp_4789 x hx)
      (P2LmainB94.L4789.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨171, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨171, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4790.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨172, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨172, by decide⟩ i)
        (hx i).1)
      (dxp_4791 x hx)
      (P2LmainB94.L4791.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨173, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨173, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4792.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨174, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨174, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4793.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨175, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨175, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B2.L4794.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨176, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨176, by decide⟩ i)
        (hx i).1)
      (dxp_4795 x hx)
      (P2LmainB94.L4795.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨177, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨177, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4796.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨178, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨178, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B2.L4797.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨179, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨179, by decide⟩ i)
        (hx i).1)
      (dxp_4798 x hx)
      (P2LmainB94.L4798.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨180, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨180, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4799.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨181, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨181, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B2.L4800.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨182, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨182, by decide⟩ i)
        (hx i).1)
      (dxp_4801 x hx)
      (P2LmainB94.L4801.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨183, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨183, by decide⟩ i)
        (hx i).1)
      (dxp_4802 x hx)
      (P2LmainB94.L4802.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨184, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨184, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4803.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨185, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨185, by decide⟩ i)
        (hx i).1)
      (dxp_4804 x hx)
      (P2LmainB94.L4804.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨186, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨186, by decide⟩ i)
        (hx i).1)
      (dxp_4805 x hx)
      (P2LmainB94.L4805.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨187, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨187, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4806.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨188, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨188, by decide⟩ i)
        (hx i).1)
      (dxp_4807 x hx)
      (P2LmainB94.L4807.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨189, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨189, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4808.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨190, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨190, by decide⟩ i)
        (hx i).1)
      (dxp_4809 x hx)
      (P2LmainB94.L4809.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨191, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨191, by decide⟩ i)
        (hx i).1)
      (dxp_4810 x hx)
      (P2LmainB94.L4810.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨192, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨192, by decide⟩ i)
        (hx i).1)
      (dxp_4811 x hx)
      (P2LmainB94.L4811.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨193, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨193, by decide⟩ i)
        (hx i).1)
      (dxp_4812 x hx)
      (P2LmainB94.L4812.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨194, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨194, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4813.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨195, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨195, by decide⟩ i)
        (hx i).1)
      (dxp_4814 x hx)
      (P2LmainB94.L4814.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨196, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨196, by decide⟩ i)
        (hx i).1)
      (dxp_4815 x hx)
      (P2LmainB94.L4815.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨197, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨197, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4816.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨198, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨198, by decide⟩ i)
        (hx i).1)
      (dxp_4817 x hx)
      (P2LmainB94.L4817.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨199, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨199, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4818.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨200, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨200, by decide⟩ i)
        (hx i).1)
      (dxp_4819 x hx)
      (P2LmainB94.L4819.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨201, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨201, by decide⟩ i)
        (hx i).1)
      (dxp_4820 x hx)
      (P2LmainB94.L4820.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨202, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨202, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4821.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨203, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨203, by decide⟩ i)
        (hx i).1)
      (dxp_4822 x hx)
      (P2LmainB94.L4822.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨204, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨204, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4823.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨205, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨205, by decide⟩ i)
        (hx i).1)
      (dxp_4824 x hx)
      (P2LmainB94.L4824.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨206, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨206, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4825.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨207, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨207, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4826.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨208, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨208, by decide⟩ i)
        (hx i).1)
      (dxp_4827 x hx)
      (P2LmainB94.L4827.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨209, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨209, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4828.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨210, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨210, by decide⟩ i)
        (hx i).1)
      (dxp_4829 x hx)
      (P2LmainB94.L4829.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨211, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨211, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4830.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨212, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨212, by decide⟩ i)
        (hx i).1)
      (dxp_4831 x hx)
      (P2LmainB94.L4831.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨213, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨213, by decide⟩ i)
        (hx i).1)
      (dxp_4832 x hx)
      (P2LmainB94.L4832.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨214, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨214, by decide⟩ i)
        (hx i).1)
      (dxp_4833 x hx)
      (P2LmainB94.L4833.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨215, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨215, by decide⟩ i)
        (hx i).1)
      (dxp_4834 x hx)
      (P2LmainB95.L4834.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨216, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨216, by decide⟩ i)
        (hx i).1)
      (dxp_4835 x hx)
      (P2LmainB95.L4835.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨217, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨217, by decide⟩ i)
        (hx i).1)
      (dxp_4836 x hx)
      (P2LmainB95.L4836.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨218, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨218, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4837.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨219, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨219, by decide⟩ i)
        (hx i).1)
      (dxp_4838 x hx)
      (P2LmainB95.L4838.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨220, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨220, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4839.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨221, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨221, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4840.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨222, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨222, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4841.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨223, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨223, by decide⟩ i)
        (hx i).1)
      (dxp_4842 x hx)
      (P2LmainB95.L4842.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨224, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨224, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4843.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨225, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨225, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4844.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨226, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨226, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4845.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨227, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨227, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4846.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨228, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨228, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4847.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨229, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨229, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4848.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨230, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨230, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4849.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨231, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨231, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4850.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨232, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨232, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B2.L4851.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨233, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨233, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4852.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨234, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨234, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4853.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨235, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨235, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4854.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨236, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨236, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B2.L4855.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨237, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨237, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4856.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨238, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨238, by decide⟩ i)
        (hx i).1)
      (dxp_4857 x hx)
      (P2LmainB95.L4857.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨239, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨239, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4858.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨240, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨240, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4859.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨241, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨241, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4860.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨242, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨242, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4861.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨243, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨243, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4862.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨244, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨244, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4863.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨245, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨245, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4864.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨246, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨246, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4865.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨247, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨247, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4866.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨248, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨248, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4867.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨249, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨249, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4868.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨250, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨250, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4869.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨251, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨251, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4870.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨252, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨252, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4871.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨253, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨253, by decide⟩ i)
        (hx i).1)
      (dxp_4872 x hx)
      (P2LmainB95.L4872.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨254, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨254, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4873.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨255, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨255, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4874.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨256, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨256, by decide⟩ i)
        (hx i).1)
      (dxp_4875 x hx)
      (P2LmainB95.L4875.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨257, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨257, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4876.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨258, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨258, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4877.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨259, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨259, by decide⟩ i)
        (hx i).1)
      (dxp_4878 x hx)
      (P2LmainB95.L4878.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨260, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨260, by decide⟩ i)
        (hx i).1)
      (dxp_4879 x hx)
      (P2LmainB95.L4879.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨261, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨261, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4880.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨262, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨262, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4881.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨263, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨263, by decide⟩ i)
        (hx i).1)
      (dxp_4882 x hx)
      (P2LmainB95.L4882.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨264, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨264, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4883.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨265, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨265, by decide⟩ i)
        (hx i).1)
      (dxp_4884 x hx)
      (P2LmainB95.L4884.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨266, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨266, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4885.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨267, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨267, by decide⟩ i)
        (hx i).1)
      (dxp_4886 x hx)
      (P2LmainB95.L4886.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨268, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨268, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4887.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨269, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨269, by decide⟩ i)
        (hx i).1)
      (dxp_4888 x hx)
      (P2LmainB95.L4888.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨270, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨270, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4889.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨271, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨271, by decide⟩ i)
        (hx i).1)
      (dxp_4890 x hx)
      (P2LmainB95.L4890.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨272, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨272, by decide⟩ i)
        (hx i).1)
      (dxp_4891 x hx)
      (P2LmainB95.L4891.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨273, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨273, by decide⟩ i)
        (hx i).1)
      (dxp_4892 x hx)
      (P2LmainB95.L4892.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨274, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨274, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4893.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨275, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨275, by decide⟩ i)
        (hx i).1)
      (dxp_4894 x hx)
      (P2LmainB95.L4894.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨276, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨276, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4895.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨277, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨277, by decide⟩ i)
        (hx i).1)
      (dxp_4896 x hx)
      (P2LmainB95.L4896.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨278, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨278, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4897.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨279, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨279, by decide⟩ i)
        (hx i).1)
      (dxp_4898 x hx)
      (P2LmainB95.L4898.target_pos x hx)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨280, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨280, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B2.L4899.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L4900.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨282, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨282, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4901.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L4902.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨284, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨284, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4903.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L4904.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L4905.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨287, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨287, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4906.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨288, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨288, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B2.L4907.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨289, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨289, by decide⟩ i)
        (hx i).1)
      (dxp_4908 x hx)
      (P2LmainB95.L4908.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨290, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨290, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4909.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L4910.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L4911.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨293, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨293, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4912.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨294, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨294, by decide⟩ i)
        (hx i).1)
      (dxp_4913 x hx)
      (P2LmainB95.L4913.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨295, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨295, by decide⟩ i)
        (hx i).1)
      (dxp_4914 x hx)
      (P2LmainB95.L4914.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L4915.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨297, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨297, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4916.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨298, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨298, by decide⟩ i)
        (hx i).1)
      (dxp_4917 x hx)
      (P2LmainB95.L4917.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨299, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨299, by decide⟩ i)
        (hx i).1)
      (dxp_4918 x hx)
      (P2LmainB95.L4918.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L4919.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨301, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨301, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B2.L4920.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L4921.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨303, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨303, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B2.L4922.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨304, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨304, by decide⟩ i)
        (hx i).1)
      (dxp_4923 x hx)
      (P2LmainB96.L4923.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨305, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨305, by decide⟩ i)
        (hx i).1)
      (dxp_4924 x hx)
      (P2LmainB96.L4924.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L4925.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨307, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨307, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B2.L4926.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨308, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨308, by decide⟩ i)
        (hx i).1)
      (dxp_4927 x hx)
      (P2LmainB96.L4927.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨309, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨309, by decide⟩ i)
        (hx i).1)
      (dxp_4928 x hx)
      (P2LmainB96.L4928.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L4929.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L4930.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨312, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨312, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B2.L4931.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨313, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨313, by decide⟩ i)
        (hx i).1)
      (dxp_4932 x hx)
      (P2LmainB96.L4932.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨314, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨314, by decide⟩ i)
        (hx i).1)
      (dxp_4933 x hx)
      (P2LmainB96.L4933.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L4934.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨316, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨316, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B2.L4935.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨317, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨317, by decide⟩ i)
        (hx i).1)
      (dxp_4936 x hx)
      (P2LmainB96.L4936.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨318, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨318, by decide⟩ i)
        (hx i).1)
      (dxp_4937 x hx)
      (P2LmainB96.L4937.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L4938.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨320, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨320, by decide⟩ i)
        (hx i).1)
      (dxp_4939 x hx)
      (P2LmainB96.L4939.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L4940.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨322, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨322, by decide⟩ i)
        (hx i).1)
      (dxp_4941 x hx)
      (P2LmainB96.L4941.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L4942.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨324, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨324, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4943.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L4944.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨326, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨326, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4945.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨327, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨327, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B2.L4946.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L4947.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨329, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨329, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4948.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨330, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨330, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4949.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨331, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨331, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4950.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L4951.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L4952.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨334, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨334, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4953.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨335, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨335, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B2.L4954.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨336, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨336, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4955.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L4956.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨338, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨338, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B2.L4957.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L4958.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨340, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨340, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4959.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨341, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨341, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B2.L4960.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨342, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨342, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4961.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L4962.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨344, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨344, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B2.L4963.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L4964.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨346, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨346, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B2.L4965.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨347, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨347, by decide⟩ i)
        (hx i).1)
      (dxp_4966 x hx)
      (P2LmainB96.L4966.target_pos x hx)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨348, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨348, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B2.L4967.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨349, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨349, by decide⟩ i)
        (hx i).1)
      (dxp_4968 x hx)
      (P2LmainB96.L4968.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L4969.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨351, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨351, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B2.L4970.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L4971.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨353, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨353, by decide⟩ i)
        (hx i).1)
      (dxp_4972 x hx)
      (P2LmainB96.L4972.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨354, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨354, by decide⟩ i)
        (hx i).1)
      (dxp_4973 x hx)
      (P2LmainB96.L4973.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L4974.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L4975.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨357, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨357, by decide⟩ i)
        (hx i).1)
      (dxp_4976 x hx)
      (P2LmainB96.L4976.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨358, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨358, by decide⟩ i)
        (hx i).1)
      (dxp_4977 x hx)
      (P2LmainB96.L4977.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L4978.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨360, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨360, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B2.L4979.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L4980.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨362, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨362, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4981.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨363, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨363, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4982.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L4983.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨365, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨365, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4984.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L4985.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨367, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨367, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4986.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨368, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨368, by decide⟩ i)
        (hx i).1)
      (dxp_4987 x hx)
      (P2LmainB96.L4987.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨369, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨369, by decide⟩ i)
        (hx i).1)
      (dxp_4988 x hx)
      (P2LmainB96.L4988.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨370, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨370, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4989.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L4990.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨372, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨372, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B2.L4991.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L4992.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨374, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨374, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B2.L4993.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨375, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨375, by decide⟩ i)
        (hx i).1)
      (dxp_4994 x hx)
      (P2LmainB96.L4994.target_pos x hx)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨376, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨376, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B2.L4995.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨377, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨377, by decide⟩ i)
        (hx i).1)
      (dxp_4996 x hx)
      (P2LmainB96.L4996.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L4997.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨379, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨379, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4998.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨380, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨380, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B2.L4999.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨381, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨381, by decide⟩ i)
        (hx i).1)
      (dxp_5000 x hx)
      (P2LmainB96.L5000.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5001.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5002.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨384, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨384, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L5003.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨385, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨385, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B2.L5004.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨386, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨386, by decide⟩ i)
        (hx i).1)
      (dxp_5005 x hx)
      (P2LmainB96.L5005.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨387, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨387, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L5006.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5007.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5008.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨390, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨390, by decide⟩ i)
        (hx i).1)
      (dxp_5009 x hx)
      (P2LmainB96.L5009.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨391, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨391, by decide⟩ i)
        (hx i).1)
      (dxp_5010 x hx)
      (P2LmainB96.L5010.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5011.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨393, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨393, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L5012.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨394, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨394, by decide⟩ i)
        (hx i).1)
      (dxp_5013 x hx)
      (P2LmainB96.L5013.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5014.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨396, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨396, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L5015.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨397, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨397, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L5016.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨398, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨398, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L5017.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨399, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨399, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L5018.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨400, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨400, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L5019.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨401, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨401, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L5020.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨402, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨402, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L5021.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨403, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨403, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L5022.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨404, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨404, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B2.L5023.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨405, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨405, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L5024.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨406, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨406, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L5025.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨407, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨407, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L5026.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨408, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨408, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B2.L5027.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨409, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨409, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L5028.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨410, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨410, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B2.L5029.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨411, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨411, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L5030.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨412, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨412, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L5031.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨413, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨413, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L5032.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨414, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨414, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B2.L5033.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨415, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨415, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L5034.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨416, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨416, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L5035.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨417, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨417, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B2.L5036.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨418, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨418, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L5037.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨419, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨419, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B2.L5038.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨420, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨420, by decide⟩ i)
        (hx i).1)
      (dxp_5039 x hx)
      (P2LmainB97.L5039.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨421, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨421, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L5040.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨422, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨422, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B2.L5041.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨423, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨423, by decide⟩ i)
        (hx i).1)
      (dxp_5042 x hx)
      (P2LmainB97.L5042.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨424, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨424, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L5043.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨425, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨425, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B2.L5044.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨426, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨426, by decide⟩ i)
        (hx i).1)
      (dxp_5045 x hx)
      (P2LmainB97.L5045.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨427, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨427, by decide⟩ i)
        (hx i).1)
      (dxp_5046 x hx)
      (P2LmainB97.L5046.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨428, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨428, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L5047.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨429, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨429, by decide⟩ i)
        (hx i).1)
      (dxp_5048 x hx)
      (P2LmainB97.L5048.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨430, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨430, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L5049.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨431, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨431, by decide⟩ i)
        (hx i).1)
      (dxp_5050 x hx)
      (P2LmainB97.L5050.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨432, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨432, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L5051.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨433, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨433, by decide⟩ i)
        (hx i).1)
      (dxp_5052 x hx)
      (P2LmainB97.L5052.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨434, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨434, by decide⟩ i)
        (hx i).1)
      (dxp_5053 x hx)
      (P2LmainB97.L5053.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨435, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨435, by decide⟩ i)
        (hx i).1)
      (dxp_5054 x hx)
      (P2LmainB97.L5054.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨436, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨436, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L5055.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨437, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨437, by decide⟩ i)
        (hx i).1)
      (dxp_5056 x hx)
      (P2LmainB97.L5056.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨438, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨438, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L5057.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨439, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨439, by decide⟩ i)
        (hx i).1)
      (dxp_5058 x hx)
      (P2LmainB97.L5058.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨440, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨440, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L5059.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell26.leafLo ⟨441, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨441, by decide⟩ i)
        (hx i).1)
      (dxp_5060 x hx)
      (P2LmainB97.L5060.target_pos x hx)

/-- **Cell cover**: the whole cell box satisfies the cover predicate. -/
theorem cell_cover (x : Fin 6 → ℝ) (hx : (SB755.cellBox 26).mem x) :
    SB755.P x :=
  CT755Cell26.coverTree_covers (fun j => all_leaves j) x hx

end

#print axioms cell_cover

end RT755Cell26
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
