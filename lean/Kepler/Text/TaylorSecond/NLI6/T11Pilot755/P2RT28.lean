/-
P2RT28 — lane `t11-222-land-w1` (2026-12-06).

Cell 28: 198 leaves (main:118, c234:7, c126:1, s45:62, s56:10).
Per-leaf disjunct dispatch + the cell cover through `CT755Cell28.coverTree`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.DeltaXTaylor
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Disj
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc126B5
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc234B2
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB102
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB103
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB104
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB105
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB106
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB107
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Ls45B2
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Ls45B3
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Ls56B4

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot755
namespace RT755Cell28

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero toQ_lt toQ_dZero)

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section

/-- Every cell leaf box has a strictly positive lower corner. -/
theorem leafLo_pos (j : Fin 198) (i : Fin 6) :
    (0 : ℚ) < ((CT755Cell28.leafLo j i).toQ) := by
  have h : (dZero.lt (CT755Cell28.leafLo j i)) = true := by
    revert j i
    decide +kernel
  have h2 := (toQ_lt dZero (CT755Cell28.leafLo j i)).mp h
  rwa [toQ_dZero] at h2

/-- Leaf 5334 (main, cell 28 pos 13): `deltaX > 0` on the leaf box. -/
theorem dxp_5334 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨13, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨13, by decide⟩ i)
      (CT755Cell28.leafHi ⟨13, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨13, by decide⟩ i)
      (CT755Cell28.leafHi ⟨13, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5340 (main, cell 28 pos 19): `deltaX > 0` on the leaf box. -/
theorem dxp_5340 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨19, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨19, by decide⟩ i)
      (CT755Cell28.leafHi ⟨19, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨19, by decide⟩ i)
      (CT755Cell28.leafHi ⟨19, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5342 (main, cell 28 pos 21): `deltaX > 0` on the leaf box. -/
theorem dxp_5342 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨21, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨21, by decide⟩ i)
      (CT755Cell28.leafHi ⟨21, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨21, by decide⟩ i)
      (CT755Cell28.leafHi ⟨21, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5344 (main, cell 28 pos 23): `deltaX > 0` on the leaf box. -/
theorem dxp_5344 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨23, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨23, by decide⟩ i)
      (CT755Cell28.leafHi ⟨23, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨23, by decide⟩ i)
      (CT755Cell28.leafHi ⟨23, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5348 (main, cell 28 pos 27): `deltaX > 0` on the leaf box. -/
theorem dxp_5348 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨27, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨27, by decide⟩ i)
      (CT755Cell28.leafHi ⟨27, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨27, by decide⟩ i)
      (CT755Cell28.leafHi ⟨27, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5350 (main, cell 28 pos 29): `deltaX > 0` on the leaf box. -/
theorem dxp_5350 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨29, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨29, by decide⟩ i)
      (CT755Cell28.leafHi ⟨29, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨29, by decide⟩ i)
      (CT755Cell28.leafHi ⟨29, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5354 (main, cell 28 pos 33): `deltaX > 0` on the leaf box. -/
theorem dxp_5354 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨33, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨33, by decide⟩ i)
      (CT755Cell28.leafHi ⟨33, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨33, by decide⟩ i)
      (CT755Cell28.leafHi ⟨33, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5356 (main, cell 28 pos 35): `deltaX > 0` on the leaf box. -/
theorem dxp_5356 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨35, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨35, by decide⟩ i)
      (CT755Cell28.leafHi ⟨35, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨35, by decide⟩ i)
      (CT755Cell28.leafHi ⟨35, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5359 (main, cell 28 pos 38): `deltaX > 0` on the leaf box. -/
theorem dxp_5359 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨38, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨38, by decide⟩ i)
      (CT755Cell28.leafHi ⟨38, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨38, by decide⟩ i)
      (CT755Cell28.leafHi ⟨38, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5360 (main, cell 28 pos 39): `deltaX > 0` on the leaf box. -/
theorem dxp_5360 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨39, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨39, by decide⟩ i)
      (CT755Cell28.leafHi ⟨39, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨39, by decide⟩ i)
      (CT755Cell28.leafHi ⟨39, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5363 (main, cell 28 pos 42): `deltaX > 0` on the leaf box. -/
theorem dxp_5363 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨42, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨42, by decide⟩ i)
      (CT755Cell28.leafHi ⟨42, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨42, by decide⟩ i)
      (CT755Cell28.leafHi ⟨42, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5364 (main, cell 28 pos 43): `deltaX > 0` on the leaf box. -/
theorem dxp_5364 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨43, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨43, by decide⟩ i)
      (CT755Cell28.leafHi ⟨43, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨43, by decide⟩ i)
      (CT755Cell28.leafHi ⟨43, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5367 (main, cell 28 pos 46): `deltaX > 0` on the leaf box. -/
theorem dxp_5367 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨46, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨46, by decide⟩ i)
      (CT755Cell28.leafHi ⟨46, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨46, by decide⟩ i)
      (CT755Cell28.leafHi ⟨46, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5368 (main, cell 28 pos 47): `deltaX > 0` on the leaf box. -/
theorem dxp_5368 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨47, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨47, by decide⟩ i)
      (CT755Cell28.leafHi ⟨47, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨47, by decide⟩ i)
      (CT755Cell28.leafHi ⟨47, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5370 (main, cell 28 pos 49): `deltaX > 0` on the leaf box. -/
theorem dxp_5370 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨49, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨49, by decide⟩ i)
      (CT755Cell28.leafHi ⟨49, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨49, by decide⟩ i)
      (CT755Cell28.leafHi ⟨49, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5371 (main, cell 28 pos 50): `deltaX > 0` on the leaf box. -/
theorem dxp_5371 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨50, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨50, by decide⟩ i)
      (CT755Cell28.leafHi ⟨50, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨50, by decide⟩ i)
      (CT755Cell28.leafHi ⟨50, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5372 (main, cell 28 pos 51): `deltaX > 0` on the leaf box. -/
theorem dxp_5372 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨51, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨51, by decide⟩ i)
      (CT755Cell28.leafHi ⟨51, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨51, by decide⟩ i)
      (CT755Cell28.leafHi ⟨51, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5374 (main, cell 28 pos 53): `deltaX > 0` on the leaf box. -/
theorem dxp_5374 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨53, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨53, by decide⟩ i)
      (CT755Cell28.leafHi ⟨53, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨53, by decide⟩ i)
      (CT755Cell28.leafHi ⟨53, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5375 (main, cell 28 pos 54): `deltaX > 0` on the leaf box. -/
theorem dxp_5375 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨54, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨54, by decide⟩ i)
      (CT755Cell28.leafHi ⟨54, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨54, by decide⟩ i)
      (CT755Cell28.leafHi ⟨54, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5379 (main, cell 28 pos 58): `deltaX > 0` on the leaf box. -/
theorem dxp_5379 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨58, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨58, by decide⟩ i)
      (CT755Cell28.leafHi ⟨58, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨58, by decide⟩ i)
      (CT755Cell28.leafHi ⟨58, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5380 (main, cell 28 pos 59): `deltaX > 0` on the leaf box. -/
theorem dxp_5380 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨59, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨59, by decide⟩ i)
      (CT755Cell28.leafHi ⟨59, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨59, by decide⟩ i)
      (CT755Cell28.leafHi ⟨59, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5383 (main, cell 28 pos 62): `deltaX > 0` on the leaf box. -/
theorem dxp_5383 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨62, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨62, by decide⟩ i)
      (CT755Cell28.leafHi ⟨62, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨62, by decide⟩ i)
      (CT755Cell28.leafHi ⟨62, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5384 (main, cell 28 pos 63): `deltaX > 0` on the leaf box. -/
theorem dxp_5384 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨63, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨63, by decide⟩ i)
      (CT755Cell28.leafHi ⟨63, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨63, by decide⟩ i)
      (CT755Cell28.leafHi ⟨63, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5386 (main, cell 28 pos 65): `deltaX > 0` on the leaf box. -/
theorem dxp_5386 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨65, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨65, by decide⟩ i)
      (CT755Cell28.leafHi ⟨65, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨65, by decide⟩ i)
      (CT755Cell28.leafHi ⟨65, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5387 (main, cell 28 pos 66): `deltaX > 0` on the leaf box. -/
theorem dxp_5387 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨66, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨66, by decide⟩ i)
      (CT755Cell28.leafHi ⟨66, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨66, by decide⟩ i)
      (CT755Cell28.leafHi ⟨66, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5389 (main, cell 28 pos 68): `deltaX > 0` on the leaf box. -/
theorem dxp_5389 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨68, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨68, by decide⟩ i)
      (CT755Cell28.leafHi ⟨68, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨68, by decide⟩ i)
      (CT755Cell28.leafHi ⟨68, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5390 (main, cell 28 pos 69): `deltaX > 0` on the leaf box. -/
theorem dxp_5390 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨69, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨69, by decide⟩ i)
      (CT755Cell28.leafHi ⟨69, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨69, by decide⟩ i)
      (CT755Cell28.leafHi ⟨69, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5392 (main, cell 28 pos 71): `deltaX > 0` on the leaf box. -/
theorem dxp_5392 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨71, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨71, by decide⟩ i)
      (CT755Cell28.leafHi ⟨71, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨71, by decide⟩ i)
      (CT755Cell28.leafHi ⟨71, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5396 (main, cell 28 pos 75): `deltaX > 0` on the leaf box. -/
theorem dxp_5396 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨75, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨75, by decide⟩ i)
      (CT755Cell28.leafHi ⟨75, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨75, by decide⟩ i)
      (CT755Cell28.leafHi ⟨75, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5398 (main, cell 28 pos 77): `deltaX > 0` on the leaf box. -/
theorem dxp_5398 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨77, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨77, by decide⟩ i)
      (CT755Cell28.leafHi ⟨77, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨77, by decide⟩ i)
      (CT755Cell28.leafHi ⟨77, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5399 (main, cell 28 pos 78): `deltaX > 0` on the leaf box. -/
theorem dxp_5399 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨78, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨78, by decide⟩ i)
      (CT755Cell28.leafHi ⟨78, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨78, by decide⟩ i)
      (CT755Cell28.leafHi ⟨78, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5400 (main, cell 28 pos 79): `deltaX > 0` on the leaf box. -/
theorem dxp_5400 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨79, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨79, by decide⟩ i)
      (CT755Cell28.leafHi ⟨79, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨79, by decide⟩ i)
      (CT755Cell28.leafHi ⟨79, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5401 (main, cell 28 pos 80): `deltaX > 0` on the leaf box. -/
theorem dxp_5401 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨80, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨80, by decide⟩ i)
      (CT755Cell28.leafHi ⟨80, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨80, by decide⟩ i)
      (CT755Cell28.leafHi ⟨80, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5402 (main, cell 28 pos 81): `deltaX > 0` on the leaf box. -/
theorem dxp_5402 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨81, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨81, by decide⟩ i)
      (CT755Cell28.leafHi ⟨81, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨81, by decide⟩ i)
      (CT755Cell28.leafHi ⟨81, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5403 (main, cell 28 pos 82): `deltaX > 0` on the leaf box. -/
theorem dxp_5403 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨82, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨82, by decide⟩ i)
      (CT755Cell28.leafHi ⟨82, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨82, by decide⟩ i)
      (CT755Cell28.leafHi ⟨82, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5405 (main, cell 28 pos 84): `deltaX > 0` on the leaf box. -/
theorem dxp_5405 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨84, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨84, by decide⟩ i)
      (CT755Cell28.leafHi ⟨84, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨84, by decide⟩ i)
      (CT755Cell28.leafHi ⟨84, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5407 (main, cell 28 pos 86): `deltaX > 0` on the leaf box. -/
theorem dxp_5407 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨86, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨86, by decide⟩ i)
      (CT755Cell28.leafHi ⟨86, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨86, by decide⟩ i)
      (CT755Cell28.leafHi ⟨86, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5409 (main, cell 28 pos 88): `deltaX > 0` on the leaf box. -/
theorem dxp_5409 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨88, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨88, by decide⟩ i)
      (CT755Cell28.leafHi ⟨88, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨88, by decide⟩ i)
      (CT755Cell28.leafHi ⟨88, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5410 (main, cell 28 pos 89): `deltaX > 0` on the leaf box. -/
theorem dxp_5410 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨89, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨89, by decide⟩ i)
      (CT755Cell28.leafHi ⟨89, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨89, by decide⟩ i)
      (CT755Cell28.leafHi ⟨89, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5411 (main, cell 28 pos 90): `deltaX > 0` on the leaf box. -/
theorem dxp_5411 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨90, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨90, by decide⟩ i)
      (CT755Cell28.leafHi ⟨90, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨90, by decide⟩ i)
      (CT755Cell28.leafHi ⟨90, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5412 (main, cell 28 pos 91): `deltaX > 0` on the leaf box. -/
theorem dxp_5412 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨91, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨91, by decide⟩ i)
      (CT755Cell28.leafHi ⟨91, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨91, by decide⟩ i)
      (CT755Cell28.leafHi ⟨91, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5413 (main, cell 28 pos 92): `deltaX > 0` on the leaf box. -/
theorem dxp_5413 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨92, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨92, by decide⟩ i)
      (CT755Cell28.leafHi ⟨92, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨92, by decide⟩ i)
      (CT755Cell28.leafHi ⟨92, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5414 (main, cell 28 pos 93): `deltaX > 0` on the leaf box. -/
theorem dxp_5414 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨93, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨93, by decide⟩ i)
      (CT755Cell28.leafHi ⟨93, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨93, by decide⟩ i)
      (CT755Cell28.leafHi ⟨93, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5417 (main, cell 28 pos 96): `deltaX > 0` on the leaf box. -/
theorem dxp_5417 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨96, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨96, by decide⟩ i)
      (CT755Cell28.leafHi ⟨96, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨96, by decide⟩ i)
      (CT755Cell28.leafHi ⟨96, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5419 (main, cell 28 pos 98): `deltaX > 0` on the leaf box. -/
theorem dxp_5419 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨98, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨98, by decide⟩ i)
      (CT755Cell28.leafHi ⟨98, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨98, by decide⟩ i)
      (CT755Cell28.leafHi ⟨98, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5420 (main, cell 28 pos 99): `deltaX > 0` on the leaf box. -/
theorem dxp_5420 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨99, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨99, by decide⟩ i)
      (CT755Cell28.leafHi ⟨99, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨99, by decide⟩ i)
      (CT755Cell28.leafHi ⟨99, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5421 (main, cell 28 pos 100): `deltaX > 0` on the leaf box. -/
theorem dxp_5421 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨100, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨100, by decide⟩ i)
      (CT755Cell28.leafHi ⟨100, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨100, by decide⟩ i)
      (CT755Cell28.leafHi ⟨100, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5422 (main, cell 28 pos 101): `deltaX > 0` on the leaf box. -/
theorem dxp_5422 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨101, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨101, by decide⟩ i)
      (CT755Cell28.leafHi ⟨101, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨101, by decide⟩ i)
      (CT755Cell28.leafHi ⟨101, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5423 (main, cell 28 pos 102): `deltaX > 0` on the leaf box. -/
theorem dxp_5423 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨102, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨102, by decide⟩ i)
      (CT755Cell28.leafHi ⟨102, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨102, by decide⟩ i)
      (CT755Cell28.leafHi ⟨102, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5424 (main, cell 28 pos 103): `deltaX > 0` on the leaf box. -/
theorem dxp_5424 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨103, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨103, by decide⟩ i)
      (CT755Cell28.leafHi ⟨103, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨103, by decide⟩ i)
      (CT755Cell28.leafHi ⟨103, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5425 (main, cell 28 pos 104): `deltaX > 0` on the leaf box. -/
theorem dxp_5425 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨104, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨104, by decide⟩ i)
      (CT755Cell28.leafHi ⟨104, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨104, by decide⟩ i)
      (CT755Cell28.leafHi ⟨104, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5427 (main, cell 28 pos 106): `deltaX > 0` on the leaf box. -/
theorem dxp_5427 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨106, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨106, by decide⟩ i)
      (CT755Cell28.leafHi ⟨106, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨106, by decide⟩ i)
      (CT755Cell28.leafHi ⟨106, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5429 (main, cell 28 pos 108): `deltaX > 0` on the leaf box. -/
theorem dxp_5429 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨108, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨108, by decide⟩ i)
      (CT755Cell28.leafHi ⟨108, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨108, by decide⟩ i)
      (CT755Cell28.leafHi ⟨108, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5431 (main, cell 28 pos 110): `deltaX > 0` on the leaf box. -/
theorem dxp_5431 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨110, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨110, by decide⟩ i)
      (CT755Cell28.leafHi ⟨110, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨110, by decide⟩ i)
      (CT755Cell28.leafHi ⟨110, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5432 (main, cell 28 pos 111): `deltaX > 0` on the leaf box. -/
theorem dxp_5432 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨111, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨111, by decide⟩ i)
      (CT755Cell28.leafHi ⟨111, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨111, by decide⟩ i)
      (CT755Cell28.leafHi ⟨111, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5433 (main, cell 28 pos 112): `deltaX > 0` on the leaf box. -/
theorem dxp_5433 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨112, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨112, by decide⟩ i)
      (CT755Cell28.leafHi ⟨112, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨112, by decide⟩ i)
      (CT755Cell28.leafHi ⟨112, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5434 (main, cell 28 pos 113): `deltaX > 0` on the leaf box. -/
theorem dxp_5434 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨113, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨113, by decide⟩ i)
      (CT755Cell28.leafHi ⟨113, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨113, by decide⟩ i)
      (CT755Cell28.leafHi ⟨113, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5435 (main, cell 28 pos 114): `deltaX > 0` on the leaf box. -/
theorem dxp_5435 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨114, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨114, by decide⟩ i)
      (CT755Cell28.leafHi ⟨114, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨114, by decide⟩ i)
      (CT755Cell28.leafHi ⟨114, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5436 (main, cell 28 pos 115): `deltaX > 0` on the leaf box. -/
theorem dxp_5436 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨115, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨115, by decide⟩ i)
      (CT755Cell28.leafHi ⟨115, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨115, by decide⟩ i)
      (CT755Cell28.leafHi ⟨115, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5437 (main, cell 28 pos 116): `deltaX > 0` on the leaf box. -/
theorem dxp_5437 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨116, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨116, by decide⟩ i)
      (CT755Cell28.leafHi ⟨116, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨116, by decide⟩ i)
      (CT755Cell28.leafHi ⟨116, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5440 (main, cell 28 pos 119): `deltaX > 0` on the leaf box. -/
theorem dxp_5440 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨119, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨119, by decide⟩ i)
      (CT755Cell28.leafHi ⟨119, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨119, by decide⟩ i)
      (CT755Cell28.leafHi ⟨119, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5441 (main, cell 28 pos 120): `deltaX > 0` on the leaf box. -/
theorem dxp_5441 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨120, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨120, by decide⟩ i)
      (CT755Cell28.leafHi ⟨120, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨120, by decide⟩ i)
      (CT755Cell28.leafHi ⟨120, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5442 (main, cell 28 pos 121): `deltaX > 0` on the leaf box. -/
theorem dxp_5442 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨121, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨121, by decide⟩ i)
      (CT755Cell28.leafHi ⟨121, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨121, by decide⟩ i)
      (CT755Cell28.leafHi ⟨121, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5443 (main, cell 28 pos 122): `deltaX > 0` on the leaf box. -/
theorem dxp_5443 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨122, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨122, by decide⟩ i)
      (CT755Cell28.leafHi ⟨122, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨122, by decide⟩ i)
      (CT755Cell28.leafHi ⟨122, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5445 (main, cell 28 pos 124): `deltaX > 0` on the leaf box. -/
theorem dxp_5445 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨124, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨124, by decide⟩ i)
      (CT755Cell28.leafHi ⟨124, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨124, by decide⟩ i)
      (CT755Cell28.leafHi ⟨124, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5446 (main, cell 28 pos 125): `deltaX > 0` on the leaf box. -/
theorem dxp_5446 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨125, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨125, by decide⟩ i)
      (CT755Cell28.leafHi ⟨125, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨125, by decide⟩ i)
      (CT755Cell28.leafHi ⟨125, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5447 (main, cell 28 pos 126): `deltaX > 0` on the leaf box. -/
theorem dxp_5447 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨126, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨126, by decide⟩ i)
      (CT755Cell28.leafHi ⟨126, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨126, by decide⟩ i)
      (CT755Cell28.leafHi ⟨126, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5448 (main, cell 28 pos 127): `deltaX > 0` on the leaf box. -/
theorem dxp_5448 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨127, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨127, by decide⟩ i)
      (CT755Cell28.leafHi ⟨127, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨127, by decide⟩ i)
      (CT755Cell28.leafHi ⟨127, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5452 (main, cell 28 pos 131): `deltaX > 0` on the leaf box. -/
theorem dxp_5452 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨131, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨131, by decide⟩ i)
      (CT755Cell28.leafHi ⟨131, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨131, by decide⟩ i)
      (CT755Cell28.leafHi ⟨131, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5454 (main, cell 28 pos 133): `deltaX > 0` on the leaf box. -/
theorem dxp_5454 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨133, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨133, by decide⟩ i)
      (CT755Cell28.leafHi ⟨133, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨133, by decide⟩ i)
      (CT755Cell28.leafHi ⟨133, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5455 (main, cell 28 pos 134): `deltaX > 0` on the leaf box. -/
theorem dxp_5455 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨134, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨134, by decide⟩ i)
      (CT755Cell28.leafHi ⟨134, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨134, by decide⟩ i)
      (CT755Cell28.leafHi ⟨134, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5456 (main, cell 28 pos 135): `deltaX > 0` on the leaf box. -/
theorem dxp_5456 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨135, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨135, by decide⟩ i)
      (CT755Cell28.leafHi ⟨135, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨135, by decide⟩ i)
      (CT755Cell28.leafHi ⟨135, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5457 (main, cell 28 pos 136): `deltaX > 0` on the leaf box. -/
theorem dxp_5457 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨136, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨136, by decide⟩ i)
      (CT755Cell28.leafHi ⟨136, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨136, by decide⟩ i)
      (CT755Cell28.leafHi ⟨136, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5459 (main, cell 28 pos 138): `deltaX > 0` on the leaf box. -/
theorem dxp_5459 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨138, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨138, by decide⟩ i)
      (CT755Cell28.leafHi ⟨138, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨138, by decide⟩ i)
      (CT755Cell28.leafHi ⟨138, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5460 (main, cell 28 pos 139): `deltaX > 0` on the leaf box. -/
theorem dxp_5460 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨139, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨139, by decide⟩ i)
      (CT755Cell28.leafHi ⟨139, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨139, by decide⟩ i)
      (CT755Cell28.leafHi ⟨139, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5461 (main, cell 28 pos 140): `deltaX > 0` on the leaf box. -/
theorem dxp_5461 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨140, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨140, by decide⟩ i)
      (CT755Cell28.leafHi ⟨140, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨140, by decide⟩ i)
      (CT755Cell28.leafHi ⟨140, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5464 (main, cell 28 pos 143): `deltaX > 0` on the leaf box. -/
theorem dxp_5464 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨143, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨143, by decide⟩ i)
      (CT755Cell28.leafHi ⟨143, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨143, by decide⟩ i)
      (CT755Cell28.leafHi ⟨143, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5466 (main, cell 28 pos 145): `deltaX > 0` on the leaf box. -/
theorem dxp_5466 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨145, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨145, by decide⟩ i)
      (CT755Cell28.leafHi ⟨145, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨145, by decide⟩ i)
      (CT755Cell28.leafHi ⟨145, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5468 (main, cell 28 pos 147): `deltaX > 0` on the leaf box. -/
theorem dxp_5468 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨147, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨147, by decide⟩ i)
      (CT755Cell28.leafHi ⟨147, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨147, by decide⟩ i)
      (CT755Cell28.leafHi ⟨147, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5469 (main, cell 28 pos 148): `deltaX > 0` on the leaf box. -/
theorem dxp_5469 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨148, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨148, by decide⟩ i)
      (CT755Cell28.leafHi ⟨148, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨148, by decide⟩ i)
      (CT755Cell28.leafHi ⟨148, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5470 (main, cell 28 pos 149): `deltaX > 0` on the leaf box. -/
theorem dxp_5470 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨149, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨149, by decide⟩ i)
      (CT755Cell28.leafHi ⟨149, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨149, by decide⟩ i)
      (CT755Cell28.leafHi ⟨149, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5471 (main, cell 28 pos 150): `deltaX > 0` on the leaf box. -/
theorem dxp_5471 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨150, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨150, by decide⟩ i)
      (CT755Cell28.leafHi ⟨150, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨150, by decide⟩ i)
      (CT755Cell28.leafHi ⟨150, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5473 (main, cell 28 pos 152): `deltaX > 0` on the leaf box. -/
theorem dxp_5473 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨152, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨152, by decide⟩ i)
      (CT755Cell28.leafHi ⟨152, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨152, by decide⟩ i)
      (CT755Cell28.leafHi ⟨152, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5474 (main, cell 28 pos 153): `deltaX > 0` on the leaf box. -/
theorem dxp_5474 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨153, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨153, by decide⟩ i)
      (CT755Cell28.leafHi ⟨153, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨153, by decide⟩ i)
      (CT755Cell28.leafHi ⟨153, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5475 (main, cell 28 pos 154): `deltaX > 0` on the leaf box. -/
theorem dxp_5475 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨154, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨154, by decide⟩ i)
      (CT755Cell28.leafHi ⟨154, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨154, by decide⟩ i)
      (CT755Cell28.leafHi ⟨154, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5478 (main, cell 28 pos 157): `deltaX > 0` on the leaf box. -/
theorem dxp_5478 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨157, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨157, by decide⟩ i)
      (CT755Cell28.leafHi ⟨157, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨157, by decide⟩ i)
      (CT755Cell28.leafHi ⟨157, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5479 (main, cell 28 pos 158): `deltaX > 0` on the leaf box. -/
theorem dxp_5479 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨158, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨158, by decide⟩ i)
      (CT755Cell28.leafHi ⟨158, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨158, by decide⟩ i)
      (CT755Cell28.leafHi ⟨158, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5480 (main, cell 28 pos 159): `deltaX > 0` on the leaf box. -/
theorem dxp_5480 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨159, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨159, by decide⟩ i)
      (CT755Cell28.leafHi ⟨159, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨159, by decide⟩ i)
      (CT755Cell28.leafHi ⟨159, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5481 (main, cell 28 pos 160): `deltaX > 0` on the leaf box. -/
theorem dxp_5481 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨160, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨160, by decide⟩ i)
      (CT755Cell28.leafHi ⟨160, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨160, by decide⟩ i)
      (CT755Cell28.leafHi ⟨160, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5482 (main, cell 28 pos 161): `deltaX > 0` on the leaf box. -/
theorem dxp_5482 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨161, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨161, by decide⟩ i)
      (CT755Cell28.leafHi ⟨161, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨161, by decide⟩ i)
      (CT755Cell28.leafHi ⟨161, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5483 (main, cell 28 pos 162): `deltaX > 0` on the leaf box. -/
theorem dxp_5483 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨162, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨162, by decide⟩ i)
      (CT755Cell28.leafHi ⟨162, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨162, by decide⟩ i)
      (CT755Cell28.leafHi ⟨162, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5485 (main, cell 28 pos 164): `deltaX > 0` on the leaf box. -/
theorem dxp_5485 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨164, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨164, by decide⟩ i)
      (CT755Cell28.leafHi ⟨164, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨164, by decide⟩ i)
      (CT755Cell28.leafHi ⟨164, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5486 (main, cell 28 pos 165): `deltaX > 0` on the leaf box. -/
theorem dxp_5486 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨165, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨165, by decide⟩ i)
      (CT755Cell28.leafHi ⟨165, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨165, by decide⟩ i)
      (CT755Cell28.leafHi ⟨165, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5487 (main, cell 28 pos 166): `deltaX > 0` on the leaf box. -/
theorem dxp_5487 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨166, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨166, by decide⟩ i)
      (CT755Cell28.leafHi ⟨166, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨166, by decide⟩ i)
      (CT755Cell28.leafHi ⟨166, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5488 (main, cell 28 pos 167): `deltaX > 0` on the leaf box. -/
theorem dxp_5488 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨167, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨167, by decide⟩ i)
      (CT755Cell28.leafHi ⟨167, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨167, by decide⟩ i)
      (CT755Cell28.leafHi ⟨167, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5489 (main, cell 28 pos 168): `deltaX > 0` on the leaf box. -/
theorem dxp_5489 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨168, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨168, by decide⟩ i)
      (CT755Cell28.leafHi ⟨168, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨168, by decide⟩ i)
      (CT755Cell28.leafHi ⟨168, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5492 (main, cell 28 pos 171): `deltaX > 0` on the leaf box. -/
theorem dxp_5492 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨171, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨171, by decide⟩ i)
      (CT755Cell28.leafHi ⟨171, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨171, by decide⟩ i)
      (CT755Cell28.leafHi ⟨171, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5493 (main, cell 28 pos 172): `deltaX > 0` on the leaf box. -/
theorem dxp_5493 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨172, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨172, by decide⟩ i)
      (CT755Cell28.leafHi ⟨172, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨172, by decide⟩ i)
      (CT755Cell28.leafHi ⟨172, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5494 (main, cell 28 pos 173): `deltaX > 0` on the leaf box. -/
theorem dxp_5494 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨173, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨173, by decide⟩ i)
      (CT755Cell28.leafHi ⟨173, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨173, by decide⟩ i)
      (CT755Cell28.leafHi ⟨173, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5495 (main, cell 28 pos 174): `deltaX > 0` on the leaf box. -/
theorem dxp_5495 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨174, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨174, by decide⟩ i)
      (CT755Cell28.leafHi ⟨174, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨174, by decide⟩ i)
      (CT755Cell28.leafHi ⟨174, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5496 (main, cell 28 pos 175): `deltaX > 0` on the leaf box. -/
theorem dxp_5496 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨175, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨175, by decide⟩ i)
      (CT755Cell28.leafHi ⟨175, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨175, by decide⟩ i)
      (CT755Cell28.leafHi ⟨175, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5497 (main, cell 28 pos 176): `deltaX > 0` on the leaf box. -/
theorem dxp_5497 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨176, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨176, by decide⟩ i)
      (CT755Cell28.leafHi ⟨176, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨176, by decide⟩ i)
      (CT755Cell28.leafHi ⟨176, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5498 (main, cell 28 pos 177): `deltaX > 0` on the leaf box. -/
theorem dxp_5498 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨177, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨177, by decide⟩ i)
      (CT755Cell28.leafHi ⟨177, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨177, by decide⟩ i)
      (CT755Cell28.leafHi ⟨177, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5500 (main, cell 28 pos 179): `deltaX > 0` on the leaf box. -/
theorem dxp_5500 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨179, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨179, by decide⟩ i)
      (CT755Cell28.leafHi ⟨179, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨179, by decide⟩ i)
      (CT755Cell28.leafHi ⟨179, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5501 (main, cell 28 pos 180): `deltaX > 0` on the leaf box. -/
theorem dxp_5501 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨180, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨180, by decide⟩ i)
      (CT755Cell28.leafHi ⟨180, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨180, by decide⟩ i)
      (CT755Cell28.leafHi ⟨180, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5502 (main, cell 28 pos 181): `deltaX > 0` on the leaf box. -/
theorem dxp_5502 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨181, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨181, by decide⟩ i)
      (CT755Cell28.leafHi ⟨181, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨181, by decide⟩ i)
      (CT755Cell28.leafHi ⟨181, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5503 (main, cell 28 pos 182): `deltaX > 0` on the leaf box. -/
theorem dxp_5503 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨182, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨182, by decide⟩ i)
      (CT755Cell28.leafHi ⟨182, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨182, by decide⟩ i)
      (CT755Cell28.leafHi ⟨182, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5504 (main, cell 28 pos 183): `deltaX > 0` on the leaf box. -/
theorem dxp_5504 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨183, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨183, by decide⟩ i)
      (CT755Cell28.leafHi ⟨183, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨183, by decide⟩ i)
      (CT755Cell28.leafHi ⟨183, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5505 (main, cell 28 pos 184): `deltaX > 0` on the leaf box. -/
theorem dxp_5505 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨184, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨184, by decide⟩ i)
      (CT755Cell28.leafHi ⟨184, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨184, by decide⟩ i)
      (CT755Cell28.leafHi ⟨184, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5506 (main, cell 28 pos 185): `deltaX > 0` on the leaf box. -/
theorem dxp_5506 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨185, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨185, by decide⟩ i)
      (CT755Cell28.leafHi ⟨185, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨185, by decide⟩ i)
      (CT755Cell28.leafHi ⟨185, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5509 (main, cell 28 pos 188): `deltaX > 0` on the leaf box. -/
theorem dxp_5509 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨188, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨188, by decide⟩ i)
      (CT755Cell28.leafHi ⟨188, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨188, by decide⟩ i)
      (CT755Cell28.leafHi ⟨188, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5510 (main, cell 28 pos 189): `deltaX > 0` on the leaf box. -/
theorem dxp_5510 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨189, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨189, by decide⟩ i)
      (CT755Cell28.leafHi ⟨189, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨189, by decide⟩ i)
      (CT755Cell28.leafHi ⟨189, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5511 (main, cell 28 pos 190): `deltaX > 0` on the leaf box. -/
theorem dxp_5511 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨190, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨190, by decide⟩ i)
      (CT755Cell28.leafHi ⟨190, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨190, by decide⟩ i)
      (CT755Cell28.leafHi ⟨190, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5512 (main, cell 28 pos 191): `deltaX > 0` on the leaf box. -/
theorem dxp_5512 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨191, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨191, by decide⟩ i)
      (CT755Cell28.leafHi ⟨191, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨191, by decide⟩ i)
      (CT755Cell28.leafHi ⟨191, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5514 (main, cell 28 pos 193): `deltaX > 0` on the leaf box. -/
theorem dxp_5514 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨193, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨193, by decide⟩ i)
      (CT755Cell28.leafHi ⟨193, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨193, by decide⟩ i)
      (CT755Cell28.leafHi ⟨193, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5515 (main, cell 28 pos 194): `deltaX > 0` on the leaf box. -/
theorem dxp_5515 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨194, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨194, by decide⟩ i)
      (CT755Cell28.leafHi ⟨194, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨194, by decide⟩ i)
      (CT755Cell28.leafHi ⟨194, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5516 (main, cell 28 pos 195): `deltaX > 0` on the leaf box. -/
theorem dxp_5516 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨195, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨195, by decide⟩ i)
      (CT755Cell28.leafHi ⟨195, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨195, by decide⟩ i)
      (CT755Cell28.leafHi ⟨195, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5517 (main, cell 28 pos 196): `deltaX > 0` on the leaf box. -/
theorem dxp_5517 (x : Fin 6 → ℝ)
    (hx : (CT755Cell28.leafB ⟨196, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell28.leafLo ⟨196, by decide⟩ i)
      (CT755Cell28.leafHi ⟨196, by decide⟩ i))
    (fun i => halfQ (CT755Cell28.leafLo ⟨196, by decide⟩ i)
      (CT755Cell28.leafHi ⟨196, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- The cell leaves as one dispatch. -/
theorem all_leaves (j : Fin 198) : ∀ x : Fin 6 → ℝ,
    (CT755Cell28.leafB j).mem x → SB755.P x := by
  intro x hx
  fin_cases j
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5321.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L5322.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5323.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L5324.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5325.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L5326.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5327.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L5328.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5329.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L5330.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5331.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L5332.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5333.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨13, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨13, by decide⟩ i)
        (hx i).1)
      (dxp_5334 x hx)
      (P2LmainB102.L5334.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5335.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L5336.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5337.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L5338.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5339.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨19, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨19, by decide⟩ i)
        (hx i).1)
      (dxp_5340 x hx)
      (P2LmainB102.L5340.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5341.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨21, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨21, by decide⟩ i)
        (hx i).1)
      (dxp_5342 x hx)
      (P2LmainB102.L5342.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5343.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨23, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨23, by decide⟩ i)
        (hx i).1)
      (dxp_5344 x hx)
      (P2LmainB102.L5344.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5345.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5346.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨26, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨26, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B2.L5347.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨27, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨27, by decide⟩ i)
        (hx i).1)
      (dxp_5348 x hx)
      (P2LmainB102.L5348.target_pos x hx)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨28, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨28, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B2.L5349.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨29, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨29, by decide⟩ i)
        (hx i).1)
      (dxp_5350 x hx)
      (P2LmainB102.L5350.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5351.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨31, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨31, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B2.L5352.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨32, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨32, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B2.L5353.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨33, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨33, by decide⟩ i)
        (hx i).1)
      (dxp_5354 x hx)
      (P2LmainB102.L5354.target_pos x hx)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨34, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨34, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B2.L5355.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨35, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨35, by decide⟩ i)
        (hx i).1)
      (dxp_5356 x hx)
      (P2LmainB102.L5356.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5357.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5358.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨38, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨38, by decide⟩ i)
        (hx i).1)
      (dxp_5359 x hx)
      (P2LmainB102.L5359.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨39, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨39, by decide⟩ i)
        (hx i).1)
      (dxp_5360 x hx)
      (P2LmainB102.L5360.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5361.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨41, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨41, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L5362.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨42, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨42, by decide⟩ i)
        (hx i).1)
      (dxp_5363 x hx)
      (P2LmainB102.L5363.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨43, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨43, by decide⟩ i)
        (hx i).1)
      (dxp_5364 x hx)
      (P2LmainB102.L5364.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5365.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5366.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨46, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨46, by decide⟩ i)
        (hx i).1)
      (dxp_5367 x hx)
      (P2LmainB102.L5367.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨47, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨47, by decide⟩ i)
        (hx i).1)
      (dxp_5368 x hx)
      (P2LmainB103.L5368.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5369.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨49, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨49, by decide⟩ i)
        (hx i).1)
      (dxp_5370 x hx)
      (P2LmainB103.L5370.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨50, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨50, by decide⟩ i)
        (hx i).1)
      (dxp_5371 x hx)
      (P2LmainB103.L5371.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨51, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨51, by decide⟩ i)
        (hx i).1)
      (dxp_5372 x hx)
      (P2LmainB103.L5372.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5373.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨53, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨53, by decide⟩ i)
        (hx i).1)
      (dxp_5374 x hx)
      (P2LmainB103.L5374.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨54, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨54, by decide⟩ i)
        (hx i).1)
      (dxp_5375 x hx)
      (P2LmainB103.L5375.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5376.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5377.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨57, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨57, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B2.L5378.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨58, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨58, by decide⟩ i)
        (hx i).1)
      (dxp_5379 x hx)
      (P2LmainB103.L5379.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨59, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨59, by decide⟩ i)
        (hx i).1)
      (dxp_5380 x hx)
      (P2LmainB103.L5380.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5381.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨61, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨61, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B2.L5382.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨62, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨62, by decide⟩ i)
        (hx i).1)
      (dxp_5383 x hx)
      (P2LmainB103.L5383.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨63, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨63, by decide⟩ i)
        (hx i).1)
      (dxp_5384 x hx)
      (P2LmainB103.L5384.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5385.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨65, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨65, by decide⟩ i)
        (hx i).1)
      (dxp_5386 x hx)
      (P2LmainB103.L5386.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨66, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨66, by decide⟩ i)
        (hx i).1)
      (dxp_5387 x hx)
      (P2LmainB103.L5387.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5388.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨68, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨68, by decide⟩ i)
        (hx i).1)
      (dxp_5389 x hx)
      (P2LmainB103.L5389.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨69, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨69, by decide⟩ i)
        (hx i).1)
      (dxp_5390 x hx)
      (P2LmainB103.L5390.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5391.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨71, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨71, by decide⟩ i)
        (hx i).1)
      (dxp_5392 x hx)
      (P2LmainB103.L5392.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5393.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5394.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L5395.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨75, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨75, by decide⟩ i)
        (hx i).1)
      (dxp_5396 x hx)
      (P2LmainB103.L5396.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5397.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨77, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨77, by decide⟩ i)
        (hx i).1)
      (dxp_5398 x hx)
      (P2LmainB103.L5398.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨78, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨78, by decide⟩ i)
        (hx i).1)
      (dxp_5399 x hx)
      (P2LmainB103.L5399.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨79, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨79, by decide⟩ i)
        (hx i).1)
      (dxp_5400 x hx)
      (P2LmainB103.L5400.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨80, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨80, by decide⟩ i)
        (hx i).1)
      (dxp_5401 x hx)
      (P2LmainB103.L5401.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨81, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨81, by decide⟩ i)
        (hx i).1)
      (dxp_5402 x hx)
      (P2LmainB103.L5402.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨82, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨82, by decide⟩ i)
        (hx i).1)
      (dxp_5403 x hx)
      (P2LmainB103.L5403.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5404.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨84, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨84, by decide⟩ i)
        (hx i).1)
      (dxp_5405 x hx)
      (P2LmainB103.L5405.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5406.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨86, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨86, by decide⟩ i)
        (hx i).1)
      (dxp_5407 x hx)
      (P2LmainB103.L5407.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5408.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨88, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨88, by decide⟩ i)
        (hx i).1)
      (dxp_5409 x hx)
      (P2LmainB103.L5409.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨89, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨89, by decide⟩ i)
        (hx i).1)
      (dxp_5410 x hx)
      (P2LmainB104.L5410.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨90, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨90, by decide⟩ i)
        (hx i).1)
      (dxp_5411 x hx)
      (P2LmainB104.L5411.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨91, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨91, by decide⟩ i)
        (hx i).1)
      (dxp_5412 x hx)
      (P2LmainB104.L5412.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨92, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨92, by decide⟩ i)
        (hx i).1)
      (dxp_5413 x hx)
      (P2LmainB104.L5413.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨93, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨93, by decide⟩ i)
        (hx i).1)
      (dxp_5414 x hx)
      (P2LmainB104.L5414.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5415.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5416.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨96, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨96, by decide⟩ i)
        (hx i).1)
      (dxp_5417 x hx)
      (P2LmainB104.L5417.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5418.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨98, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨98, by decide⟩ i)
        (hx i).1)
      (dxp_5419 x hx)
      (P2LmainB104.L5419.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨99, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨99, by decide⟩ i)
        (hx i).1)
      (dxp_5420 x hx)
      (P2LmainB104.L5420.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨100, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨100, by decide⟩ i)
        (hx i).1)
      (dxp_5421 x hx)
      (P2LmainB104.L5421.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨101, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨101, by decide⟩ i)
        (hx i).1)
      (dxp_5422 x hx)
      (P2LmainB104.L5422.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨102, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨102, by decide⟩ i)
        (hx i).1)
      (dxp_5423 x hx)
      (P2LmainB104.L5423.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨103, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨103, by decide⟩ i)
        (hx i).1)
      (dxp_5424 x hx)
      (P2LmainB104.L5424.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨104, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨104, by decide⟩ i)
        (hx i).1)
      (dxp_5425 x hx)
      (P2LmainB104.L5425.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5426.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨106, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨106, by decide⟩ i)
        (hx i).1)
      (dxp_5427 x hx)
      (P2LmainB104.L5427.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5428.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨108, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨108, by decide⟩ i)
        (hx i).1)
      (dxp_5429 x hx)
      (P2LmainB104.L5429.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5430.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨110, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨110, by decide⟩ i)
        (hx i).1)
      (dxp_5431 x hx)
      (P2LmainB104.L5431.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨111, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨111, by decide⟩ i)
        (hx i).1)
      (dxp_5432 x hx)
      (P2LmainB104.L5432.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨112, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨112, by decide⟩ i)
        (hx i).1)
      (dxp_5433 x hx)
      (P2LmainB104.L5433.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨113, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨113, by decide⟩ i)
        (hx i).1)
      (dxp_5434 x hx)
      (P2LmainB104.L5434.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨114, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨114, by decide⟩ i)
        (hx i).1)
      (dxp_5435 x hx)
      (P2LmainB104.L5435.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨115, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨115, by decide⟩ i)
        (hx i).1)
      (dxp_5436 x hx)
      (P2LmainB104.L5436.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨116, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨116, by decide⟩ i)
        (hx i).1)
      (dxp_5437 x hx)
      (P2LmainB104.L5437.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5438.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5439.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨119, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨119, by decide⟩ i)
        (hx i).1)
      (dxp_5440 x hx)
      (P2LmainB104.L5440.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨120, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨120, by decide⟩ i)
        (hx i).1)
      (dxp_5441 x hx)
      (P2LmainB104.L5441.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨121, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨121, by decide⟩ i)
        (hx i).1)
      (dxp_5442 x hx)
      (P2LmainB104.L5442.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨122, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨122, by decide⟩ i)
        (hx i).1)
      (dxp_5443 x hx)
      (P2LmainB105.L5443.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5444.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨124, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨124, by decide⟩ i)
        (hx i).1)
      (dxp_5445 x hx)
      (P2LmainB105.L5445.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨125, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨125, by decide⟩ i)
        (hx i).1)
      (dxp_5446 x hx)
      (P2LmainB105.L5446.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨126, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨126, by decide⟩ i)
        (hx i).1)
      (dxp_5447 x hx)
      (P2LmainB105.L5447.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨127, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨127, by decide⟩ i)
        (hx i).1)
      (dxp_5448 x hx)
      (P2LmainB105.L5448.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5449.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5450.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L5451.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨131, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨131, by decide⟩ i)
        (hx i).1)
      (dxp_5452 x hx)
      (P2LmainB105.L5452.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5453.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨133, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨133, by decide⟩ i)
        (hx i).1)
      (dxp_5454 x hx)
      (P2LmainB105.L5454.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨134, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨134, by decide⟩ i)
        (hx i).1)
      (dxp_5455 x hx)
      (P2LmainB105.L5455.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨135, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨135, by decide⟩ i)
        (hx i).1)
      (dxp_5456 x hx)
      (P2LmainB105.L5456.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨136, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨136, by decide⟩ i)
        (hx i).1)
      (dxp_5457 x hx)
      (P2LmainB105.L5457.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5458.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨138, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨138, by decide⟩ i)
        (hx i).1)
      (dxp_5459 x hx)
      (P2LmainB105.L5459.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨139, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨139, by decide⟩ i)
        (hx i).1)
      (dxp_5460 x hx)
      (P2LmainB105.L5460.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨140, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨140, by decide⟩ i)
        (hx i).1)
      (dxp_5461 x hx)
      (P2LmainB105.L5461.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5462.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5463.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨143, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨143, by decide⟩ i)
        (hx i).1)
      (dxp_5464 x hx)
      (P2LmainB105.L5464.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5465.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨145, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨145, by decide⟩ i)
        (hx i).1)
      (dxp_5466 x hx)
      (P2LmainB105.L5466.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5467.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨147, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨147, by decide⟩ i)
        (hx i).1)
      (dxp_5468 x hx)
      (P2LmainB105.L5468.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨148, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨148, by decide⟩ i)
        (hx i).1)
      (dxp_5469 x hx)
      (P2LmainB105.L5469.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨149, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨149, by decide⟩ i)
        (hx i).1)
      (dxp_5470 x hx)
      (P2LmainB105.L5470.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨150, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨150, by decide⟩ i)
        (hx i).1)
      (dxp_5471 x hx)
      (P2LmainB105.L5471.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5472.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨152, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨152, by decide⟩ i)
        (hx i).1)
      (dxp_5473 x hx)
      (P2LmainB105.L5473.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨153, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨153, by decide⟩ i)
        (hx i).1)
      (dxp_5474 x hx)
      (P2LmainB105.L5474.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨154, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨154, by decide⟩ i)
        (hx i).1)
      (dxp_5475 x hx)
      (P2LmainB105.L5475.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5476.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5477.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨157, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨157, by decide⟩ i)
        (hx i).1)
      (dxp_5478 x hx)
      (P2LmainB105.L5478.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨158, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨158, by decide⟩ i)
        (hx i).1)
      (dxp_5479 x hx)
      (P2LmainB105.L5479.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨159, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨159, by decide⟩ i)
        (hx i).1)
      (dxp_5480 x hx)
      (P2LmainB105.L5480.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨160, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨160, by decide⟩ i)
        (hx i).1)
      (dxp_5481 x hx)
      (P2LmainB106.L5481.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨161, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨161, by decide⟩ i)
        (hx i).1)
      (dxp_5482 x hx)
      (P2LmainB106.L5482.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨162, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨162, by decide⟩ i)
        (hx i).1)
      (dxp_5483 x hx)
      (P2LmainB106.L5483.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5484.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨164, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨164, by decide⟩ i)
        (hx i).1)
      (dxp_5485 x hx)
      (P2LmainB106.L5485.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨165, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨165, by decide⟩ i)
        (hx i).1)
      (dxp_5486 x hx)
      (P2LmainB106.L5486.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨166, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨166, by decide⟩ i)
        (hx i).1)
      (dxp_5487 x hx)
      (P2LmainB106.L5487.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨167, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨167, by decide⟩ i)
        (hx i).1)
      (dxp_5488 x hx)
      (P2LmainB106.L5488.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨168, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨168, by decide⟩ i)
        (hx i).1)
      (dxp_5489 x hx)
      (P2LmainB106.L5489.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5490.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5491.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨171, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨171, by decide⟩ i)
        (hx i).1)
      (dxp_5492 x hx)
      (P2LmainB106.L5492.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨172, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨172, by decide⟩ i)
        (hx i).1)
      (dxp_5493 x hx)
      (P2LmainB106.L5493.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨173, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨173, by decide⟩ i)
        (hx i).1)
      (dxp_5494 x hx)
      (P2LmainB106.L5494.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨174, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨174, by decide⟩ i)
        (hx i).1)
      (dxp_5495 x hx)
      (P2LmainB106.L5495.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨175, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨175, by decide⟩ i)
        (hx i).1)
      (dxp_5496 x hx)
      (P2LmainB106.L5496.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨176, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨176, by decide⟩ i)
        (hx i).1)
      (dxp_5497 x hx)
      (P2LmainB106.L5497.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨177, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨177, by decide⟩ i)
        (hx i).1)
      (dxp_5498 x hx)
      (P2LmainB106.L5498.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5499.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨179, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨179, by decide⟩ i)
        (hx i).1)
      (dxp_5500 x hx)
      (P2LmainB106.L5500.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨180, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨180, by decide⟩ i)
        (hx i).1)
      (dxp_5501 x hx)
      (P2LmainB106.L5501.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨181, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨181, by decide⟩ i)
        (hx i).1)
      (dxp_5502 x hx)
      (P2LmainB106.L5502.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨182, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨182, by decide⟩ i)
        (hx i).1)
      (dxp_5503 x hx)
      (P2LmainB106.L5503.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨183, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨183, by decide⟩ i)
        (hx i).1)
      (dxp_5504 x hx)
      (P2LmainB106.L5504.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨184, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨184, by decide⟩ i)
        (hx i).1)
      (dxp_5505 x hx)
      (P2LmainB106.L5505.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨185, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨185, by decide⟩ i)
        (hx i).1)
      (dxp_5506 x hx)
      (P2LmainB106.L5506.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5507.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5508.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨188, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨188, by decide⟩ i)
        (hx i).1)
      (dxp_5509 x hx)
      (P2LmainB106.L5509.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨189, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨189, by decide⟩ i)
        (hx i).1)
      (dxp_5510 x hx)
      (P2LmainB106.L5510.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨190, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨190, by decide⟩ i)
        (hx i).1)
      (dxp_5511 x hx)
      (P2LmainB106.L5511.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨191, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨191, by decide⟩ i)
        (hx i).1)
      (dxp_5512 x hx)
      (P2LmainB107.L5512.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B3.L5513.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨193, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨193, by decide⟩ i)
        (hx i).1)
      (dxp_5514 x hx)
      (P2LmainB107.L5514.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨194, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨194, by decide⟩ i)
        (hx i).1)
      (dxp_5515 x hx)
      (P2LmainB107.L5515.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨195, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨195, by decide⟩ i)
        (hx i).1)
      (dxp_5516 x hx)
      (P2LmainB107.L5516.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell28.leafLo ⟨196, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨196, by decide⟩ i)
        (hx i).1)
      (dxp_5517 x hx)
      (P2LmainB107.L5517.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B3.L5518.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)

/-- **Cell cover**: the whole cell box satisfies the cover predicate. -/
theorem cell_cover (x : Fin 6 → ℝ) (hx : (SB755.cellBox 28).mem x) :
    SB755.P x :=
  CT755Cell28.coverTree_covers (fun j => all_leaves j) x hx

end

#print axioms cell_cover

end RT755Cell28
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
