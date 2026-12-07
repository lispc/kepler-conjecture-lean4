/-
P2RT25 — lane `t11-222-land-w1` (2026-12-06).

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

/-- Leaf 4321 (main, cell 25 pos 1): `deltaX > 0` on the leaf box. -/
theorem dxp_4321 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨1, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨1, by decide⟩ i)
      (CT755Cell25.leafHi ⟨1, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨1, by decide⟩ i)
      (CT755Cell25.leafHi ⟨1, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4324 (main, cell 25 pos 4): `deltaX > 0` on the leaf box. -/
theorem dxp_4324 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨4, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨4, by decide⟩ i)
      (CT755Cell25.leafHi ⟨4, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨4, by decide⟩ i)
      (CT755Cell25.leafHi ⟨4, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4327 (main, cell 25 pos 7): `deltaX > 0` on the leaf box. -/
theorem dxp_4327 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨7, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨7, by decide⟩ i)
      (CT755Cell25.leafHi ⟨7, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨7, by decide⟩ i)
      (CT755Cell25.leafHi ⟨7, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4330 (main, cell 25 pos 10): `deltaX > 0` on the leaf box. -/
theorem dxp_4330 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨10, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨10, by decide⟩ i)
      (CT755Cell25.leafHi ⟨10, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨10, by decide⟩ i)
      (CT755Cell25.leafHi ⟨10, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4332 (main, cell 25 pos 12): `deltaX > 0` on the leaf box. -/
theorem dxp_4332 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨12, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨12, by decide⟩ i)
      (CT755Cell25.leafHi ⟨12, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨12, by decide⟩ i)
      (CT755Cell25.leafHi ⟨12, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4334 (main, cell 25 pos 14): `deltaX > 0` on the leaf box. -/
theorem dxp_4334 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨14, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨14, by decide⟩ i)
      (CT755Cell25.leafHi ⟨14, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨14, by decide⟩ i)
      (CT755Cell25.leafHi ⟨14, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4336 (main, cell 25 pos 16): `deltaX > 0` on the leaf box. -/
theorem dxp_4336 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨16, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨16, by decide⟩ i)
      (CT755Cell25.leafHi ⟨16, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨16, by decide⟩ i)
      (CT755Cell25.leafHi ⟨16, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4338 (main, cell 25 pos 18): `deltaX > 0` on the leaf box. -/
theorem dxp_4338 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨18, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨18, by decide⟩ i)
      (CT755Cell25.leafHi ⟨18, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨18, by decide⟩ i)
      (CT755Cell25.leafHi ⟨18, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4340 (main, cell 25 pos 20): `deltaX > 0` on the leaf box. -/
theorem dxp_4340 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨20, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨20, by decide⟩ i)
      (CT755Cell25.leafHi ⟨20, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨20, by decide⟩ i)
      (CT755Cell25.leafHi ⟨20, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4341 (main, cell 25 pos 21): `deltaX > 0` on the leaf box. -/
theorem dxp_4341 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨21, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨21, by decide⟩ i)
      (CT755Cell25.leafHi ⟨21, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨21, by decide⟩ i)
      (CT755Cell25.leafHi ⟨21, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4342 (main, cell 25 pos 22): `deltaX > 0` on the leaf box. -/
theorem dxp_4342 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨22, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨22, by decide⟩ i)
      (CT755Cell25.leafHi ⟨22, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨22, by decide⟩ i)
      (CT755Cell25.leafHi ⟨22, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4343 (main, cell 25 pos 23): `deltaX > 0` on the leaf box. -/
theorem dxp_4343 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨23, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨23, by decide⟩ i)
      (CT755Cell25.leafHi ⟨23, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨23, by decide⟩ i)
      (CT755Cell25.leafHi ⟨23, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4344 (main, cell 25 pos 24): `deltaX > 0` on the leaf box. -/
theorem dxp_4344 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨24, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨24, by decide⟩ i)
      (CT755Cell25.leafHi ⟨24, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨24, by decide⟩ i)
      (CT755Cell25.leafHi ⟨24, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4345 (main, cell 25 pos 25): `deltaX > 0` on the leaf box. -/
theorem dxp_4345 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨25, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨25, by decide⟩ i)
      (CT755Cell25.leafHi ⟨25, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨25, by decide⟩ i)
      (CT755Cell25.leafHi ⟨25, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4346 (main, cell 25 pos 26): `deltaX > 0` on the leaf box. -/
theorem dxp_4346 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨26, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨26, by decide⟩ i)
      (CT755Cell25.leafHi ⟨26, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨26, by decide⟩ i)
      (CT755Cell25.leafHi ⟨26, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4347 (main, cell 25 pos 27): `deltaX > 0` on the leaf box. -/
theorem dxp_4347 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨27, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨27, by decide⟩ i)
      (CT755Cell25.leafHi ⟨27, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨27, by decide⟩ i)
      (CT755Cell25.leafHi ⟨27, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4348 (main, cell 25 pos 28): `deltaX > 0` on the leaf box. -/
theorem dxp_4348 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨28, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨28, by decide⟩ i)
      (CT755Cell25.leafHi ⟨28, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨28, by decide⟩ i)
      (CT755Cell25.leafHi ⟨28, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4349 (main, cell 25 pos 29): `deltaX > 0` on the leaf box. -/
theorem dxp_4349 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨29, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨29, by decide⟩ i)
      (CT755Cell25.leafHi ⟨29, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨29, by decide⟩ i)
      (CT755Cell25.leafHi ⟨29, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4350 (main, cell 25 pos 30): `deltaX > 0` on the leaf box. -/
theorem dxp_4350 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨30, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨30, by decide⟩ i)
      (CT755Cell25.leafHi ⟨30, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨30, by decide⟩ i)
      (CT755Cell25.leafHi ⟨30, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4351 (main, cell 25 pos 31): `deltaX > 0` on the leaf box. -/
theorem dxp_4351 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨31, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨31, by decide⟩ i)
      (CT755Cell25.leafHi ⟨31, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨31, by decide⟩ i)
      (CT755Cell25.leafHi ⟨31, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4352 (main, cell 25 pos 32): `deltaX > 0` on the leaf box. -/
theorem dxp_4352 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨32, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨32, by decide⟩ i)
      (CT755Cell25.leafHi ⟨32, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨32, by decide⟩ i)
      (CT755Cell25.leafHi ⟨32, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4353 (main, cell 25 pos 33): `deltaX > 0` on the leaf box. -/
theorem dxp_4353 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨33, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨33, by decide⟩ i)
      (CT755Cell25.leafHi ⟨33, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨33, by decide⟩ i)
      (CT755Cell25.leafHi ⟨33, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4356 (main, cell 25 pos 36): `deltaX > 0` on the leaf box. -/
theorem dxp_4356 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨36, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨36, by decide⟩ i)
      (CT755Cell25.leafHi ⟨36, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨36, by decide⟩ i)
      (CT755Cell25.leafHi ⟨36, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4360 (main, cell 25 pos 40): `deltaX > 0` on the leaf box. -/
theorem dxp_4360 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨40, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨40, by decide⟩ i)
      (CT755Cell25.leafHi ⟨40, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨40, by decide⟩ i)
      (CT755Cell25.leafHi ⟨40, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4363 (main, cell 25 pos 43): `deltaX > 0` on the leaf box. -/
theorem dxp_4363 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨43, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨43, by decide⟩ i)
      (CT755Cell25.leafHi ⟨43, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨43, by decide⟩ i)
      (CT755Cell25.leafHi ⟨43, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4365 (main, cell 25 pos 45): `deltaX > 0` on the leaf box. -/
theorem dxp_4365 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨45, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨45, by decide⟩ i)
      (CT755Cell25.leafHi ⟨45, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨45, by decide⟩ i)
      (CT755Cell25.leafHi ⟨45, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4367 (main, cell 25 pos 47): `deltaX > 0` on the leaf box. -/
theorem dxp_4367 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨47, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨47, by decide⟩ i)
      (CT755Cell25.leafHi ⟨47, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨47, by decide⟩ i)
      (CT755Cell25.leafHi ⟨47, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4371 (main, cell 25 pos 51): `deltaX > 0` on the leaf box. -/
theorem dxp_4371 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨51, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨51, by decide⟩ i)
      (CT755Cell25.leafHi ⟨51, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨51, by decide⟩ i)
      (CT755Cell25.leafHi ⟨51, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4373 (main, cell 25 pos 53): `deltaX > 0` on the leaf box. -/
theorem dxp_4373 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨53, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨53, by decide⟩ i)
      (CT755Cell25.leafHi ⟨53, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨53, by decide⟩ i)
      (CT755Cell25.leafHi ⟨53, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4375 (main, cell 25 pos 55): `deltaX > 0` on the leaf box. -/
theorem dxp_4375 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨55, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨55, by decide⟩ i)
      (CT755Cell25.leafHi ⟨55, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨55, by decide⟩ i)
      (CT755Cell25.leafHi ⟨55, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4376 (main, cell 25 pos 56): `deltaX > 0` on the leaf box. -/
theorem dxp_4376 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨56, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨56, by decide⟩ i)
      (CT755Cell25.leafHi ⟨56, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨56, by decide⟩ i)
      (CT755Cell25.leafHi ⟨56, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4377 (main, cell 25 pos 57): `deltaX > 0` on the leaf box. -/
theorem dxp_4377 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨57, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨57, by decide⟩ i)
      (CT755Cell25.leafHi ⟨57, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨57, by decide⟩ i)
      (CT755Cell25.leafHi ⟨57, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4379 (main, cell 25 pos 59): `deltaX > 0` on the leaf box. -/
theorem dxp_4379 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨59, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨59, by decide⟩ i)
      (CT755Cell25.leafHi ⟨59, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨59, by decide⟩ i)
      (CT755Cell25.leafHi ⟨59, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4382 (main, cell 25 pos 62): `deltaX > 0` on the leaf box. -/
theorem dxp_4382 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨62, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨62, by decide⟩ i)
      (CT755Cell25.leafHi ⟨62, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨62, by decide⟩ i)
      (CT755Cell25.leafHi ⟨62, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4385 (main, cell 25 pos 65): `deltaX > 0` on the leaf box. -/
theorem dxp_4385 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨65, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨65, by decide⟩ i)
      (CT755Cell25.leafHi ⟨65, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨65, by decide⟩ i)
      (CT755Cell25.leafHi ⟨65, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4388 (main, cell 25 pos 68): `deltaX > 0` on the leaf box. -/
theorem dxp_4388 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨68, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨68, by decide⟩ i)
      (CT755Cell25.leafHi ⟨68, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨68, by decide⟩ i)
      (CT755Cell25.leafHi ⟨68, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4390 (main, cell 25 pos 70): `deltaX > 0` on the leaf box. -/
theorem dxp_4390 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨70, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨70, by decide⟩ i)
      (CT755Cell25.leafHi ⟨70, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨70, by decide⟩ i)
      (CT755Cell25.leafHi ⟨70, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4393 (main, cell 25 pos 73): `deltaX > 0` on the leaf box. -/
theorem dxp_4393 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨73, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨73, by decide⟩ i)
      (CT755Cell25.leafHi ⟨73, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨73, by decide⟩ i)
      (CT755Cell25.leafHi ⟨73, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4396 (main, cell 25 pos 76): `deltaX > 0` on the leaf box. -/
theorem dxp_4396 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨76, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨76, by decide⟩ i)
      (CT755Cell25.leafHi ⟨76, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨76, by decide⟩ i)
      (CT755Cell25.leafHi ⟨76, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4399 (main, cell 25 pos 79): `deltaX > 0` on the leaf box. -/
theorem dxp_4399 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨79, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨79, by decide⟩ i)
      (CT755Cell25.leafHi ⟨79, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨79, by decide⟩ i)
      (CT755Cell25.leafHi ⟨79, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4401 (main, cell 25 pos 81): `deltaX > 0` on the leaf box. -/
theorem dxp_4401 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨81, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨81, by decide⟩ i)
      (CT755Cell25.leafHi ⟨81, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨81, by decide⟩ i)
      (CT755Cell25.leafHi ⟨81, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4402 (main, cell 25 pos 82): `deltaX > 0` on the leaf box. -/
theorem dxp_4402 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨82, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨82, by decide⟩ i)
      (CT755Cell25.leafHi ⟨82, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨82, by decide⟩ i)
      (CT755Cell25.leafHi ⟨82, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4403 (main, cell 25 pos 83): `deltaX > 0` on the leaf box. -/
theorem dxp_4403 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨83, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨83, by decide⟩ i)
      (CT755Cell25.leafHi ⟨83, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨83, by decide⟩ i)
      (CT755Cell25.leafHi ⟨83, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4405 (main, cell 25 pos 85): `deltaX > 0` on the leaf box. -/
theorem dxp_4405 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨85, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨85, by decide⟩ i)
      (CT755Cell25.leafHi ⟨85, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨85, by decide⟩ i)
      (CT755Cell25.leafHi ⟨85, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4406 (main, cell 25 pos 86): `deltaX > 0` on the leaf box. -/
theorem dxp_4406 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨86, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨86, by decide⟩ i)
      (CT755Cell25.leafHi ⟨86, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨86, by decide⟩ i)
      (CT755Cell25.leafHi ⟨86, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4407 (main, cell 25 pos 87): `deltaX > 0` on the leaf box. -/
theorem dxp_4407 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨87, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨87, by decide⟩ i)
      (CT755Cell25.leafHi ⟨87, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨87, by decide⟩ i)
      (CT755Cell25.leafHi ⟨87, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4408 (main, cell 25 pos 88): `deltaX > 0` on the leaf box. -/
theorem dxp_4408 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨88, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨88, by decide⟩ i)
      (CT755Cell25.leafHi ⟨88, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨88, by decide⟩ i)
      (CT755Cell25.leafHi ⟨88, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4410 (main, cell 25 pos 90): `deltaX > 0` on the leaf box. -/
theorem dxp_4410 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨90, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨90, by decide⟩ i)
      (CT755Cell25.leafHi ⟨90, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨90, by decide⟩ i)
      (CT755Cell25.leafHi ⟨90, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4412 (main, cell 25 pos 92): `deltaX > 0` on the leaf box. -/
theorem dxp_4412 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨92, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨92, by decide⟩ i)
      (CT755Cell25.leafHi ⟨92, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨92, by decide⟩ i)
      (CT755Cell25.leafHi ⟨92, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4413 (main, cell 25 pos 93): `deltaX > 0` on the leaf box. -/
theorem dxp_4413 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨93, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨93, by decide⟩ i)
      (CT755Cell25.leafHi ⟨93, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨93, by decide⟩ i)
      (CT755Cell25.leafHi ⟨93, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4414 (main, cell 25 pos 94): `deltaX > 0` on the leaf box. -/
theorem dxp_4414 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨94, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨94, by decide⟩ i)
      (CT755Cell25.leafHi ⟨94, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨94, by decide⟩ i)
      (CT755Cell25.leafHi ⟨94, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4415 (main, cell 25 pos 95): `deltaX > 0` on the leaf box. -/
theorem dxp_4415 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨95, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨95, by decide⟩ i)
      (CT755Cell25.leafHi ⟨95, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨95, by decide⟩ i)
      (CT755Cell25.leafHi ⟨95, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4416 (main, cell 25 pos 96): `deltaX > 0` on the leaf box. -/
theorem dxp_4416 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨96, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨96, by decide⟩ i)
      (CT755Cell25.leafHi ⟨96, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨96, by decide⟩ i)
      (CT755Cell25.leafHi ⟨96, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4417 (main, cell 25 pos 97): `deltaX > 0` on the leaf box. -/
theorem dxp_4417 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨97, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨97, by decide⟩ i)
      (CT755Cell25.leafHi ⟨97, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨97, by decide⟩ i)
      (CT755Cell25.leafHi ⟨97, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4418 (main, cell 25 pos 98): `deltaX > 0` on the leaf box. -/
theorem dxp_4418 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨98, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨98, by decide⟩ i)
      (CT755Cell25.leafHi ⟨98, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨98, by decide⟩ i)
      (CT755Cell25.leafHi ⟨98, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4419 (main, cell 25 pos 99): `deltaX > 0` on the leaf box. -/
theorem dxp_4419 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨99, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨99, by decide⟩ i)
      (CT755Cell25.leafHi ⟨99, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨99, by decide⟩ i)
      (CT755Cell25.leafHi ⟨99, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4420 (main, cell 25 pos 100): `deltaX > 0` on the leaf box. -/
theorem dxp_4420 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨100, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨100, by decide⟩ i)
      (CT755Cell25.leafHi ⟨100, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨100, by decide⟩ i)
      (CT755Cell25.leafHi ⟨100, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4421 (main, cell 25 pos 101): `deltaX > 0` on the leaf box. -/
theorem dxp_4421 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨101, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨101, by decide⟩ i)
      (CT755Cell25.leafHi ⟨101, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨101, by decide⟩ i)
      (CT755Cell25.leafHi ⟨101, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4422 (main, cell 25 pos 102): `deltaX > 0` on the leaf box. -/
theorem dxp_4422 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨102, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨102, by decide⟩ i)
      (CT755Cell25.leafHi ⟨102, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨102, by decide⟩ i)
      (CT755Cell25.leafHi ⟨102, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4423 (main, cell 25 pos 103): `deltaX > 0` on the leaf box. -/
theorem dxp_4423 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨103, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨103, by decide⟩ i)
      (CT755Cell25.leafHi ⟨103, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨103, by decide⟩ i)
      (CT755Cell25.leafHi ⟨103, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4424 (main, cell 25 pos 104): `deltaX > 0` on the leaf box. -/
theorem dxp_4424 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨104, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨104, by decide⟩ i)
      (CT755Cell25.leafHi ⟨104, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨104, by decide⟩ i)
      (CT755Cell25.leafHi ⟨104, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4425 (main, cell 25 pos 105): `deltaX > 0` on the leaf box. -/
theorem dxp_4425 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨105, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨105, by decide⟩ i)
      (CT755Cell25.leafHi ⟨105, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨105, by decide⟩ i)
      (CT755Cell25.leafHi ⟨105, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4426 (main, cell 25 pos 106): `deltaX > 0` on the leaf box. -/
theorem dxp_4426 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨106, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨106, by decide⟩ i)
      (CT755Cell25.leafHi ⟨106, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨106, by decide⟩ i)
      (CT755Cell25.leafHi ⟨106, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4427 (main, cell 25 pos 107): `deltaX > 0` on the leaf box. -/
theorem dxp_4427 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨107, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨107, by decide⟩ i)
      (CT755Cell25.leafHi ⟨107, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨107, by decide⟩ i)
      (CT755Cell25.leafHi ⟨107, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4428 (main, cell 25 pos 108): `deltaX > 0` on the leaf box. -/
theorem dxp_4428 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨108, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨108, by decide⟩ i)
      (CT755Cell25.leafHi ⟨108, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨108, by decide⟩ i)
      (CT755Cell25.leafHi ⟨108, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4429 (main, cell 25 pos 109): `deltaX > 0` on the leaf box. -/
theorem dxp_4429 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨109, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨109, by decide⟩ i)
      (CT755Cell25.leafHi ⟨109, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨109, by decide⟩ i)
      (CT755Cell25.leafHi ⟨109, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4432 (main, cell 25 pos 112): `deltaX > 0` on the leaf box. -/
theorem dxp_4432 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨112, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨112, by decide⟩ i)
      (CT755Cell25.leafHi ⟨112, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨112, by decide⟩ i)
      (CT755Cell25.leafHi ⟨112, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4435 (main, cell 25 pos 115): `deltaX > 0` on the leaf box. -/
theorem dxp_4435 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨115, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨115, by decide⟩ i)
      (CT755Cell25.leafHi ⟨115, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨115, by decide⟩ i)
      (CT755Cell25.leafHi ⟨115, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4438 (main, cell 25 pos 118): `deltaX > 0` on the leaf box. -/
theorem dxp_4438 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨118, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨118, by decide⟩ i)
      (CT755Cell25.leafHi ⟨118, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨118, by decide⟩ i)
      (CT755Cell25.leafHi ⟨118, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4441 (main, cell 25 pos 121): `deltaX > 0` on the leaf box. -/
theorem dxp_4441 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨121, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨121, by decide⟩ i)
      (CT755Cell25.leafHi ⟨121, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨121, by decide⟩ i)
      (CT755Cell25.leafHi ⟨121, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4443 (main, cell 25 pos 123): `deltaX > 0` on the leaf box. -/
theorem dxp_4443 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨123, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨123, by decide⟩ i)
      (CT755Cell25.leafHi ⟨123, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨123, by decide⟩ i)
      (CT755Cell25.leafHi ⟨123, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4444 (main, cell 25 pos 124): `deltaX > 0` on the leaf box. -/
theorem dxp_4444 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨124, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨124, by decide⟩ i)
      (CT755Cell25.leafHi ⟨124, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨124, by decide⟩ i)
      (CT755Cell25.leafHi ⟨124, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4446 (main, cell 25 pos 126): `deltaX > 0` on the leaf box. -/
theorem dxp_4446 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨126, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨126, by decide⟩ i)
      (CT755Cell25.leafHi ⟨126, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨126, by decide⟩ i)
      (CT755Cell25.leafHi ⟨126, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4448 (main, cell 25 pos 128): `deltaX > 0` on the leaf box. -/
theorem dxp_4448 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨128, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨128, by decide⟩ i)
      (CT755Cell25.leafHi ⟨128, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨128, by decide⟩ i)
      (CT755Cell25.leafHi ⟨128, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4451 (main, cell 25 pos 131): `deltaX > 0` on the leaf box. -/
theorem dxp_4451 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨131, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨131, by decide⟩ i)
      (CT755Cell25.leafHi ⟨131, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨131, by decide⟩ i)
      (CT755Cell25.leafHi ⟨131, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4454 (main, cell 25 pos 134): `deltaX > 0` on the leaf box. -/
theorem dxp_4454 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨134, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨134, by decide⟩ i)
      (CT755Cell25.leafHi ⟨134, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨134, by decide⟩ i)
      (CT755Cell25.leafHi ⟨134, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4457 (main, cell 25 pos 137): `deltaX > 0` on the leaf box. -/
theorem dxp_4457 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨137, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨137, by decide⟩ i)
      (CT755Cell25.leafHi ⟨137, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨137, by decide⟩ i)
      (CT755Cell25.leafHi ⟨137, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4460 (main, cell 25 pos 140): `deltaX > 0` on the leaf box. -/
theorem dxp_4460 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨140, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨140, by decide⟩ i)
      (CT755Cell25.leafHi ⟨140, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨140, by decide⟩ i)
      (CT755Cell25.leafHi ⟨140, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4462 (main, cell 25 pos 142): `deltaX > 0` on the leaf box. -/
theorem dxp_4462 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨142, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨142, by decide⟩ i)
      (CT755Cell25.leafHi ⟨142, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨142, by decide⟩ i)
      (CT755Cell25.leafHi ⟨142, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4463 (main, cell 25 pos 143): `deltaX > 0` on the leaf box. -/
theorem dxp_4463 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨143, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨143, by decide⟩ i)
      (CT755Cell25.leafHi ⟨143, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨143, by decide⟩ i)
      (CT755Cell25.leafHi ⟨143, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4465 (main, cell 25 pos 145): `deltaX > 0` on the leaf box. -/
theorem dxp_4465 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨145, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨145, by decide⟩ i)
      (CT755Cell25.leafHi ⟨145, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨145, by decide⟩ i)
      (CT755Cell25.leafHi ⟨145, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4467 (main, cell 25 pos 147): `deltaX > 0` on the leaf box. -/
theorem dxp_4467 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨147, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨147, by decide⟩ i)
      (CT755Cell25.leafHi ⟨147, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨147, by decide⟩ i)
      (CT755Cell25.leafHi ⟨147, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4469 (main, cell 25 pos 149): `deltaX > 0` on the leaf box. -/
theorem dxp_4469 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨149, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨149, by decide⟩ i)
      (CT755Cell25.leafHi ⟨149, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨149, by decide⟩ i)
      (CT755Cell25.leafHi ⟨149, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4470 (main, cell 25 pos 150): `deltaX > 0` on the leaf box. -/
theorem dxp_4470 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨150, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨150, by decide⟩ i)
      (CT755Cell25.leafHi ⟨150, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨150, by decide⟩ i)
      (CT755Cell25.leafHi ⟨150, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4471 (main, cell 25 pos 151): `deltaX > 0` on the leaf box. -/
theorem dxp_4471 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨151, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨151, by decide⟩ i)
      (CT755Cell25.leafHi ⟨151, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨151, by decide⟩ i)
      (CT755Cell25.leafHi ⟨151, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4472 (main, cell 25 pos 152): `deltaX > 0` on the leaf box. -/
theorem dxp_4472 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨152, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨152, by decide⟩ i)
      (CT755Cell25.leafHi ⟨152, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨152, by decide⟩ i)
      (CT755Cell25.leafHi ⟨152, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4484 (main, cell 25 pos 164): `deltaX > 0` on the leaf box. -/
theorem dxp_4484 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨164, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨164, by decide⟩ i)
      (CT755Cell25.leafHi ⟨164, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨164, by decide⟩ i)
      (CT755Cell25.leafHi ⟨164, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4486 (main, cell 25 pos 166): `deltaX > 0` on the leaf box. -/
theorem dxp_4486 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨166, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨166, by decide⟩ i)
      (CT755Cell25.leafHi ⟨166, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨166, by decide⟩ i)
      (CT755Cell25.leafHi ⟨166, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4487 (main, cell 25 pos 167): `deltaX > 0` on the leaf box. -/
theorem dxp_4487 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨167, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨167, by decide⟩ i)
      (CT755Cell25.leafHi ⟨167, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨167, by decide⟩ i)
      (CT755Cell25.leafHi ⟨167, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4489 (main, cell 25 pos 169): `deltaX > 0` on the leaf box. -/
theorem dxp_4489 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨169, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨169, by decide⟩ i)
      (CT755Cell25.leafHi ⟨169, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨169, by decide⟩ i)
      (CT755Cell25.leafHi ⟨169, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4492 (main, cell 25 pos 172): `deltaX > 0` on the leaf box. -/
theorem dxp_4492 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨172, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨172, by decide⟩ i)
      (CT755Cell25.leafHi ⟨172, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨172, by decide⟩ i)
      (CT755Cell25.leafHi ⟨172, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4494 (main, cell 25 pos 174): `deltaX > 0` on the leaf box. -/
theorem dxp_4494 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨174, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨174, by decide⟩ i)
      (CT755Cell25.leafHi ⟨174, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨174, by decide⟩ i)
      (CT755Cell25.leafHi ⟨174, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4495 (main, cell 25 pos 175): `deltaX > 0` on the leaf box. -/
theorem dxp_4495 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨175, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨175, by decide⟩ i)
      (CT755Cell25.leafHi ⟨175, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨175, by decide⟩ i)
      (CT755Cell25.leafHi ⟨175, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4497 (main, cell 25 pos 177): `deltaX > 0` on the leaf box. -/
theorem dxp_4497 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨177, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨177, by decide⟩ i)
      (CT755Cell25.leafHi ⟨177, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨177, by decide⟩ i)
      (CT755Cell25.leafHi ⟨177, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4499 (main, cell 25 pos 179): `deltaX > 0` on the leaf box. -/
theorem dxp_4499 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨179, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨179, by decide⟩ i)
      (CT755Cell25.leafHi ⟨179, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨179, by decide⟩ i)
      (CT755Cell25.leafHi ⟨179, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4500 (main, cell 25 pos 180): `deltaX > 0` on the leaf box. -/
theorem dxp_4500 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨180, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨180, by decide⟩ i)
      (CT755Cell25.leafHi ⟨180, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨180, by decide⟩ i)
      (CT755Cell25.leafHi ⟨180, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4504 (main, cell 25 pos 184): `deltaX > 0` on the leaf box. -/
theorem dxp_4504 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨184, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨184, by decide⟩ i)
      (CT755Cell25.leafHi ⟨184, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨184, by decide⟩ i)
      (CT755Cell25.leafHi ⟨184, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4508 (main, cell 25 pos 188): `deltaX > 0` on the leaf box. -/
theorem dxp_4508 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨188, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨188, by decide⟩ i)
      (CT755Cell25.leafHi ⟨188, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨188, by decide⟩ i)
      (CT755Cell25.leafHi ⟨188, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4511 (main, cell 25 pos 191): `deltaX > 0` on the leaf box. -/
theorem dxp_4511 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨191, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨191, by decide⟩ i)
      (CT755Cell25.leafHi ⟨191, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨191, by decide⟩ i)
      (CT755Cell25.leafHi ⟨191, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4514 (main, cell 25 pos 194): `deltaX > 0` on the leaf box. -/
theorem dxp_4514 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨194, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨194, by decide⟩ i)
      (CT755Cell25.leafHi ⟨194, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨194, by decide⟩ i)
      (CT755Cell25.leafHi ⟨194, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4518 (main, cell 25 pos 198): `deltaX > 0` on the leaf box. -/
theorem dxp_4518 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨198, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨198, by decide⟩ i)
      (CT755Cell25.leafHi ⟨198, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨198, by decide⟩ i)
      (CT755Cell25.leafHi ⟨198, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4522 (main, cell 25 pos 202): `deltaX > 0` on the leaf box. -/
theorem dxp_4522 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨202, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨202, by decide⟩ i)
      (CT755Cell25.leafHi ⟨202, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨202, by decide⟩ i)
      (CT755Cell25.leafHi ⟨202, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4525 (main, cell 25 pos 205): `deltaX > 0` on the leaf box. -/
theorem dxp_4525 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨205, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨205, by decide⟩ i)
      (CT755Cell25.leafHi ⟨205, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨205, by decide⟩ i)
      (CT755Cell25.leafHi ⟨205, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4528 (main, cell 25 pos 208): `deltaX > 0` on the leaf box. -/
theorem dxp_4528 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨208, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨208, by decide⟩ i)
      (CT755Cell25.leafHi ⟨208, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨208, by decide⟩ i)
      (CT755Cell25.leafHi ⟨208, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4530 (main, cell 25 pos 210): `deltaX > 0` on the leaf box. -/
theorem dxp_4530 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨210, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨210, by decide⟩ i)
      (CT755Cell25.leafHi ⟨210, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨210, by decide⟩ i)
      (CT755Cell25.leafHi ⟨210, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4532 (main, cell 25 pos 212): `deltaX > 0` on the leaf box. -/
theorem dxp_4532 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨212, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨212, by decide⟩ i)
      (CT755Cell25.leafHi ⟨212, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨212, by decide⟩ i)
      (CT755Cell25.leafHi ⟨212, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4533 (main, cell 25 pos 213): `deltaX > 0` on the leaf box. -/
theorem dxp_4533 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨213, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨213, by decide⟩ i)
      (CT755Cell25.leafHi ⟨213, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨213, by decide⟩ i)
      (CT755Cell25.leafHi ⟨213, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4545 (main, cell 25 pos 225): `deltaX > 0` on the leaf box. -/
theorem dxp_4545 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨225, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨225, by decide⟩ i)
      (CT755Cell25.leafHi ⟨225, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨225, by decide⟩ i)
      (CT755Cell25.leafHi ⟨225, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4546 (main, cell 25 pos 226): `deltaX > 0` on the leaf box. -/
theorem dxp_4546 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨226, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨226, by decide⟩ i)
      (CT755Cell25.leafHi ⟨226, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨226, by decide⟩ i)
      (CT755Cell25.leafHi ⟨226, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4549 (main, cell 25 pos 229): `deltaX > 0` on the leaf box. -/
theorem dxp_4549 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨229, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨229, by decide⟩ i)
      (CT755Cell25.leafHi ⟨229, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨229, by decide⟩ i)
      (CT755Cell25.leafHi ⟨229, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4551 (main, cell 25 pos 231): `deltaX > 0` on the leaf box. -/
theorem dxp_4551 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨231, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨231, by decide⟩ i)
      (CT755Cell25.leafHi ⟨231, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨231, by decide⟩ i)
      (CT755Cell25.leafHi ⟨231, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4552 (main, cell 25 pos 232): `deltaX > 0` on the leaf box. -/
theorem dxp_4552 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨232, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨232, by decide⟩ i)
      (CT755Cell25.leafHi ⟨232, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨232, by decide⟩ i)
      (CT755Cell25.leafHi ⟨232, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4555 (main, cell 25 pos 235): `deltaX > 0` on the leaf box. -/
theorem dxp_4555 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨235, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨235, by decide⟩ i)
      (CT755Cell25.leafHi ⟨235, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨235, by decide⟩ i)
      (CT755Cell25.leafHi ⟨235, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4556 (main, cell 25 pos 236): `deltaX > 0` on the leaf box. -/
theorem dxp_4556 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨236, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨236, by decide⟩ i)
      (CT755Cell25.leafHi ⟨236, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨236, by decide⟩ i)
      (CT755Cell25.leafHi ⟨236, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4558 (main, cell 25 pos 238): `deltaX > 0` on the leaf box. -/
theorem dxp_4558 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨238, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨238, by decide⟩ i)
      (CT755Cell25.leafHi ⟨238, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨238, by decide⟩ i)
      (CT755Cell25.leafHi ⟨238, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4559 (main, cell 25 pos 239): `deltaX > 0` on the leaf box. -/
theorem dxp_4559 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨239, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨239, by decide⟩ i)
      (CT755Cell25.leafHi ⟨239, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨239, by decide⟩ i)
      (CT755Cell25.leafHi ⟨239, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4561 (main, cell 25 pos 241): `deltaX > 0` on the leaf box. -/
theorem dxp_4561 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨241, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨241, by decide⟩ i)
      (CT755Cell25.leafHi ⟨241, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨241, by decide⟩ i)
      (CT755Cell25.leafHi ⟨241, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4562 (main, cell 25 pos 242): `deltaX > 0` on the leaf box. -/
theorem dxp_4562 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨242, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨242, by decide⟩ i)
      (CT755Cell25.leafHi ⟨242, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨242, by decide⟩ i)
      (CT755Cell25.leafHi ⟨242, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4564 (main, cell 25 pos 244): `deltaX > 0` on the leaf box. -/
theorem dxp_4564 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨244, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨244, by decide⟩ i)
      (CT755Cell25.leafHi ⟨244, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨244, by decide⟩ i)
      (CT755Cell25.leafHi ⟨244, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4566 (main, cell 25 pos 246): `deltaX > 0` on the leaf box. -/
theorem dxp_4566 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨246, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨246, by decide⟩ i)
      (CT755Cell25.leafHi ⟨246, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨246, by decide⟩ i)
      (CT755Cell25.leafHi ⟨246, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4569 (main, cell 25 pos 249): `deltaX > 0` on the leaf box. -/
theorem dxp_4569 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨249, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨249, by decide⟩ i)
      (CT755Cell25.leafHi ⟨249, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨249, by decide⟩ i)
      (CT755Cell25.leafHi ⟨249, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4572 (main, cell 25 pos 252): `deltaX > 0` on the leaf box. -/
theorem dxp_4572 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨252, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨252, by decide⟩ i)
      (CT755Cell25.leafHi ⟨252, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨252, by decide⟩ i)
      (CT755Cell25.leafHi ⟨252, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4575 (main, cell 25 pos 255): `deltaX > 0` on the leaf box. -/
theorem dxp_4575 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨255, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨255, by decide⟩ i)
      (CT755Cell25.leafHi ⟨255, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨255, by decide⟩ i)
      (CT755Cell25.leafHi ⟨255, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4578 (main, cell 25 pos 258): `deltaX > 0` on the leaf box. -/
theorem dxp_4578 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨258, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨258, by decide⟩ i)
      (CT755Cell25.leafHi ⟨258, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨258, by decide⟩ i)
      (CT755Cell25.leafHi ⟨258, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4580 (main, cell 25 pos 260): `deltaX > 0` on the leaf box. -/
theorem dxp_4580 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨260, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨260, by decide⟩ i)
      (CT755Cell25.leafHi ⟨260, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨260, by decide⟩ i)
      (CT755Cell25.leafHi ⟨260, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4582 (main, cell 25 pos 262): `deltaX > 0` on the leaf box. -/
theorem dxp_4582 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨262, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨262, by decide⟩ i)
      (CT755Cell25.leafHi ⟨262, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨262, by decide⟩ i)
      (CT755Cell25.leafHi ⟨262, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4584 (main, cell 25 pos 264): `deltaX > 0` on the leaf box. -/
theorem dxp_4584 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨264, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨264, by decide⟩ i)
      (CT755Cell25.leafHi ⟨264, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨264, by decide⟩ i)
      (CT755Cell25.leafHi ⟨264, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4587 (main, cell 25 pos 267): `deltaX > 0` on the leaf box. -/
theorem dxp_4587 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨267, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨267, by decide⟩ i)
      (CT755Cell25.leafHi ⟨267, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨267, by decide⟩ i)
      (CT755Cell25.leafHi ⟨267, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4590 (main, cell 25 pos 270): `deltaX > 0` on the leaf box. -/
theorem dxp_4590 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨270, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨270, by decide⟩ i)
      (CT755Cell25.leafHi ⟨270, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨270, by decide⟩ i)
      (CT755Cell25.leafHi ⟨270, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4593 (main, cell 25 pos 273): `deltaX > 0` on the leaf box. -/
theorem dxp_4593 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨273, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨273, by decide⟩ i)
      (CT755Cell25.leafHi ⟨273, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨273, by decide⟩ i)
      (CT755Cell25.leafHi ⟨273, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4596 (main, cell 25 pos 276): `deltaX > 0` on the leaf box. -/
theorem dxp_4596 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨276, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨276, by decide⟩ i)
      (CT755Cell25.leafHi ⟨276, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨276, by decide⟩ i)
      (CT755Cell25.leafHi ⟨276, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4599 (main, cell 25 pos 279): `deltaX > 0` on the leaf box. -/
theorem dxp_4599 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨279, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨279, by decide⟩ i)
      (CT755Cell25.leafHi ⟨279, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨279, by decide⟩ i)
      (CT755Cell25.leafHi ⟨279, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4601 (main, cell 25 pos 281): `deltaX > 0` on the leaf box. -/
theorem dxp_4601 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨281, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨281, by decide⟩ i)
      (CT755Cell25.leafHi ⟨281, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨281, by decide⟩ i)
      (CT755Cell25.leafHi ⟨281, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4603 (main, cell 25 pos 283): `deltaX > 0` on the leaf box. -/
theorem dxp_4603 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨283, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨283, by decide⟩ i)
      (CT755Cell25.leafHi ⟨283, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨283, by decide⟩ i)
      (CT755Cell25.leafHi ⟨283, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4605 (main, cell 25 pos 285): `deltaX > 0` on the leaf box. -/
theorem dxp_4605 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨285, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨285, by decide⟩ i)
      (CT755Cell25.leafHi ⟨285, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨285, by decide⟩ i)
      (CT755Cell25.leafHi ⟨285, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4608 (main, cell 25 pos 288): `deltaX > 0` on the leaf box. -/
theorem dxp_4608 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨288, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨288, by decide⟩ i)
      (CT755Cell25.leafHi ⟨288, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨288, by decide⟩ i)
      (CT755Cell25.leafHi ⟨288, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4610 (main, cell 25 pos 290): `deltaX > 0` on the leaf box. -/
theorem dxp_4610 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨290, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨290, by decide⟩ i)
      (CT755Cell25.leafHi ⟨290, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨290, by decide⟩ i)
      (CT755Cell25.leafHi ⟨290, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4611 (main, cell 25 pos 291): `deltaX > 0` on the leaf box. -/
theorem dxp_4611 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨291, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨291, by decide⟩ i)
      (CT755Cell25.leafHi ⟨291, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨291, by decide⟩ i)
      (CT755Cell25.leafHi ⟨291, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4612 (main, cell 25 pos 292): `deltaX > 0` on the leaf box. -/
theorem dxp_4612 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨292, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨292, by decide⟩ i)
      (CT755Cell25.leafHi ⟨292, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨292, by decide⟩ i)
      (CT755Cell25.leafHi ⟨292, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4613 (main, cell 25 pos 293): `deltaX > 0` on the leaf box. -/
theorem dxp_4613 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨293, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨293, by decide⟩ i)
      (CT755Cell25.leafHi ⟨293, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨293, by decide⟩ i)
      (CT755Cell25.leafHi ⟨293, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4614 (main, cell 25 pos 294): `deltaX > 0` on the leaf box. -/
theorem dxp_4614 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨294, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨294, by decide⟩ i)
      (CT755Cell25.leafHi ⟨294, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨294, by decide⟩ i)
      (CT755Cell25.leafHi ⟨294, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4615 (main, cell 25 pos 295): `deltaX > 0` on the leaf box. -/
theorem dxp_4615 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨295, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨295, by decide⟩ i)
      (CT755Cell25.leafHi ⟨295, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨295, by decide⟩ i)
      (CT755Cell25.leafHi ⟨295, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4617 (main, cell 25 pos 297): `deltaX > 0` on the leaf box. -/
theorem dxp_4617 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨297, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨297, by decide⟩ i)
      (CT755Cell25.leafHi ⟨297, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨297, by decide⟩ i)
      (CT755Cell25.leafHi ⟨297, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4618 (main, cell 25 pos 298): `deltaX > 0` on the leaf box. -/
theorem dxp_4618 (x : Fin 6 → ℝ)
    (hx : (CT755Cell25.leafB ⟨298, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell25.leafLo ⟨298, by decide⟩ i)
      (CT755Cell25.leafHi ⟨298, by decide⟩ i))
    (fun i => halfQ (CT755Cell25.leafLo ⟨298, by decide⟩ i)
      (CT755Cell25.leafHi ⟨298, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- The cell leaves as one dispatch. -/
theorem all_leaves (j : Fin 299) : ∀ x : Fin 6 → ℝ,
    (CT755Cell25.leafB j).mem x → SB755.P x := by
  intro x hx
  fin_cases j
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨0, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨0, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4320.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨1, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨1, by decide⟩ i)
        (hx i).1)
      (dxp_4321 x hx)
      (P2LmainB84.L4321.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨2, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨2, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4322.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨3, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨3, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4323.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨4, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨4, by decide⟩ i)
        (hx i).1)
      (dxp_4324 x hx)
      (P2LmainB84.L4324.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨5, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨5, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4325.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨6, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨6, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4326.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨7, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨7, by decide⟩ i)
        (hx i).1)
      (dxp_4327 x hx)
      (P2LmainB84.L4327.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨8, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨8, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4328.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨9, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨9, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4329.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨10, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨10, by decide⟩ i)
        (hx i).1)
      (dxp_4330 x hx)
      (P2LmainB84.L4330.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨11, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨11, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4331.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨12, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨12, by decide⟩ i)
        (hx i).1)
      (dxp_4332 x hx)
      (P2LmainB84.L4332.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨13, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨13, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4333.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨14, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨14, by decide⟩ i)
        (hx i).1)
      (dxp_4334 x hx)
      (P2LmainB84.L4334.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨15, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨15, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4335.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨16, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨16, by decide⟩ i)
        (hx i).1)
      (dxp_4336 x hx)
      (P2LmainB84.L4336.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨17, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨17, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4337.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨18, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨18, by decide⟩ i)
        (hx i).1)
      (dxp_4338 x hx)
      (P2LmainB85.L4338.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨19, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨19, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4339.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨20, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨20, by decide⟩ i)
        (hx i).1)
      (dxp_4340 x hx)
      (P2LmainB85.L4340.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨21, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨21, by decide⟩ i)
        (hx i).1)
      (dxp_4341 x hx)
      (P2LmainB85.L4341.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨22, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨22, by decide⟩ i)
        (hx i).1)
      (dxp_4342 x hx)
      (P2LmainB85.L4342.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨23, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨23, by decide⟩ i)
        (hx i).1)
      (dxp_4343 x hx)
      (P2LmainB85.L4343.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨24, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨24, by decide⟩ i)
        (hx i).1)
      (dxp_4344 x hx)
      (P2LmainB85.L4344.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨25, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨25, by decide⟩ i)
        (hx i).1)
      (dxp_4345 x hx)
      (P2LmainB85.L4345.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨26, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨26, by decide⟩ i)
        (hx i).1)
      (dxp_4346 x hx)
      (P2LmainB85.L4346.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨27, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨27, by decide⟩ i)
        (hx i).1)
      (dxp_4347 x hx)
      (P2LmainB85.L4347.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨28, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨28, by decide⟩ i)
        (hx i).1)
      (dxp_4348 x hx)
      (P2LmainB85.L4348.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨29, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨29, by decide⟩ i)
        (hx i).1)
      (dxp_4349 x hx)
      (P2LmainB85.L4349.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨30, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨30, by decide⟩ i)
        (hx i).1)
      (dxp_4350 x hx)
      (P2LmainB85.L4350.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨31, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨31, by decide⟩ i)
        (hx i).1)
      (dxp_4351 x hx)
      (P2LmainB85.L4351.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨32, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨32, by decide⟩ i)
        (hx i).1)
      (dxp_4352 x hx)
      (P2LmainB85.L4352.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨33, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨33, by decide⟩ i)
        (hx i).1)
      (dxp_4353 x hx)
      (P2LmainB85.L4353.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨34, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨34, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4354.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L4355.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨36, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨36, by decide⟩ i)
        (hx i).1)
      (dxp_4356 x hx)
      (P2LmainB85.L4356.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L4357.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L4358.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨39, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨39, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4359.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨40, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨40, by decide⟩ i)
        (hx i).1)
      (dxp_4360 x hx)
      (P2LmainB85.L4360.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L4361.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L4362.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨43, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨43, by decide⟩ i)
        (hx i).1)
      (dxp_4363 x hx)
      (P2LmainB85.L4363.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L4364.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨45, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨45, by decide⟩ i)
        (hx i).1)
      (dxp_4365 x hx)
      (P2LmainB85.L4365.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L4366.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨47, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨47, by decide⟩ i)
        (hx i).1)
      (dxp_4367 x hx)
      (P2LmainB85.L4367.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L4368.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L4369.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨50, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨50, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4370.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨51, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨51, by decide⟩ i)
        (hx i).1)
      (dxp_4371 x hx)
      (P2LmainB85.L4371.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L4372.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨53, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨53, by decide⟩ i)
        (hx i).1)
      (dxp_4373 x hx)
      (P2LmainB85.L4373.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L4374.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨55, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨55, by decide⟩ i)
        (hx i).1)
      (dxp_4375 x hx)
      (P2LmainB85.L4375.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨56, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨56, by decide⟩ i)
        (hx i).1)
      (dxp_4376 x hx)
      (P2LmainB85.L4376.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨57, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨57, by decide⟩ i)
        (hx i).1)
      (dxp_4377 x hx)
      (P2LmainB85.L4377.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨58, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨58, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4378.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨59, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨59, by decide⟩ i)
        (hx i).1)
      (dxp_4379 x hx)
      (P2LmainB86.L4379.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨60, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨60, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4380.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨61, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨61, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4381.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨62, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨62, by decide⟩ i)
        (hx i).1)
      (dxp_4382 x hx)
      (P2LmainB86.L4382.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨63, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨63, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4383.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨64, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨64, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4384.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨65, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨65, by decide⟩ i)
        (hx i).1)
      (dxp_4385 x hx)
      (P2LmainB86.L4385.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨66, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨66, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4386.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨67, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨67, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4387.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨68, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨68, by decide⟩ i)
        (hx i).1)
      (dxp_4388 x hx)
      (P2LmainB86.L4388.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨69, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨69, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4389.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨70, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨70, by decide⟩ i)
        (hx i).1)
      (dxp_4390 x hx)
      (P2LmainB86.L4390.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨71, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨71, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4391.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨72, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨72, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4392.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨73, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨73, by decide⟩ i)
        (hx i).1)
      (dxp_4393 x hx)
      (P2LmainB86.L4393.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨74, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨74, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4394.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨75, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨75, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4395.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨76, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨76, by decide⟩ i)
        (hx i).1)
      (dxp_4396 x hx)
      (P2LmainB86.L4396.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨77, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨77, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4397.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨78, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨78, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4398.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨79, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨79, by decide⟩ i)
        (hx i).1)
      (dxp_4399 x hx)
      (P2LmainB86.L4399.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨80, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨80, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4400.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨81, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨81, by decide⟩ i)
        (hx i).1)
      (dxp_4401 x hx)
      (P2LmainB86.L4401.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨82, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨82, by decide⟩ i)
        (hx i).1)
      (dxp_4402 x hx)
      (P2LmainB86.L4402.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨83, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨83, by decide⟩ i)
        (hx i).1)
      (dxp_4403 x hx)
      (P2LmainB86.L4403.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨84, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨84, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4404.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨85, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨85, by decide⟩ i)
        (hx i).1)
      (dxp_4405 x hx)
      (P2LmainB86.L4405.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨86, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨86, by decide⟩ i)
        (hx i).1)
      (dxp_4406 x hx)
      (P2LmainB86.L4406.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨87, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨87, by decide⟩ i)
        (hx i).1)
      (dxp_4407 x hx)
      (P2LmainB86.L4407.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨88, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨88, by decide⟩ i)
        (hx i).1)
      (dxp_4408 x hx)
      (P2LmainB86.L4408.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨89, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨89, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4409.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨90, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨90, by decide⟩ i)
        (hx i).1)
      (dxp_4410 x hx)
      (P2LmainB86.L4410.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨91, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨91, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4411.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨92, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨92, by decide⟩ i)
        (hx i).1)
      (dxp_4412 x hx)
      (P2LmainB86.L4412.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨93, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨93, by decide⟩ i)
        (hx i).1)
      (dxp_4413 x hx)
      (P2LmainB86.L4413.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨94, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨94, by decide⟩ i)
        (hx i).1)
      (dxp_4414 x hx)
      (P2LmainB86.L4414.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨95, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨95, by decide⟩ i)
        (hx i).1)
      (dxp_4415 x hx)
      (P2LmainB86.L4415.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨96, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨96, by decide⟩ i)
        (hx i).1)
      (dxp_4416 x hx)
      (P2LmainB86.L4416.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨97, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨97, by decide⟩ i)
        (hx i).1)
      (dxp_4417 x hx)
      (P2LmainB86.L4417.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨98, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨98, by decide⟩ i)
        (hx i).1)
      (dxp_4418 x hx)
      (P2LmainB86.L4418.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨99, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨99, by decide⟩ i)
        (hx i).1)
      (dxp_4419 x hx)
      (P2LmainB86.L4419.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨100, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨100, by decide⟩ i)
        (hx i).1)
      (dxp_4420 x hx)
      (P2LmainB86.L4420.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨101, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨101, by decide⟩ i)
        (hx i).1)
      (dxp_4421 x hx)
      (P2LmainB87.L4421.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨102, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨102, by decide⟩ i)
        (hx i).1)
      (dxp_4422 x hx)
      (P2LmainB87.L4422.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨103, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨103, by decide⟩ i)
        (hx i).1)
      (dxp_4423 x hx)
      (P2LmainB87.L4423.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨104, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨104, by decide⟩ i)
        (hx i).1)
      (dxp_4424 x hx)
      (P2LmainB87.L4424.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨105, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨105, by decide⟩ i)
        (hx i).1)
      (dxp_4425 x hx)
      (P2LmainB87.L4425.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨106, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨106, by decide⟩ i)
        (hx i).1)
      (dxp_4426 x hx)
      (P2LmainB87.L4426.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨107, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨107, by decide⟩ i)
        (hx i).1)
      (dxp_4427 x hx)
      (P2LmainB87.L4427.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨108, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨108, by decide⟩ i)
        (hx i).1)
      (dxp_4428 x hx)
      (P2LmainB87.L4428.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨109, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨109, by decide⟩ i)
        (hx i).1)
      (dxp_4429 x hx)
      (P2LmainB87.L4429.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨110, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨110, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4430.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨111, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨111, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4431.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨112, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨112, by decide⟩ i)
        (hx i).1)
      (dxp_4432 x hx)
      (P2LmainB87.L4432.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨113, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨113, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4433.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨114, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨114, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4434.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨115, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨115, by decide⟩ i)
        (hx i).1)
      (dxp_4435 x hx)
      (P2LmainB87.L4435.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨116, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨116, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4436.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨117, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨117, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4437.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨118, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨118, by decide⟩ i)
        (hx i).1)
      (dxp_4438 x hx)
      (P2LmainB87.L4438.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨119, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨119, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4439.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨120, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨120, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4440.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨121, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨121, by decide⟩ i)
        (hx i).1)
      (dxp_4441 x hx)
      (P2LmainB87.L4441.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨122, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨122, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4442.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨123, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨123, by decide⟩ i)
        (hx i).1)
      (dxp_4443 x hx)
      (P2LmainB87.L4443.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨124, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨124, by decide⟩ i)
        (hx i).1)
      (dxp_4444 x hx)
      (P2LmainB87.L4444.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨125, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨125, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4445.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨126, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨126, by decide⟩ i)
        (hx i).1)
      (dxp_4446 x hx)
      (P2LmainB87.L4446.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨127, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨127, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4447.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨128, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨128, by decide⟩ i)
        (hx i).1)
      (dxp_4448 x hx)
      (P2LmainB87.L4448.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨129, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨129, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4449.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨130, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨130, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4450.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨131, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨131, by decide⟩ i)
        (hx i).1)
      (dxp_4451 x hx)
      (P2LmainB87.L4451.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨132, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨132, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4452.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨133, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨133, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4453.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨134, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨134, by decide⟩ i)
        (hx i).1)
      (dxp_4454 x hx)
      (P2LmainB87.L4454.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨135, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨135, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4455.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨136, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨136, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4456.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨137, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨137, by decide⟩ i)
        (hx i).1)
      (dxp_4457 x hx)
      (P2LmainB87.L4457.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨138, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨138, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4458.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨139, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨139, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4459.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨140, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨140, by decide⟩ i)
        (hx i).1)
      (dxp_4460 x hx)
      (P2LmainB87.L4460.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨141, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨141, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4461.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨142, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨142, by decide⟩ i)
        (hx i).1)
      (dxp_4462 x hx)
      (P2LmainB87.L4462.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨143, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨143, by decide⟩ i)
        (hx i).1)
      (dxp_4463 x hx)
      (P2LmainB87.L4463.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨144, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨144, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4464.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨145, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨145, by decide⟩ i)
        (hx i).1)
      (dxp_4465 x hx)
      (P2LmainB87.L4465.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨146, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨146, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4466.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨147, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨147, by decide⟩ i)
        (hx i).1)
      (dxp_4467 x hx)
      (P2LmainB87.L4467.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨148, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨148, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4468.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨149, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨149, by decide⟩ i)
        (hx i).1)
      (dxp_4469 x hx)
      (P2LmainB88.L4469.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨150, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨150, by decide⟩ i)
        (hx i).1)
      (dxp_4470 x hx)
      (P2LmainB88.L4470.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨151, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨151, by decide⟩ i)
        (hx i).1)
      (dxp_4471 x hx)
      (P2LmainB88.L4471.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨152, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨152, by decide⟩ i)
        (hx i).1)
      (dxp_4472 x hx)
      (P2LmainB88.L4472.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L4473.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨154, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨154, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4474.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L4475.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨156, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨156, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4476.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L4477.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L4478.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨159, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨159, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4479.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L4480.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨161, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨161, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4481.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L4482.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L4483.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨164, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨164, by decide⟩ i)
        (hx i).1)
      (dxp_4484 x hx)
      (P2LmainB88.L4484.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L4485.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨166, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨166, by decide⟩ i)
        (hx i).1)
      (dxp_4486 x hx)
      (P2LmainB88.L4486.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨167, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨167, by decide⟩ i)
        (hx i).1)
      (dxp_4487 x hx)
      (P2LmainB88.L4487.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L4488.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨169, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨169, by decide⟩ i)
        (hx i).1)
      (dxp_4489 x hx)
      (P2LmainB88.L4489.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L4490.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L4491.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨172, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨172, by decide⟩ i)
        (hx i).1)
      (dxp_4492 x hx)
      (P2LmainB88.L4492.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L4493.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨174, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨174, by decide⟩ i)
        (hx i).1)
      (dxp_4494 x hx)
      (P2LmainB88.L4494.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨175, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨175, by decide⟩ i)
        (hx i).1)
      (dxp_4495 x hx)
      (P2LmainB88.L4495.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L4496.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨177, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨177, by decide⟩ i)
        (hx i).1)
      (dxp_4497 x hx)
      (P2LmainB88.L4497.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L4498.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨179, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨179, by decide⟩ i)
        (hx i).1)
      (dxp_4499 x hx)
      (P2LmainB88.L4499.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨180, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨180, by decide⟩ i)
        (hx i).1)
      (dxp_4500 x hx)
      (P2LmainB88.L4500.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨181, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨181, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4501.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L4502.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨183, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨183, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4503.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨184, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨184, by decide⟩ i)
        (hx i).1)
      (dxp_4504 x hx)
      (P2LmainB88.L4504.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L4505.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L4506.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨187, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨187, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4507.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨188, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨188, by decide⟩ i)
        (hx i).1)
      (dxp_4508 x hx)
      (P2LmainB88.L4508.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L4509.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L4510.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨191, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨191, by decide⟩ i)
        (hx i).1)
      (dxp_4511 x hx)
      (P2LmainB88.L4511.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L4512.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L4513.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨194, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨194, by decide⟩ i)
        (hx i).1)
      (dxp_4514 x hx)
      (P2LmainB88.L4514.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L4515.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L4516.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨197, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨197, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4517.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨198, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨198, by decide⟩ i)
        (hx i).1)
      (dxp_4518 x hx)
      (P2LmainB88.L4518.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L4519.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L4520.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨201, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨201, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4521.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨202, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨202, by decide⟩ i)
        (hx i).1)
      (dxp_4522 x hx)
      (P2LmainB88.L4522.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L4523.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L4524.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨205, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨205, by decide⟩ i)
        (hx i).1)
      (dxp_4525 x hx)
      (P2LmainB88.L4525.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L4526.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L4527.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨208, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨208, by decide⟩ i)
        (hx i).1)
      (dxp_4528 x hx)
      (P2LmainB88.L4528.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L4529.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨210, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨210, by decide⟩ i)
        (hx i).1)
      (dxp_4530 x hx)
      (P2LmainB88.L4530.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L4531.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨212, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨212, by decide⟩ i)
        (hx i).1)
      (dxp_4532 x hx)
      (P2LmainB88.L4532.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨213, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨213, by decide⟩ i)
        (hx i).1)
      (dxp_4533 x hx)
      (P2LmainB88.L4533.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L4534.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨215, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨215, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4535.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L4536.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨217, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨217, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4537.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L4538.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L4539.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨220, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨220, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4540.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L4541.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨222, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨222, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4542.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L4543.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L4544.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨225, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨225, by decide⟩ i)
        (hx i).1)
      (dxp_4545 x hx)
      (P2LmainB89.L4545.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨226, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨226, by decide⟩ i)
        (hx i).1)
      (dxp_4546 x hx)
      (P2LmainB89.L4546.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L4547.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨228, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨228, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4548.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨229, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨229, by decide⟩ i)
        (hx i).1)
      (dxp_4549 x hx)
      (P2LmainB89.L4549.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L4550.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨231, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨231, by decide⟩ i)
        (hx i).1)
      (dxp_4551 x hx)
      (P2LmainB89.L4551.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨232, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨232, by decide⟩ i)
        (hx i).1)
      (dxp_4552 x hx)
      (P2LmainB89.L4552.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L4553.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L4554.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨235, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨235, by decide⟩ i)
        (hx i).1)
      (dxp_4555 x hx)
      (P2LmainB89.L4555.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨236, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨236, by decide⟩ i)
        (hx i).1)
      (dxp_4556 x hx)
      (P2LmainB89.L4556.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L4557.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨238, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨238, by decide⟩ i)
        (hx i).1)
      (dxp_4558 x hx)
      (P2LmainB89.L4558.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨239, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨239, by decide⟩ i)
        (hx i).1)
      (dxp_4559 x hx)
      (P2LmainB89.L4559.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L4560.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨241, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨241, by decide⟩ i)
        (hx i).1)
      (dxp_4561 x hx)
      (P2LmainB89.L4561.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨242, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨242, by decide⟩ i)
        (hx i).1)
      (dxp_4562 x hx)
      (P2LmainB89.L4562.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L4563.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨244, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨244, by decide⟩ i)
        (hx i).1)
      (dxp_4564 x hx)
      (P2LmainB89.L4564.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L4565.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨246, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨246, by decide⟩ i)
        (hx i).1)
      (dxp_4566 x hx)
      (P2LmainB89.L4566.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨247, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨247, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4567.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨248, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨248, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4568.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨249, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨249, by decide⟩ i)
        (hx i).1)
      (dxp_4569 x hx)
      (P2LmainB89.L4569.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨250, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨250, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4570.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨251, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨251, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4571.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨252, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨252, by decide⟩ i)
        (hx i).1)
      (dxp_4572 x hx)
      (P2LmainB89.L4572.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨253, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨253, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4573.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨254, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨254, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4574.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨255, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨255, by decide⟩ i)
        (hx i).1)
      (dxp_4575 x hx)
      (P2LmainB89.L4575.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨256, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨256, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4576.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨257, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨257, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4577.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨258, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨258, by decide⟩ i)
        (hx i).1)
      (dxp_4578 x hx)
      (P2LmainB89.L4578.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨259, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨259, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4579.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨260, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨260, by decide⟩ i)
        (hx i).1)
      (dxp_4580 x hx)
      (P2LmainB89.L4580.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨261, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨261, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4581.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨262, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨262, by decide⟩ i)
        (hx i).1)
      (dxp_4582 x hx)
      (P2LmainB89.L4582.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨263, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨263, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4583.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨264, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨264, by decide⟩ i)
        (hx i).1)
      (dxp_4584 x hx)
      (P2LmainB89.L4584.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨265, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨265, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4585.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨266, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨266, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4586.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨267, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨267, by decide⟩ i)
        (hx i).1)
      (dxp_4587 x hx)
      (P2LmainB89.L4587.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨268, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨268, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4588.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨269, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨269, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4589.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨270, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨270, by decide⟩ i)
        (hx i).1)
      (dxp_4590 x hx)
      (P2LmainB89.L4590.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨271, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨271, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4591.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨272, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨272, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4592.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨273, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨273, by decide⟩ i)
        (hx i).1)
      (dxp_4593 x hx)
      (P2LmainB89.L4593.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨274, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨274, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4594.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨275, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨275, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4595.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨276, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨276, by decide⟩ i)
        (hx i).1)
      (dxp_4596 x hx)
      (P2LmainB89.L4596.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨277, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨277, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4597.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨278, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨278, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4598.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨279, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨279, by decide⟩ i)
        (hx i).1)
      (dxp_4599 x hx)
      (P2LmainB89.L4599.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨280, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨280, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4600.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨281, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨281, by decide⟩ i)
        (hx i).1)
      (dxp_4601 x hx)
      (P2LmainB90.L4601.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨282, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨282, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4602.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨283, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨283, by decide⟩ i)
        (hx i).1)
      (dxp_4603 x hx)
      (P2LmainB90.L4603.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨284, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨284, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4604.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨285, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨285, by decide⟩ i)
        (hx i).1)
      (dxp_4605 x hx)
      (P2LmainB90.L4605.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨286, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨286, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4606.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨287, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨287, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4607.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨288, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨288, by decide⟩ i)
        (hx i).1)
      (dxp_4608 x hx)
      (P2LmainB90.L4608.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨289, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨289, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4609.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨290, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨290, by decide⟩ i)
        (hx i).1)
      (dxp_4610 x hx)
      (P2LmainB90.L4610.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨291, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨291, by decide⟩ i)
        (hx i).1)
      (dxp_4611 x hx)
      (P2LmainB90.L4611.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨292, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨292, by decide⟩ i)
        (hx i).1)
      (dxp_4612 x hx)
      (P2LmainB90.L4612.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨293, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨293, by decide⟩ i)
        (hx i).1)
      (dxp_4613 x hx)
      (P2LmainB90.L4613.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨294, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨294, by decide⟩ i)
        (hx i).1)
      (dxp_4614 x hx)
      (P2LmainB90.L4614.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨295, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨295, by decide⟩ i)
        (hx i).1)
      (dxp_4615 x hx)
      (P2LmainB90.L4615.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨296, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨296, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B4.L4616.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨297, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨297, by decide⟩ i)
        (hx i).1)
      (dxp_4617 x hx)
      (P2LmainB90.L4617.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell25.leafLo ⟨298, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨298, by decide⟩ i)
        (hx i).1)
      (dxp_4618 x hx)
      (P2LmainB90.L4618.target_pos x hx)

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
