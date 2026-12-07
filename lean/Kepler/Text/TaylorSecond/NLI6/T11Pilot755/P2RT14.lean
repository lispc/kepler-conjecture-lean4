/-
P2RT14 — lane `t11-222-land-w1` (2026-12-06).

Cell 14: 210 leaves (main:118, c135:86, s45:6).
Per-leaf disjunct dispatch + the cell cover through `CT755Cell14.coverTree`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.DeltaXTaylor
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Disj
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc135B6
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc135B7
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB38
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB39
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB40
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB41
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB42
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB43
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Ls45B1

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot755
namespace RT755Cell14

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero toQ_lt toQ_dZero)

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section

/-- Every cell leaf box has a strictly positive lower corner. -/
theorem leafLo_pos (j : Fin 210) (i : Fin 6) :
    (0 : ℚ) < ((CT755Cell14.leafLo j i).toQ) := by
  have h : (dZero.lt (CT755Cell14.leafLo j i)) = true := by
    revert j i
    decide +kernel
  have h2 := (toQ_lt dZero (CT755Cell14.leafLo j i)).mp h
  rwa [toQ_dZero] at h2

/-- Leaf 2347 (main, cell 14 pos 3): `deltaX > 0` on the leaf box. -/
theorem dxp_2347 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨3, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨3, by decide⟩ i)
      (CT755Cell14.leafHi ⟨3, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨3, by decide⟩ i)
      (CT755Cell14.leafHi ⟨3, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2349 (main, cell 14 pos 5): `deltaX > 0` on the leaf box. -/
theorem dxp_2349 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨5, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨5, by decide⟩ i)
      (CT755Cell14.leafHi ⟨5, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨5, by decide⟩ i)
      (CT755Cell14.leafHi ⟨5, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2351 (main, cell 14 pos 7): `deltaX > 0` on the leaf box. -/
theorem dxp_2351 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨7, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨7, by decide⟩ i)
      (CT755Cell14.leafHi ⟨7, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨7, by decide⟩ i)
      (CT755Cell14.leafHi ⟨7, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2353 (main, cell 14 pos 9): `deltaX > 0` on the leaf box. -/
theorem dxp_2353 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨9, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨9, by decide⟩ i)
      (CT755Cell14.leafHi ⟨9, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨9, by decide⟩ i)
      (CT755Cell14.leafHi ⟨9, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2355 (main, cell 14 pos 11): `deltaX > 0` on the leaf box. -/
theorem dxp_2355 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨11, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨11, by decide⟩ i)
      (CT755Cell14.leafHi ⟨11, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨11, by decide⟩ i)
      (CT755Cell14.leafHi ⟨11, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2356 (main, cell 14 pos 12): `deltaX > 0` on the leaf box. -/
theorem dxp_2356 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨12, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨12, by decide⟩ i)
      (CT755Cell14.leafHi ⟨12, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨12, by decide⟩ i)
      (CT755Cell14.leafHi ⟨12, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2361 (main, cell 14 pos 17): `deltaX > 0` on the leaf box. -/
theorem dxp_2361 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨17, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨17, by decide⟩ i)
      (CT755Cell14.leafHi ⟨17, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨17, by decide⟩ i)
      (CT755Cell14.leafHi ⟨17, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2363 (main, cell 14 pos 19): `deltaX > 0` on the leaf box. -/
theorem dxp_2363 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨19, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨19, by decide⟩ i)
      (CT755Cell14.leafHi ⟨19, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨19, by decide⟩ i)
      (CT755Cell14.leafHi ⟨19, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2365 (main, cell 14 pos 21): `deltaX > 0` on the leaf box. -/
theorem dxp_2365 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨21, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨21, by decide⟩ i)
      (CT755Cell14.leafHi ⟨21, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨21, by decide⟩ i)
      (CT755Cell14.leafHi ⟨21, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2367 (main, cell 14 pos 23): `deltaX > 0` on the leaf box. -/
theorem dxp_2367 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨23, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨23, by decide⟩ i)
      (CT755Cell14.leafHi ⟨23, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨23, by decide⟩ i)
      (CT755Cell14.leafHi ⟨23, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2369 (main, cell 14 pos 25): `deltaX > 0` on the leaf box. -/
theorem dxp_2369 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨25, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨25, by decide⟩ i)
      (CT755Cell14.leafHi ⟨25, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨25, by decide⟩ i)
      (CT755Cell14.leafHi ⟨25, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2370 (main, cell 14 pos 26): `deltaX > 0` on the leaf box. -/
theorem dxp_2370 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨26, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨26, by decide⟩ i)
      (CT755Cell14.leafHi ⟨26, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨26, by decide⟩ i)
      (CT755Cell14.leafHi ⟨26, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2371 (main, cell 14 pos 27): `deltaX > 0` on the leaf box. -/
theorem dxp_2371 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨27, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨27, by decide⟩ i)
      (CT755Cell14.leafHi ⟨27, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨27, by decide⟩ i)
      (CT755Cell14.leafHi ⟨27, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2377 (main, cell 14 pos 33): `deltaX > 0` on the leaf box. -/
theorem dxp_2377 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨33, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨33, by decide⟩ i)
      (CT755Cell14.leafHi ⟨33, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨33, by decide⟩ i)
      (CT755Cell14.leafHi ⟨33, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2380 (main, cell 14 pos 36): `deltaX > 0` on the leaf box. -/
theorem dxp_2380 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨36, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨36, by decide⟩ i)
      (CT755Cell14.leafHi ⟨36, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨36, by decide⟩ i)
      (CT755Cell14.leafHi ⟨36, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2386 (main, cell 14 pos 42): `deltaX > 0` on the leaf box. -/
theorem dxp_2386 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨42, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨42, by decide⟩ i)
      (CT755Cell14.leafHi ⟨42, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨42, by decide⟩ i)
      (CT755Cell14.leafHi ⟨42, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2388 (main, cell 14 pos 44): `deltaX > 0` on the leaf box. -/
theorem dxp_2388 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨44, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨44, by decide⟩ i)
      (CT755Cell14.leafHi ⟨44, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨44, by decide⟩ i)
      (CT755Cell14.leafHi ⟨44, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2390 (main, cell 14 pos 46): `deltaX > 0` on the leaf box. -/
theorem dxp_2390 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨46, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨46, by decide⟩ i)
      (CT755Cell14.leafHi ⟨46, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨46, by decide⟩ i)
      (CT755Cell14.leafHi ⟨46, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2392 (main, cell 14 pos 48): `deltaX > 0` on the leaf box. -/
theorem dxp_2392 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨48, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨48, by decide⟩ i)
      (CT755Cell14.leafHi ⟨48, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨48, by decide⟩ i)
      (CT755Cell14.leafHi ⟨48, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2394 (main, cell 14 pos 50): `deltaX > 0` on the leaf box. -/
theorem dxp_2394 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨50, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨50, by decide⟩ i)
      (CT755Cell14.leafHi ⟨50, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨50, by decide⟩ i)
      (CT755Cell14.leafHi ⟨50, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2395 (main, cell 14 pos 51): `deltaX > 0` on the leaf box. -/
theorem dxp_2395 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨51, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨51, by decide⟩ i)
      (CT755Cell14.leafHi ⟨51, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨51, by decide⟩ i)
      (CT755Cell14.leafHi ⟨51, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2396 (main, cell 14 pos 52): `deltaX > 0` on the leaf box. -/
theorem dxp_2396 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨52, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨52, by decide⟩ i)
      (CT755Cell14.leafHi ⟨52, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨52, by decide⟩ i)
      (CT755Cell14.leafHi ⟨52, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2398 (main, cell 14 pos 54): `deltaX > 0` on the leaf box. -/
theorem dxp_2398 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨54, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨54, by decide⟩ i)
      (CT755Cell14.leafHi ⟨54, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨54, by decide⟩ i)
      (CT755Cell14.leafHi ⟨54, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2401 (main, cell 14 pos 57): `deltaX > 0` on the leaf box. -/
theorem dxp_2401 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨57, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨57, by decide⟩ i)
      (CT755Cell14.leafHi ⟨57, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨57, by decide⟩ i)
      (CT755Cell14.leafHi ⟨57, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2402 (main, cell 14 pos 58): `deltaX > 0` on the leaf box. -/
theorem dxp_2402 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨58, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨58, by decide⟩ i)
      (CT755Cell14.leafHi ⟨58, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨58, by decide⟩ i)
      (CT755Cell14.leafHi ⟨58, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2403 (main, cell 14 pos 59): `deltaX > 0` on the leaf box. -/
theorem dxp_2403 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨59, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨59, by decide⟩ i)
      (CT755Cell14.leafHi ⟨59, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨59, by decide⟩ i)
      (CT755Cell14.leafHi ⟨59, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2404 (main, cell 14 pos 60): `deltaX > 0` on the leaf box. -/
theorem dxp_2404 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨60, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨60, by decide⟩ i)
      (CT755Cell14.leafHi ⟨60, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨60, by decide⟩ i)
      (CT755Cell14.leafHi ⟨60, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2406 (main, cell 14 pos 62): `deltaX > 0` on the leaf box. -/
theorem dxp_2406 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨62, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨62, by decide⟩ i)
      (CT755Cell14.leafHi ⟨62, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨62, by decide⟩ i)
      (CT755Cell14.leafHi ⟨62, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2408 (main, cell 14 pos 64): `deltaX > 0` on the leaf box. -/
theorem dxp_2408 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨64, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨64, by decide⟩ i)
      (CT755Cell14.leafHi ⟨64, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨64, by decide⟩ i)
      (CT755Cell14.leafHi ⟨64, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2409 (main, cell 14 pos 65): `deltaX > 0` on the leaf box. -/
theorem dxp_2409 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨65, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨65, by decide⟩ i)
      (CT755Cell14.leafHi ⟨65, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨65, by decide⟩ i)
      (CT755Cell14.leafHi ⟨65, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2410 (main, cell 14 pos 66): `deltaX > 0` on the leaf box. -/
theorem dxp_2410 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨66, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨66, by decide⟩ i)
      (CT755Cell14.leafHi ⟨66, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨66, by decide⟩ i)
      (CT755Cell14.leafHi ⟨66, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2411 (main, cell 14 pos 67): `deltaX > 0` on the leaf box. -/
theorem dxp_2411 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨67, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨67, by decide⟩ i)
      (CT755Cell14.leafHi ⟨67, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨67, by decide⟩ i)
      (CT755Cell14.leafHi ⟨67, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2413 (main, cell 14 pos 69): `deltaX > 0` on the leaf box. -/
theorem dxp_2413 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨69, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨69, by decide⟩ i)
      (CT755Cell14.leafHi ⟨69, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨69, by decide⟩ i)
      (CT755Cell14.leafHi ⟨69, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2415 (main, cell 14 pos 71): `deltaX > 0` on the leaf box. -/
theorem dxp_2415 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨71, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨71, by decide⟩ i)
      (CT755Cell14.leafHi ⟨71, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨71, by decide⟩ i)
      (CT755Cell14.leafHi ⟨71, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2417 (main, cell 14 pos 73): `deltaX > 0` on the leaf box. -/
theorem dxp_2417 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨73, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨73, by decide⟩ i)
      (CT755Cell14.leafHi ⟨73, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨73, by decide⟩ i)
      (CT755Cell14.leafHi ⟨73, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2418 (main, cell 14 pos 74): `deltaX > 0` on the leaf box. -/
theorem dxp_2418 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨74, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨74, by decide⟩ i)
      (CT755Cell14.leafHi ⟨74, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨74, by decide⟩ i)
      (CT755Cell14.leafHi ⟨74, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2419 (main, cell 14 pos 75): `deltaX > 0` on the leaf box. -/
theorem dxp_2419 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨75, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨75, by decide⟩ i)
      (CT755Cell14.leafHi ⟨75, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨75, by decide⟩ i)
      (CT755Cell14.leafHi ⟨75, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2420 (main, cell 14 pos 76): `deltaX > 0` on the leaf box. -/
theorem dxp_2420 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨76, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨76, by decide⟩ i)
      (CT755Cell14.leafHi ⟨76, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨76, by decide⟩ i)
      (CT755Cell14.leafHi ⟨76, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2421 (main, cell 14 pos 77): `deltaX > 0` on the leaf box. -/
theorem dxp_2421 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨77, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨77, by decide⟩ i)
      (CT755Cell14.leafHi ⟨77, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨77, by decide⟩ i)
      (CT755Cell14.leafHi ⟨77, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2422 (main, cell 14 pos 78): `deltaX > 0` on the leaf box. -/
theorem dxp_2422 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨78, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨78, by decide⟩ i)
      (CT755Cell14.leafHi ⟨78, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨78, by decide⟩ i)
      (CT755Cell14.leafHi ⟨78, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2423 (main, cell 14 pos 79): `deltaX > 0` on the leaf box. -/
theorem dxp_2423 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨79, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨79, by decide⟩ i)
      (CT755Cell14.leafHi ⟨79, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨79, by decide⟩ i)
      (CT755Cell14.leafHi ⟨79, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2425 (main, cell 14 pos 81): `deltaX > 0` on the leaf box. -/
theorem dxp_2425 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨81, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨81, by decide⟩ i)
      (CT755Cell14.leafHi ⟨81, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨81, by decide⟩ i)
      (CT755Cell14.leafHi ⟨81, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2426 (main, cell 14 pos 82): `deltaX > 0` on the leaf box. -/
theorem dxp_2426 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨82, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨82, by decide⟩ i)
      (CT755Cell14.leafHi ⟨82, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨82, by decide⟩ i)
      (CT755Cell14.leafHi ⟨82, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2428 (main, cell 14 pos 84): `deltaX > 0` on the leaf box. -/
theorem dxp_2428 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨84, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨84, by decide⟩ i)
      (CT755Cell14.leafHi ⟨84, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨84, by decide⟩ i)
      (CT755Cell14.leafHi ⟨84, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2429 (main, cell 14 pos 85): `deltaX > 0` on the leaf box. -/
theorem dxp_2429 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨85, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨85, by decide⟩ i)
      (CT755Cell14.leafHi ⟨85, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨85, by decide⟩ i)
      (CT755Cell14.leafHi ⟨85, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2430 (main, cell 14 pos 86): `deltaX > 0` on the leaf box. -/
theorem dxp_2430 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨86, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨86, by decide⟩ i)
      (CT755Cell14.leafHi ⟨86, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨86, by decide⟩ i)
      (CT755Cell14.leafHi ⟨86, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2431 (main, cell 14 pos 87): `deltaX > 0` on the leaf box. -/
theorem dxp_2431 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨87, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨87, by decide⟩ i)
      (CT755Cell14.leafHi ⟨87, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨87, by decide⟩ i)
      (CT755Cell14.leafHi ⟨87, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2432 (main, cell 14 pos 88): `deltaX > 0` on the leaf box. -/
theorem dxp_2432 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨88, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨88, by decide⟩ i)
      (CT755Cell14.leafHi ⟨88, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨88, by decide⟩ i)
      (CT755Cell14.leafHi ⟨88, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2434 (main, cell 14 pos 90): `deltaX > 0` on the leaf box. -/
theorem dxp_2434 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨90, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨90, by decide⟩ i)
      (CT755Cell14.leafHi ⟨90, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨90, by decide⟩ i)
      (CT755Cell14.leafHi ⟨90, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2436 (main, cell 14 pos 92): `deltaX > 0` on the leaf box. -/
theorem dxp_2436 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨92, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨92, by decide⟩ i)
      (CT755Cell14.leafHi ⟨92, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨92, by decide⟩ i)
      (CT755Cell14.leafHi ⟨92, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2439 (main, cell 14 pos 95): `deltaX > 0` on the leaf box. -/
theorem dxp_2439 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨95, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨95, by decide⟩ i)
      (CT755Cell14.leafHi ⟨95, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨95, by decide⟩ i)
      (CT755Cell14.leafHi ⟨95, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2442 (main, cell 14 pos 98): `deltaX > 0` on the leaf box. -/
theorem dxp_2442 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨98, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨98, by decide⟩ i)
      (CT755Cell14.leafHi ⟨98, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨98, by decide⟩ i)
      (CT755Cell14.leafHi ⟨98, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2444 (main, cell 14 pos 100): `deltaX > 0` on the leaf box. -/
theorem dxp_2444 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨100, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨100, by decide⟩ i)
      (CT755Cell14.leafHi ⟨100, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨100, by decide⟩ i)
      (CT755Cell14.leafHi ⟨100, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2446 (main, cell 14 pos 102): `deltaX > 0` on the leaf box. -/
theorem dxp_2446 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨102, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨102, by decide⟩ i)
      (CT755Cell14.leafHi ⟨102, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨102, by decide⟩ i)
      (CT755Cell14.leafHi ⟨102, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2447 (main, cell 14 pos 103): `deltaX > 0` on the leaf box. -/
theorem dxp_2447 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨103, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨103, by decide⟩ i)
      (CT755Cell14.leafHi ⟨103, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨103, by decide⟩ i)
      (CT755Cell14.leafHi ⟨103, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2448 (main, cell 14 pos 104): `deltaX > 0` on the leaf box. -/
theorem dxp_2448 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨104, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨104, by decide⟩ i)
      (CT755Cell14.leafHi ⟨104, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨104, by decide⟩ i)
      (CT755Cell14.leafHi ⟨104, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2450 (main, cell 14 pos 106): `deltaX > 0` on the leaf box. -/
theorem dxp_2450 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨106, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨106, by decide⟩ i)
      (CT755Cell14.leafHi ⟨106, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨106, by decide⟩ i)
      (CT755Cell14.leafHi ⟨106, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2452 (main, cell 14 pos 108): `deltaX > 0` on the leaf box. -/
theorem dxp_2452 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨108, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨108, by decide⟩ i)
      (CT755Cell14.leafHi ⟨108, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨108, by decide⟩ i)
      (CT755Cell14.leafHi ⟨108, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2454 (main, cell 14 pos 110): `deltaX > 0` on the leaf box. -/
theorem dxp_2454 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨110, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨110, by decide⟩ i)
      (CT755Cell14.leafHi ⟨110, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨110, by decide⟩ i)
      (CT755Cell14.leafHi ⟨110, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2455 (main, cell 14 pos 111): `deltaX > 0` on the leaf box. -/
theorem dxp_2455 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨111, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨111, by decide⟩ i)
      (CT755Cell14.leafHi ⟨111, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨111, by decide⟩ i)
      (CT755Cell14.leafHi ⟨111, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2456 (main, cell 14 pos 112): `deltaX > 0` on the leaf box. -/
theorem dxp_2456 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨112, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨112, by decide⟩ i)
      (CT755Cell14.leafHi ⟨112, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨112, by decide⟩ i)
      (CT755Cell14.leafHi ⟨112, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2457 (main, cell 14 pos 113): `deltaX > 0` on the leaf box. -/
theorem dxp_2457 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨113, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨113, by decide⟩ i)
      (CT755Cell14.leafHi ⟨113, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨113, by decide⟩ i)
      (CT755Cell14.leafHi ⟨113, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2458 (main, cell 14 pos 114): `deltaX > 0` on the leaf box. -/
theorem dxp_2458 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨114, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨114, by decide⟩ i)
      (CT755Cell14.leafHi ⟨114, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨114, by decide⟩ i)
      (CT755Cell14.leafHi ⟨114, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2459 (main, cell 14 pos 115): `deltaX > 0` on the leaf box. -/
theorem dxp_2459 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨115, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨115, by decide⟩ i)
      (CT755Cell14.leafHi ⟨115, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨115, by decide⟩ i)
      (CT755Cell14.leafHi ⟨115, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2460 (main, cell 14 pos 116): `deltaX > 0` on the leaf box. -/
theorem dxp_2460 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨116, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨116, by decide⟩ i)
      (CT755Cell14.leafHi ⟨116, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨116, by decide⟩ i)
      (CT755Cell14.leafHi ⟨116, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2461 (main, cell 14 pos 117): `deltaX > 0` on the leaf box. -/
theorem dxp_2461 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨117, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨117, by decide⟩ i)
      (CT755Cell14.leafHi ⟨117, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨117, by decide⟩ i)
      (CT755Cell14.leafHi ⟨117, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2463 (main, cell 14 pos 119): `deltaX > 0` on the leaf box. -/
theorem dxp_2463 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨119, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨119, by decide⟩ i)
      (CT755Cell14.leafHi ⟨119, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨119, by decide⟩ i)
      (CT755Cell14.leafHi ⟨119, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2464 (main, cell 14 pos 120): `deltaX > 0` on the leaf box. -/
theorem dxp_2464 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨120, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨120, by decide⟩ i)
      (CT755Cell14.leafHi ⟨120, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨120, by decide⟩ i)
      (CT755Cell14.leafHi ⟨120, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2466 (main, cell 14 pos 122): `deltaX > 0` on the leaf box. -/
theorem dxp_2466 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨122, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨122, by decide⟩ i)
      (CT755Cell14.leafHi ⟨122, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨122, by decide⟩ i)
      (CT755Cell14.leafHi ⟨122, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2467 (main, cell 14 pos 123): `deltaX > 0` on the leaf box. -/
theorem dxp_2467 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨123, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨123, by decide⟩ i)
      (CT755Cell14.leafHi ⟨123, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨123, by decide⟩ i)
      (CT755Cell14.leafHi ⟨123, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2468 (main, cell 14 pos 124): `deltaX > 0` on the leaf box. -/
theorem dxp_2468 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨124, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨124, by decide⟩ i)
      (CT755Cell14.leafHi ⟨124, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨124, by decide⟩ i)
      (CT755Cell14.leafHi ⟨124, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2469 (main, cell 14 pos 125): `deltaX > 0` on the leaf box. -/
theorem dxp_2469 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨125, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨125, by decide⟩ i)
      (CT755Cell14.leafHi ⟨125, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨125, by decide⟩ i)
      (CT755Cell14.leafHi ⟨125, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2470 (main, cell 14 pos 126): `deltaX > 0` on the leaf box. -/
theorem dxp_2470 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨126, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨126, by decide⟩ i)
      (CT755Cell14.leafHi ⟨126, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨126, by decide⟩ i)
      (CT755Cell14.leafHi ⟨126, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2471 (main, cell 14 pos 127): `deltaX > 0` on the leaf box. -/
theorem dxp_2471 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨127, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨127, by decide⟩ i)
      (CT755Cell14.leafHi ⟨127, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨127, by decide⟩ i)
      (CT755Cell14.leafHi ⟨127, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2473 (main, cell 14 pos 129): `deltaX > 0` on the leaf box. -/
theorem dxp_2473 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨129, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨129, by decide⟩ i)
      (CT755Cell14.leafHi ⟨129, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨129, by decide⟩ i)
      (CT755Cell14.leafHi ⟨129, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2475 (main, cell 14 pos 131): `deltaX > 0` on the leaf box. -/
theorem dxp_2475 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨131, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨131, by decide⟩ i)
      (CT755Cell14.leafHi ⟨131, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨131, by decide⟩ i)
      (CT755Cell14.leafHi ⟨131, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2478 (main, cell 14 pos 134): `deltaX > 0` on the leaf box. -/
theorem dxp_2478 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨134, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨134, by decide⟩ i)
      (CT755Cell14.leafHi ⟨134, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨134, by decide⟩ i)
      (CT755Cell14.leafHi ⟨134, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2479 (main, cell 14 pos 135): `deltaX > 0` on the leaf box. -/
theorem dxp_2479 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨135, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨135, by decide⟩ i)
      (CT755Cell14.leafHi ⟨135, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨135, by decide⟩ i)
      (CT755Cell14.leafHi ⟨135, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2481 (main, cell 14 pos 137): `deltaX > 0` on the leaf box. -/
theorem dxp_2481 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨137, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨137, by decide⟩ i)
      (CT755Cell14.leafHi ⟨137, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨137, by decide⟩ i)
      (CT755Cell14.leafHi ⟨137, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2482 (main, cell 14 pos 138): `deltaX > 0` on the leaf box. -/
theorem dxp_2482 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨138, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨138, by decide⟩ i)
      (CT755Cell14.leafHi ⟨138, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨138, by decide⟩ i)
      (CT755Cell14.leafHi ⟨138, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2486 (main, cell 14 pos 142): `deltaX > 0` on the leaf box. -/
theorem dxp_2486 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨142, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨142, by decide⟩ i)
      (CT755Cell14.leafHi ⟨142, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨142, by decide⟩ i)
      (CT755Cell14.leafHi ⟨142, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2488 (main, cell 14 pos 144): `deltaX > 0` on the leaf box. -/
theorem dxp_2488 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨144, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨144, by decide⟩ i)
      (CT755Cell14.leafHi ⟨144, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨144, by decide⟩ i)
      (CT755Cell14.leafHi ⟨144, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2492 (main, cell 14 pos 148): `deltaX > 0` on the leaf box. -/
theorem dxp_2492 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨148, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨148, by decide⟩ i)
      (CT755Cell14.leafHi ⟨148, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨148, by decide⟩ i)
      (CT755Cell14.leafHi ⟨148, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2494 (main, cell 14 pos 150): `deltaX > 0` on the leaf box. -/
theorem dxp_2494 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨150, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨150, by decide⟩ i)
      (CT755Cell14.leafHi ⟨150, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨150, by decide⟩ i)
      (CT755Cell14.leafHi ⟨150, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2498 (main, cell 14 pos 154): `deltaX > 0` on the leaf box. -/
theorem dxp_2498 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨154, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨154, by decide⟩ i)
      (CT755Cell14.leafHi ⟨154, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨154, by decide⟩ i)
      (CT755Cell14.leafHi ⟨154, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2500 (main, cell 14 pos 156): `deltaX > 0` on the leaf box. -/
theorem dxp_2500 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨156, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨156, by decide⟩ i)
      (CT755Cell14.leafHi ⟨156, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨156, by decide⟩ i)
      (CT755Cell14.leafHi ⟨156, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2503 (main, cell 14 pos 159): `deltaX > 0` on the leaf box. -/
theorem dxp_2503 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨159, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨159, by decide⟩ i)
      (CT755Cell14.leafHi ⟨159, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨159, by decide⟩ i)
      (CT755Cell14.leafHi ⟨159, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2505 (main, cell 14 pos 161): `deltaX > 0` on the leaf box. -/
theorem dxp_2505 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨161, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨161, by decide⟩ i)
      (CT755Cell14.leafHi ⟨161, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨161, by decide⟩ i)
      (CT755Cell14.leafHi ⟨161, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2507 (main, cell 14 pos 163): `deltaX > 0` on the leaf box. -/
theorem dxp_2507 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨163, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨163, by decide⟩ i)
      (CT755Cell14.leafHi ⟨163, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨163, by decide⟩ i)
      (CT755Cell14.leafHi ⟨163, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2508 (main, cell 14 pos 164): `deltaX > 0` on the leaf box. -/
theorem dxp_2508 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨164, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨164, by decide⟩ i)
      (CT755Cell14.leafHi ⟨164, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨164, by decide⟩ i)
      (CT755Cell14.leafHi ⟨164, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2509 (main, cell 14 pos 165): `deltaX > 0` on the leaf box. -/
theorem dxp_2509 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨165, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨165, by decide⟩ i)
      (CT755Cell14.leafHi ⟨165, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨165, by decide⟩ i)
      (CT755Cell14.leafHi ⟨165, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2510 (main, cell 14 pos 166): `deltaX > 0` on the leaf box. -/
theorem dxp_2510 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨166, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨166, by decide⟩ i)
      (CT755Cell14.leafHi ⟨166, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨166, by decide⟩ i)
      (CT755Cell14.leafHi ⟨166, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2512 (main, cell 14 pos 168): `deltaX > 0` on the leaf box. -/
theorem dxp_2512 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨168, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨168, by decide⟩ i)
      (CT755Cell14.leafHi ⟨168, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨168, by decide⟩ i)
      (CT755Cell14.leafHi ⟨168, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2514 (main, cell 14 pos 170): `deltaX > 0` on the leaf box. -/
theorem dxp_2514 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨170, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨170, by decide⟩ i)
      (CT755Cell14.leafHi ⟨170, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨170, by decide⟩ i)
      (CT755Cell14.leafHi ⟨170, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2516 (main, cell 14 pos 172): `deltaX > 0` on the leaf box. -/
theorem dxp_2516 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨172, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨172, by decide⟩ i)
      (CT755Cell14.leafHi ⟨172, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨172, by decide⟩ i)
      (CT755Cell14.leafHi ⟨172, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2518 (main, cell 14 pos 174): `deltaX > 0` on the leaf box. -/
theorem dxp_2518 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨174, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨174, by decide⟩ i)
      (CT755Cell14.leafHi ⟨174, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨174, by decide⟩ i)
      (CT755Cell14.leafHi ⟨174, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2520 (main, cell 14 pos 176): `deltaX > 0` on the leaf box. -/
theorem dxp_2520 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨176, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨176, by decide⟩ i)
      (CT755Cell14.leafHi ⟨176, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨176, by decide⟩ i)
      (CT755Cell14.leafHi ⟨176, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2521 (main, cell 14 pos 177): `deltaX > 0` on the leaf box. -/
theorem dxp_2521 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨177, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨177, by decide⟩ i)
      (CT755Cell14.leafHi ⟨177, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨177, by decide⟩ i)
      (CT755Cell14.leafHi ⟨177, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2522 (main, cell 14 pos 178): `deltaX > 0` on the leaf box. -/
theorem dxp_2522 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨178, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨178, by decide⟩ i)
      (CT755Cell14.leafHi ⟨178, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨178, by decide⟩ i)
      (CT755Cell14.leafHi ⟨178, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2523 (main, cell 14 pos 179): `deltaX > 0` on the leaf box. -/
theorem dxp_2523 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨179, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨179, by decide⟩ i)
      (CT755Cell14.leafHi ⟨179, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨179, by decide⟩ i)
      (CT755Cell14.leafHi ⟨179, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2525 (main, cell 14 pos 181): `deltaX > 0` on the leaf box. -/
theorem dxp_2525 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨181, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨181, by decide⟩ i)
      (CT755Cell14.leafHi ⟨181, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨181, by decide⟩ i)
      (CT755Cell14.leafHi ⟨181, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2527 (main, cell 14 pos 183): `deltaX > 0` on the leaf box. -/
theorem dxp_2527 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨183, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨183, by decide⟩ i)
      (CT755Cell14.leafHi ⟨183, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨183, by decide⟩ i)
      (CT755Cell14.leafHi ⟨183, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2529 (main, cell 14 pos 185): `deltaX > 0` on the leaf box. -/
theorem dxp_2529 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨185, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨185, by decide⟩ i)
      (CT755Cell14.leafHi ⟨185, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨185, by decide⟩ i)
      (CT755Cell14.leafHi ⟨185, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2531 (main, cell 14 pos 187): `deltaX > 0` on the leaf box. -/
theorem dxp_2531 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨187, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨187, by decide⟩ i)
      (CT755Cell14.leafHi ⟨187, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨187, by decide⟩ i)
      (CT755Cell14.leafHi ⟨187, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2533 (main, cell 14 pos 189): `deltaX > 0` on the leaf box. -/
theorem dxp_2533 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨189, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨189, by decide⟩ i)
      (CT755Cell14.leafHi ⟨189, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨189, by decide⟩ i)
      (CT755Cell14.leafHi ⟨189, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2534 (main, cell 14 pos 190): `deltaX > 0` on the leaf box. -/
theorem dxp_2534 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨190, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨190, by decide⟩ i)
      (CT755Cell14.leafHi ⟨190, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨190, by decide⟩ i)
      (CT755Cell14.leafHi ⟨190, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2535 (main, cell 14 pos 191): `deltaX > 0` on the leaf box. -/
theorem dxp_2535 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨191, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨191, by decide⟩ i)
      (CT755Cell14.leafHi ⟨191, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨191, by decide⟩ i)
      (CT755Cell14.leafHi ⟨191, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2536 (main, cell 14 pos 192): `deltaX > 0` on the leaf box. -/
theorem dxp_2536 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨192, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨192, by decide⟩ i)
      (CT755Cell14.leafHi ⟨192, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨192, by decide⟩ i)
      (CT755Cell14.leafHi ⟨192, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2538 (main, cell 14 pos 194): `deltaX > 0` on the leaf box. -/
theorem dxp_2538 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨194, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨194, by decide⟩ i)
      (CT755Cell14.leafHi ⟨194, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨194, by decide⟩ i)
      (CT755Cell14.leafHi ⟨194, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2540 (main, cell 14 pos 196): `deltaX > 0` on the leaf box. -/
theorem dxp_2540 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨196, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨196, by decide⟩ i)
      (CT755Cell14.leafHi ⟨196, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨196, by decide⟩ i)
      (CT755Cell14.leafHi ⟨196, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2542 (main, cell 14 pos 198): `deltaX > 0` on the leaf box. -/
theorem dxp_2542 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨198, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨198, by decide⟩ i)
      (CT755Cell14.leafHi ⟨198, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨198, by decide⟩ i)
      (CT755Cell14.leafHi ⟨198, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2544 (main, cell 14 pos 200): `deltaX > 0` on the leaf box. -/
theorem dxp_2544 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨200, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨200, by decide⟩ i)
      (CT755Cell14.leafHi ⟨200, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨200, by decide⟩ i)
      (CT755Cell14.leafHi ⟨200, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2546 (main, cell 14 pos 202): `deltaX > 0` on the leaf box. -/
theorem dxp_2546 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨202, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨202, by decide⟩ i)
      (CT755Cell14.leafHi ⟨202, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨202, by decide⟩ i)
      (CT755Cell14.leafHi ⟨202, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2547 (main, cell 14 pos 203): `deltaX > 0` on the leaf box. -/
theorem dxp_2547 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨203, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨203, by decide⟩ i)
      (CT755Cell14.leafHi ⟨203, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨203, by decide⟩ i)
      (CT755Cell14.leafHi ⟨203, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2548 (main, cell 14 pos 204): `deltaX > 0` on the leaf box. -/
theorem dxp_2548 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨204, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨204, by decide⟩ i)
      (CT755Cell14.leafHi ⟨204, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨204, by decide⟩ i)
      (CT755Cell14.leafHi ⟨204, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2549 (main, cell 14 pos 205): `deltaX > 0` on the leaf box. -/
theorem dxp_2549 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨205, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨205, by decide⟩ i)
      (CT755Cell14.leafHi ⟨205, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨205, by decide⟩ i)
      (CT755Cell14.leafHi ⟨205, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2551 (main, cell 14 pos 207): `deltaX > 0` on the leaf box. -/
theorem dxp_2551 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨207, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨207, by decide⟩ i)
      (CT755Cell14.leafHi ⟨207, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨207, by decide⟩ i)
      (CT755Cell14.leafHi ⟨207, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2553 (main, cell 14 pos 209): `deltaX > 0` on the leaf box. -/
theorem dxp_2553 (x : Fin 6 → ℝ)
    (hx : (CT755Cell14.leafB ⟨209, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell14.leafLo ⟨209, by decide⟩ i)
      (CT755Cell14.leafHi ⟨209, by decide⟩ i))
    (fun i => halfQ (CT755Cell14.leafLo ⟨209, by decide⟩ i)
      (CT755Cell14.leafHi ⟨209, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- The cell leaves as one dispatch. -/
theorem all_leaves (j : Fin 210) : ∀ x : Fin 6 → ℝ,
    (CT755Cell14.leafB j).mem x → SB755.P x := by
  intro x hx
  fin_cases j
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨0, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨0, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B6.L2344.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨1, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨1, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B6.L2345.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨2, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨2, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B6.L2346.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨3, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨3, by decide⟩ i)
        (hx i).1)
      (dxp_2347 x hx)
      (P2LmainB38.L2347.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨4, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨4, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B6.L2348.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨5, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨5, by decide⟩ i)
        (hx i).1)
      (dxp_2349 x hx)
      (P2LmainB38.L2349.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨6, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨6, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B6.L2350.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨7, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨7, by decide⟩ i)
        (hx i).1)
      (dxp_2351 x hx)
      (P2LmainB38.L2351.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨8, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨8, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B6.L2352.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨9, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨9, by decide⟩ i)
        (hx i).1)
      (dxp_2353 x hx)
      (P2LmainB38.L2353.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨10, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨10, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B6.L2354.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨11, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨11, by decide⟩ i)
        (hx i).1)
      (dxp_2355 x hx)
      (P2LmainB38.L2355.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨12, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨12, by decide⟩ i)
        (hx i).1)
      (dxp_2356 x hx)
      (P2LmainB38.L2356.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨13, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨13, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B6.L2357.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨14, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨14, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B6.L2358.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨15, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨15, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B6.L2359.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨16, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨16, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B6.L2360.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨17, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨17, by decide⟩ i)
        (hx i).1)
      (dxp_2361 x hx)
      (P2LmainB38.L2361.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨18, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨18, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B6.L2362.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨19, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨19, by decide⟩ i)
        (hx i).1)
      (dxp_2363 x hx)
      (P2LmainB38.L2363.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨20, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨20, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B6.L2364.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨21, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨21, by decide⟩ i)
        (hx i).1)
      (dxp_2365 x hx)
      (P2LmainB39.L2365.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨22, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨22, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B6.L2366.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨23, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨23, by decide⟩ i)
        (hx i).1)
      (dxp_2367 x hx)
      (P2LmainB39.L2367.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨24, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨24, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B6.L2368.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨25, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨25, by decide⟩ i)
        (hx i).1)
      (dxp_2369 x hx)
      (P2LmainB39.L2369.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨26, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨26, by decide⟩ i)
        (hx i).1)
      (dxp_2370 x hx)
      (P2LmainB39.L2370.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨27, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨27, by decide⟩ i)
        (hx i).1)
      (dxp_2371 x hx)
      (P2LmainB39.L2371.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨28, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨28, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B6.L2372.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨29, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨29, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B6.L2373.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨30, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨30, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B6.L2374.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L2375.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨32, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨32, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B6.L2376.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨33, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨33, by decide⟩ i)
        (hx i).1)
      (dxp_2377 x hx)
      (P2LmainB39.L2377.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L2378.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨35, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨35, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B6.L2379.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨36, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨36, by decide⟩ i)
        (hx i).1)
      (dxp_2380 x hx)
      (P2LmainB39.L2380.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L2381.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨38, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨38, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B6.L2382.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨39, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨39, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B6.L2383.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨40, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨40, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2384.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨41, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨41, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2385.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨42, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨42, by decide⟩ i)
        (hx i).1)
      (dxp_2386 x hx)
      (P2LmainB39.L2386.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨43, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨43, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2387.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨44, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨44, by decide⟩ i)
        (hx i).1)
      (dxp_2388 x hx)
      (P2LmainB39.L2388.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨45, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨45, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2389.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨46, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨46, by decide⟩ i)
        (hx i).1)
      (dxp_2390 x hx)
      (P2LmainB39.L2390.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨47, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨47, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2391.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨48, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨48, by decide⟩ i)
        (hx i).1)
      (dxp_2392 x hx)
      (P2LmainB39.L2392.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨49, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨49, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2393.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨50, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨50, by decide⟩ i)
        (hx i).1)
      (dxp_2394 x hx)
      (P2LmainB39.L2394.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨51, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨51, by decide⟩ i)
        (hx i).1)
      (dxp_2395 x hx)
      (P2LmainB39.L2395.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨52, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨52, by decide⟩ i)
        (hx i).1)
      (dxp_2396 x hx)
      (P2LmainB39.L2396.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨53, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨53, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2397.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨54, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨54, by decide⟩ i)
        (hx i).1)
      (dxp_2398 x hx)
      (P2LmainB39.L2398.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨55, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨55, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2399.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨56, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨56, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2400.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨57, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨57, by decide⟩ i)
        (hx i).1)
      (dxp_2401 x hx)
      (P2LmainB39.L2401.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨58, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨58, by decide⟩ i)
        (hx i).1)
      (dxp_2402 x hx)
      (P2LmainB39.L2402.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨59, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨59, by decide⟩ i)
        (hx i).1)
      (dxp_2403 x hx)
      (P2LmainB39.L2403.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨60, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨60, by decide⟩ i)
        (hx i).1)
      (dxp_2404 x hx)
      (P2LmainB39.L2404.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨61, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨61, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2405.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨62, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨62, by decide⟩ i)
        (hx i).1)
      (dxp_2406 x hx)
      (P2LmainB39.L2406.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨63, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨63, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2407.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨64, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨64, by decide⟩ i)
        (hx i).1)
      (dxp_2408 x hx)
      (P2LmainB39.L2408.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨65, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨65, by decide⟩ i)
        (hx i).1)
      (dxp_2409 x hx)
      (P2LmainB39.L2409.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨66, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨66, by decide⟩ i)
        (hx i).1)
      (dxp_2410 x hx)
      (P2LmainB39.L2410.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨67, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨67, by decide⟩ i)
        (hx i).1)
      (dxp_2411 x hx)
      (P2LmainB39.L2411.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨68, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨68, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2412.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨69, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨69, by decide⟩ i)
        (hx i).1)
      (dxp_2413 x hx)
      (P2LmainB39.L2413.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨70, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨70, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2414.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨71, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨71, by decide⟩ i)
        (hx i).1)
      (dxp_2415 x hx)
      (P2LmainB40.L2415.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨72, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨72, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2416.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨73, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨73, by decide⟩ i)
        (hx i).1)
      (dxp_2417 x hx)
      (P2LmainB40.L2417.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨74, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨74, by decide⟩ i)
        (hx i).1)
      (dxp_2418 x hx)
      (P2LmainB40.L2418.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨75, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨75, by decide⟩ i)
        (hx i).1)
      (dxp_2419 x hx)
      (P2LmainB40.L2419.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨76, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨76, by decide⟩ i)
        (hx i).1)
      (dxp_2420 x hx)
      (P2LmainB40.L2420.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨77, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨77, by decide⟩ i)
        (hx i).1)
      (dxp_2421 x hx)
      (P2LmainB40.L2421.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨78, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨78, by decide⟩ i)
        (hx i).1)
      (dxp_2422 x hx)
      (P2LmainB40.L2422.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨79, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨79, by decide⟩ i)
        (hx i).1)
      (dxp_2423 x hx)
      (P2LmainB40.L2423.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨80, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨80, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2424.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨81, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨81, by decide⟩ i)
        (hx i).1)
      (dxp_2425 x hx)
      (P2LmainB40.L2425.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨82, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨82, by decide⟩ i)
        (hx i).1)
      (dxp_2426 x hx)
      (P2LmainB40.L2426.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨83, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨83, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2427.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨84, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨84, by decide⟩ i)
        (hx i).1)
      (dxp_2428 x hx)
      (P2LmainB40.L2428.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨85, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨85, by decide⟩ i)
        (hx i).1)
      (dxp_2429 x hx)
      (P2LmainB40.L2429.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨86, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨86, by decide⟩ i)
        (hx i).1)
      (dxp_2430 x hx)
      (P2LmainB40.L2430.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨87, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨87, by decide⟩ i)
        (hx i).1)
      (dxp_2431 x hx)
      (P2LmainB40.L2431.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨88, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨88, by decide⟩ i)
        (hx i).1)
      (dxp_2432 x hx)
      (P2LmainB40.L2432.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨89, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨89, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2433.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨90, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨90, by decide⟩ i)
        (hx i).1)
      (dxp_2434 x hx)
      (P2LmainB40.L2434.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨91, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨91, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2435.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨92, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨92, by decide⟩ i)
        (hx i).1)
      (dxp_2436 x hx)
      (P2LmainB40.L2436.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨93, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨93, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2437.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L2438.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨95, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨95, by decide⟩ i)
        (hx i).1)
      (dxp_2439 x hx)
      (P2LmainB40.L2439.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L2440.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨97, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨97, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2441.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨98, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨98, by decide⟩ i)
        (hx i).1)
      (dxp_2442 x hx)
      (P2LmainB40.L2442.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨99, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨99, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2443.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨100, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨100, by decide⟩ i)
        (hx i).1)
      (dxp_2444 x hx)
      (P2LmainB40.L2444.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L2445.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨102, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨102, by decide⟩ i)
        (hx i).1)
      (dxp_2446 x hx)
      (P2LmainB40.L2446.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨103, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨103, by decide⟩ i)
        (hx i).1)
      (dxp_2447 x hx)
      (P2LmainB40.L2447.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨104, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨104, by decide⟩ i)
        (hx i).1)
      (dxp_2448 x hx)
      (P2LmainB40.L2448.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨105, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨105, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2449.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨106, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨106, by decide⟩ i)
        (hx i).1)
      (dxp_2450 x hx)
      (P2LmainB40.L2450.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨107, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨107, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2451.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨108, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨108, by decide⟩ i)
        (hx i).1)
      (dxp_2452 x hx)
      (P2LmainB40.L2452.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨109, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨109, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2453.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨110, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨110, by decide⟩ i)
        (hx i).1)
      (dxp_2454 x hx)
      (P2LmainB41.L2454.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨111, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨111, by decide⟩ i)
        (hx i).1)
      (dxp_2455 x hx)
      (P2LmainB41.L2455.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨112, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨112, by decide⟩ i)
        (hx i).1)
      (dxp_2456 x hx)
      (P2LmainB41.L2456.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨113, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨113, by decide⟩ i)
        (hx i).1)
      (dxp_2457 x hx)
      (P2LmainB41.L2457.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨114, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨114, by decide⟩ i)
        (hx i).1)
      (dxp_2458 x hx)
      (P2LmainB41.L2458.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨115, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨115, by decide⟩ i)
        (hx i).1)
      (dxp_2459 x hx)
      (P2LmainB41.L2459.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨116, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨116, by decide⟩ i)
        (hx i).1)
      (dxp_2460 x hx)
      (P2LmainB41.L2460.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨117, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨117, by decide⟩ i)
        (hx i).1)
      (dxp_2461 x hx)
      (P2LmainB41.L2461.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨118, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨118, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2462.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨119, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨119, by decide⟩ i)
        (hx i).1)
      (dxp_2463 x hx)
      (P2LmainB41.L2463.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨120, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨120, by decide⟩ i)
        (hx i).1)
      (dxp_2464 x hx)
      (P2LmainB41.L2464.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨121, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨121, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2465.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨122, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨122, by decide⟩ i)
        (hx i).1)
      (dxp_2466 x hx)
      (P2LmainB41.L2466.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨123, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨123, by decide⟩ i)
        (hx i).1)
      (dxp_2467 x hx)
      (P2LmainB41.L2467.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨124, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨124, by decide⟩ i)
        (hx i).1)
      (dxp_2468 x hx)
      (P2LmainB41.L2468.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨125, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨125, by decide⟩ i)
        (hx i).1)
      (dxp_2469 x hx)
      (P2LmainB41.L2469.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨126, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨126, by decide⟩ i)
        (hx i).1)
      (dxp_2470 x hx)
      (P2LmainB41.L2470.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨127, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨127, by decide⟩ i)
        (hx i).1)
      (dxp_2471 x hx)
      (P2LmainB41.L2471.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨128, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨128, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2472.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨129, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨129, by decide⟩ i)
        (hx i).1)
      (dxp_2473 x hx)
      (P2LmainB41.L2473.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨130, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨130, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2474.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨131, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨131, by decide⟩ i)
        (hx i).1)
      (dxp_2475 x hx)
      (P2LmainB41.L2475.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨132, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨132, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2476.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨133, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨133, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2477.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨134, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨134, by decide⟩ i)
        (hx i).1)
      (dxp_2478 x hx)
      (P2LmainB41.L2478.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨135, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨135, by decide⟩ i)
        (hx i).1)
      (dxp_2479 x hx)
      (P2LmainB41.L2479.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨136, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨136, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2480.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨137, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨137, by decide⟩ i)
        (hx i).1)
      (dxp_2481 x hx)
      (P2LmainB41.L2481.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨138, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨138, by decide⟩ i)
        (hx i).1)
      (dxp_2482 x hx)
      (P2LmainB41.L2482.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨139, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨139, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2483.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨140, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨140, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2484.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨141, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨141, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2485.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨142, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨142, by decide⟩ i)
        (hx i).1)
      (dxp_2486 x hx)
      (P2LmainB41.L2486.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨143, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨143, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2487.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨144, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨144, by decide⟩ i)
        (hx i).1)
      (dxp_2488 x hx)
      (P2LmainB41.L2488.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨145, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨145, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2489.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨146, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨146, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2490.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨147, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨147, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2491.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨148, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨148, by decide⟩ i)
        (hx i).1)
      (dxp_2492 x hx)
      (P2LmainB41.L2492.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨149, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨149, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2493.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨150, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨150, by decide⟩ i)
        (hx i).1)
      (dxp_2494 x hx)
      (P2LmainB42.L2494.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨151, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨151, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2495.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨152, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨152, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2496.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨153, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨153, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2497.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨154, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨154, by decide⟩ i)
        (hx i).1)
      (dxp_2498 x hx)
      (P2LmainB42.L2498.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨155, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨155, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2499.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨156, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨156, by decide⟩ i)
        (hx i).1)
      (dxp_2500 x hx)
      (P2LmainB42.L2500.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨157, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨157, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2501.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨158, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨158, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2502.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨159, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨159, by decide⟩ i)
        (hx i).1)
      (dxp_2503 x hx)
      (P2LmainB42.L2503.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨160, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨160, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2504.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨161, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨161, by decide⟩ i)
        (hx i).1)
      (dxp_2505 x hx)
      (P2LmainB42.L2505.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨162, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨162, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2506.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨163, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨163, by decide⟩ i)
        (hx i).1)
      (dxp_2507 x hx)
      (P2LmainB42.L2507.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨164, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨164, by decide⟩ i)
        (hx i).1)
      (dxp_2508 x hx)
      (P2LmainB42.L2508.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨165, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨165, by decide⟩ i)
        (hx i).1)
      (dxp_2509 x hx)
      (P2LmainB42.L2509.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨166, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨166, by decide⟩ i)
        (hx i).1)
      (dxp_2510 x hx)
      (P2LmainB42.L2510.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨167, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨167, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2511.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨168, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨168, by decide⟩ i)
        (hx i).1)
      (dxp_2512 x hx)
      (P2LmainB42.L2512.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨169, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨169, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2513.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨170, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨170, by decide⟩ i)
        (hx i).1)
      (dxp_2514 x hx)
      (P2LmainB42.L2514.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨171, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨171, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2515.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨172, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨172, by decide⟩ i)
        (hx i).1)
      (dxp_2516 x hx)
      (P2LmainB42.L2516.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨173, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨173, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2517.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨174, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨174, by decide⟩ i)
        (hx i).1)
      (dxp_2518 x hx)
      (P2LmainB42.L2518.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨175, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨175, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2519.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨176, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨176, by decide⟩ i)
        (hx i).1)
      (dxp_2520 x hx)
      (P2LmainB42.L2520.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨177, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨177, by decide⟩ i)
        (hx i).1)
      (dxp_2521 x hx)
      (P2LmainB42.L2521.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨178, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨178, by decide⟩ i)
        (hx i).1)
      (dxp_2522 x hx)
      (P2LmainB42.L2522.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨179, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨179, by decide⟩ i)
        (hx i).1)
      (dxp_2523 x hx)
      (P2LmainB42.L2523.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨180, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨180, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2524.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨181, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨181, by decide⟩ i)
        (hx i).1)
      (dxp_2525 x hx)
      (P2LmainB42.L2525.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨182, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨182, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2526.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨183, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨183, by decide⟩ i)
        (hx i).1)
      (dxp_2527 x hx)
      (P2LmainB42.L2527.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨184, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨184, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2528.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨185, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨185, by decide⟩ i)
        (hx i).1)
      (dxp_2529 x hx)
      (P2LmainB42.L2529.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨186, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨186, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2530.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨187, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨187, by decide⟩ i)
        (hx i).1)
      (dxp_2531 x hx)
      (P2LmainB42.L2531.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨188, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨188, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2532.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨189, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨189, by decide⟩ i)
        (hx i).1)
      (dxp_2533 x hx)
      (P2LmainB42.L2533.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨190, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨190, by decide⟩ i)
        (hx i).1)
      (dxp_2534 x hx)
      (P2LmainB42.L2534.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨191, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨191, by decide⟩ i)
        (hx i).1)
      (dxp_2535 x hx)
      (P2LmainB42.L2535.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨192, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨192, by decide⟩ i)
        (hx i).1)
      (dxp_2536 x hx)
      (P2LmainB42.L2536.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨193, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨193, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2537.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨194, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨194, by decide⟩ i)
        (hx i).1)
      (dxp_2538 x hx)
      (P2LmainB43.L2538.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨195, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨195, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2539.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨196, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨196, by decide⟩ i)
        (hx i).1)
      (dxp_2540 x hx)
      (P2LmainB43.L2540.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨197, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨197, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2541.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨198, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨198, by decide⟩ i)
        (hx i).1)
      (dxp_2542 x hx)
      (P2LmainB43.L2542.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨199, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨199, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2543.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨200, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨200, by decide⟩ i)
        (hx i).1)
      (dxp_2544 x hx)
      (P2LmainB43.L2544.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨201, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨201, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2545.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨202, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨202, by decide⟩ i)
        (hx i).1)
      (dxp_2546 x hx)
      (P2LmainB43.L2546.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨203, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨203, by decide⟩ i)
        (hx i).1)
      (dxp_2547 x hx)
      (P2LmainB43.L2547.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨204, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨204, by decide⟩ i)
        (hx i).1)
      (dxp_2548 x hx)
      (P2LmainB43.L2548.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨205, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨205, by decide⟩ i)
        (hx i).1)
      (dxp_2549 x hx)
      (P2LmainB43.L2549.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨206, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨206, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2550.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨207, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨207, by decide⟩ i)
        (hx i).1)
      (dxp_2551 x hx)
      (P2LmainB43.L2551.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨208, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨208, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2552.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell14.leafLo ⟨209, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨209, by decide⟩ i)
        (hx i).1)
      (dxp_2553 x hx)
      (P2LmainB43.L2553.target_pos x hx)

/-- **Cell cover**: the whole cell box satisfies the cover predicate. -/
theorem cell_cover (x : Fin 6 → ℝ) (hx : (SB755.cellBox 14).mem x) :
    SB755.P x :=
  CT755Cell14.coverTree_covers (fun j => all_leaves j) x hx

end

#print axioms cell_cover

end RT755Cell14
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
