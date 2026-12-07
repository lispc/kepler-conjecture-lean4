/-
P2RT35 — lane `t11-222-land-w1` (2026-12-06).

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

/-- Leaf 6297 (main, cell 35 pos 2): `deltaX > 0` on the leaf box. -/
theorem dxp_6297 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨2, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨2, by decide⟩ i)
      (CT755Cell35.leafHi ⟨2, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨2, by decide⟩ i)
      (CT755Cell35.leafHi ⟨2, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6302 (main, cell 35 pos 7): `deltaX > 0` on the leaf box. -/
theorem dxp_6302 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨7, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨7, by decide⟩ i)
      (CT755Cell35.leafHi ⟨7, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨7, by decide⟩ i)
      (CT755Cell35.leafHi ⟨7, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6306 (main, cell 35 pos 11): `deltaX > 0` on the leaf box. -/
theorem dxp_6306 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨11, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨11, by decide⟩ i)
      (CT755Cell35.leafHi ⟨11, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨11, by decide⟩ i)
      (CT755Cell35.leafHi ⟨11, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6309 (main, cell 35 pos 14): `deltaX > 0` on the leaf box. -/
theorem dxp_6309 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨14, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨14, by decide⟩ i)
      (CT755Cell35.leafHi ⟨14, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨14, by decide⟩ i)
      (CT755Cell35.leafHi ⟨14, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6312 (main, cell 35 pos 17): `deltaX > 0` on the leaf box. -/
theorem dxp_6312 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨17, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨17, by decide⟩ i)
      (CT755Cell35.leafHi ⟨17, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨17, by decide⟩ i)
      (CT755Cell35.leafHi ⟨17, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6315 (main, cell 35 pos 20): `deltaX > 0` on the leaf box. -/
theorem dxp_6315 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨20, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨20, by decide⟩ i)
      (CT755Cell35.leafHi ⟨20, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨20, by decide⟩ i)
      (CT755Cell35.leafHi ⟨20, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6318 (main, cell 35 pos 23): `deltaX > 0` on the leaf box. -/
theorem dxp_6318 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨23, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨23, by decide⟩ i)
      (CT755Cell35.leafHi ⟨23, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨23, by decide⟩ i)
      (CT755Cell35.leafHi ⟨23, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6320 (main, cell 35 pos 25): `deltaX > 0` on the leaf box. -/
theorem dxp_6320 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨25, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨25, by decide⟩ i)
      (CT755Cell35.leafHi ⟨25, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨25, by decide⟩ i)
      (CT755Cell35.leafHi ⟨25, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6323 (main, cell 35 pos 28): `deltaX > 0` on the leaf box. -/
theorem dxp_6323 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨28, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨28, by decide⟩ i)
      (CT755Cell35.leafHi ⟨28, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨28, by decide⟩ i)
      (CT755Cell35.leafHi ⟨28, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6325 (main, cell 35 pos 30): `deltaX > 0` on the leaf box. -/
theorem dxp_6325 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨30, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨30, by decide⟩ i)
      (CT755Cell35.leafHi ⟨30, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨30, by decide⟩ i)
      (CT755Cell35.leafHi ⟨30, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6327 (main, cell 35 pos 32): `deltaX > 0` on the leaf box. -/
theorem dxp_6327 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨32, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨32, by decide⟩ i)
      (CT755Cell35.leafHi ⟨32, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨32, by decide⟩ i)
      (CT755Cell35.leafHi ⟨32, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6328 (main, cell 35 pos 33): `deltaX > 0` on the leaf box. -/
theorem dxp_6328 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨33, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨33, by decide⟩ i)
      (CT755Cell35.leafHi ⟨33, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨33, by decide⟩ i)
      (CT755Cell35.leafHi ⟨33, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6329 (main, cell 35 pos 34): `deltaX > 0` on the leaf box. -/
theorem dxp_6329 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨34, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨34, by decide⟩ i)
      (CT755Cell35.leafHi ⟨34, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨34, by decide⟩ i)
      (CT755Cell35.leafHi ⟨34, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6330 (main, cell 35 pos 35): `deltaX > 0` on the leaf box. -/
theorem dxp_6330 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨35, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨35, by decide⟩ i)
      (CT755Cell35.leafHi ⟨35, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨35, by decide⟩ i)
      (CT755Cell35.leafHi ⟨35, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6331 (main, cell 35 pos 36): `deltaX > 0` on the leaf box. -/
theorem dxp_6331 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨36, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨36, by decide⟩ i)
      (CT755Cell35.leafHi ⟨36, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨36, by decide⟩ i)
      (CT755Cell35.leafHi ⟨36, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6332 (main, cell 35 pos 37): `deltaX > 0` on the leaf box. -/
theorem dxp_6332 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨37, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨37, by decide⟩ i)
      (CT755Cell35.leafHi ⟨37, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨37, by decide⟩ i)
      (CT755Cell35.leafHi ⟨37, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6333 (main, cell 35 pos 38): `deltaX > 0` on the leaf box. -/
theorem dxp_6333 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨38, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨38, by decide⟩ i)
      (CT755Cell35.leafHi ⟨38, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨38, by decide⟩ i)
      (CT755Cell35.leafHi ⟨38, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6334 (main, cell 35 pos 39): `deltaX > 0` on the leaf box. -/
theorem dxp_6334 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨39, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨39, by decide⟩ i)
      (CT755Cell35.leafHi ⟨39, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨39, by decide⟩ i)
      (CT755Cell35.leafHi ⟨39, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6335 (main, cell 35 pos 40): `deltaX > 0` on the leaf box. -/
theorem dxp_6335 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨40, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨40, by decide⟩ i)
      (CT755Cell35.leafHi ⟨40, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨40, by decide⟩ i)
      (CT755Cell35.leafHi ⟨40, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6336 (main, cell 35 pos 41): `deltaX > 0` on the leaf box. -/
theorem dxp_6336 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨41, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨41, by decide⟩ i)
      (CT755Cell35.leafHi ⟨41, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨41, by decide⟩ i)
      (CT755Cell35.leafHi ⟨41, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6337 (main, cell 35 pos 42): `deltaX > 0` on the leaf box. -/
theorem dxp_6337 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨42, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨42, by decide⟩ i)
      (CT755Cell35.leafHi ⟨42, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨42, by decide⟩ i)
      (CT755Cell35.leafHi ⟨42, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6338 (main, cell 35 pos 43): `deltaX > 0` on the leaf box. -/
theorem dxp_6338 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨43, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨43, by decide⟩ i)
      (CT755Cell35.leafHi ⟨43, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨43, by decide⟩ i)
      (CT755Cell35.leafHi ⟨43, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6339 (main, cell 35 pos 44): `deltaX > 0` on the leaf box. -/
theorem dxp_6339 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨44, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨44, by decide⟩ i)
      (CT755Cell35.leafHi ⟨44, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨44, by decide⟩ i)
      (CT755Cell35.leafHi ⟨44, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6340 (main, cell 35 pos 45): `deltaX > 0` on the leaf box. -/
theorem dxp_6340 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨45, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨45, by decide⟩ i)
      (CT755Cell35.leafHi ⟨45, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨45, by decide⟩ i)
      (CT755Cell35.leafHi ⟨45, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6342 (main, cell 35 pos 47): `deltaX > 0` on the leaf box. -/
theorem dxp_6342 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨47, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨47, by decide⟩ i)
      (CT755Cell35.leafHi ⟨47, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨47, by decide⟩ i)
      (CT755Cell35.leafHi ⟨47, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6343 (main, cell 35 pos 48): `deltaX > 0` on the leaf box. -/
theorem dxp_6343 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨48, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨48, by decide⟩ i)
      (CT755Cell35.leafHi ⟨48, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨48, by decide⟩ i)
      (CT755Cell35.leafHi ⟨48, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6344 (main, cell 35 pos 49): `deltaX > 0` on the leaf box. -/
theorem dxp_6344 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨49, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨49, by decide⟩ i)
      (CT755Cell35.leafHi ⟨49, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨49, by decide⟩ i)
      (CT755Cell35.leafHi ⟨49, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6345 (main, cell 35 pos 50): `deltaX > 0` on the leaf box. -/
theorem dxp_6345 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨50, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨50, by decide⟩ i)
      (CT755Cell35.leafHi ⟨50, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨50, by decide⟩ i)
      (CT755Cell35.leafHi ⟨50, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6347 (main, cell 35 pos 52): `deltaX > 0` on the leaf box. -/
theorem dxp_6347 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨52, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨52, by decide⟩ i)
      (CT755Cell35.leafHi ⟨52, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨52, by decide⟩ i)
      (CT755Cell35.leafHi ⟨52, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6348 (main, cell 35 pos 53): `deltaX > 0` on the leaf box. -/
theorem dxp_6348 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨53, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨53, by decide⟩ i)
      (CT755Cell35.leafHi ⟨53, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨53, by decide⟩ i)
      (CT755Cell35.leafHi ⟨53, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6349 (main, cell 35 pos 54): `deltaX > 0` on the leaf box. -/
theorem dxp_6349 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨54, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨54, by decide⟩ i)
      (CT755Cell35.leafHi ⟨54, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨54, by decide⟩ i)
      (CT755Cell35.leafHi ⟨54, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6350 (main, cell 35 pos 55): `deltaX > 0` on the leaf box. -/
theorem dxp_6350 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨55, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨55, by decide⟩ i)
      (CT755Cell35.leafHi ⟨55, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨55, by decide⟩ i)
      (CT755Cell35.leafHi ⟨55, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6351 (main, cell 35 pos 56): `deltaX > 0` on the leaf box. -/
theorem dxp_6351 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨56, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨56, by decide⟩ i)
      (CT755Cell35.leafHi ⟨56, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨56, by decide⟩ i)
      (CT755Cell35.leafHi ⟨56, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6353 (main, cell 35 pos 58): `deltaX > 0` on the leaf box. -/
theorem dxp_6353 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨58, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨58, by decide⟩ i)
      (CT755Cell35.leafHi ⟨58, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨58, by decide⟩ i)
      (CT755Cell35.leafHi ⟨58, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6354 (main, cell 35 pos 59): `deltaX > 0` on the leaf box. -/
theorem dxp_6354 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨59, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨59, by decide⟩ i)
      (CT755Cell35.leafHi ⟨59, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨59, by decide⟩ i)
      (CT755Cell35.leafHi ⟨59, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6355 (main, cell 35 pos 60): `deltaX > 0` on the leaf box. -/
theorem dxp_6355 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨60, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨60, by decide⟩ i)
      (CT755Cell35.leafHi ⟨60, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨60, by decide⟩ i)
      (CT755Cell35.leafHi ⟨60, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6356 (main, cell 35 pos 61): `deltaX > 0` on the leaf box. -/
theorem dxp_6356 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨61, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨61, by decide⟩ i)
      (CT755Cell35.leafHi ⟨61, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨61, by decide⟩ i)
      (CT755Cell35.leafHi ⟨61, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6357 (main, cell 35 pos 62): `deltaX > 0` on the leaf box. -/
theorem dxp_6357 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨62, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨62, by decide⟩ i)
      (CT755Cell35.leafHi ⟨62, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨62, by decide⟩ i)
      (CT755Cell35.leafHi ⟨62, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6358 (main, cell 35 pos 63): `deltaX > 0` on the leaf box. -/
theorem dxp_6358 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨63, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨63, by decide⟩ i)
      (CT755Cell35.leafHi ⟨63, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨63, by decide⟩ i)
      (CT755Cell35.leafHi ⟨63, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6359 (main, cell 35 pos 64): `deltaX > 0` on the leaf box. -/
theorem dxp_6359 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨64, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨64, by decide⟩ i)
      (CT755Cell35.leafHi ⟨64, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨64, by decide⟩ i)
      (CT755Cell35.leafHi ⟨64, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6360 (main, cell 35 pos 65): `deltaX > 0` on the leaf box. -/
theorem dxp_6360 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨65, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨65, by decide⟩ i)
      (CT755Cell35.leafHi ⟨65, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨65, by decide⟩ i)
      (CT755Cell35.leafHi ⟨65, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6361 (main, cell 35 pos 66): `deltaX > 0` on the leaf box. -/
theorem dxp_6361 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨66, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨66, by decide⟩ i)
      (CT755Cell35.leafHi ⟨66, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨66, by decide⟩ i)
      (CT755Cell35.leafHi ⟨66, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6362 (main, cell 35 pos 67): `deltaX > 0` on the leaf box. -/
theorem dxp_6362 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨67, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨67, by decide⟩ i)
      (CT755Cell35.leafHi ⟨67, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨67, by decide⟩ i)
      (CT755Cell35.leafHi ⟨67, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6363 (main, cell 35 pos 68): `deltaX > 0` on the leaf box. -/
theorem dxp_6363 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨68, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨68, by decide⟩ i)
      (CT755Cell35.leafHi ⟨68, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨68, by decide⟩ i)
      (CT755Cell35.leafHi ⟨68, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6364 (main, cell 35 pos 69): `deltaX > 0` on the leaf box. -/
theorem dxp_6364 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨69, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨69, by decide⟩ i)
      (CT755Cell35.leafHi ⟨69, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨69, by decide⟩ i)
      (CT755Cell35.leafHi ⟨69, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6365 (main, cell 35 pos 70): `deltaX > 0` on the leaf box. -/
theorem dxp_6365 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨70, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨70, by decide⟩ i)
      (CT755Cell35.leafHi ⟨70, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨70, by decide⟩ i)
      (CT755Cell35.leafHi ⟨70, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6366 (main, cell 35 pos 71): `deltaX > 0` on the leaf box. -/
theorem dxp_6366 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨71, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨71, by decide⟩ i)
      (CT755Cell35.leafHi ⟨71, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨71, by decide⟩ i)
      (CT755Cell35.leafHi ⟨71, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6367 (main, cell 35 pos 72): `deltaX > 0` on the leaf box. -/
theorem dxp_6367 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨72, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨72, by decide⟩ i)
      (CT755Cell35.leafHi ⟨72, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨72, by decide⟩ i)
      (CT755Cell35.leafHi ⟨72, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6368 (main, cell 35 pos 73): `deltaX > 0` on the leaf box. -/
theorem dxp_6368 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨73, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨73, by decide⟩ i)
      (CT755Cell35.leafHi ⟨73, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨73, by decide⟩ i)
      (CT755Cell35.leafHi ⟨73, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6376 (main, cell 35 pos 81): `deltaX > 0` on the leaf box. -/
theorem dxp_6376 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨81, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨81, by decide⟩ i)
      (CT755Cell35.leafHi ⟨81, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨81, by decide⟩ i)
      (CT755Cell35.leafHi ⟨81, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6380 (main, cell 35 pos 85): `deltaX > 0` on the leaf box. -/
theorem dxp_6380 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨85, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨85, by decide⟩ i)
      (CT755Cell35.leafHi ⟨85, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨85, by decide⟩ i)
      (CT755Cell35.leafHi ⟨85, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6384 (main, cell 35 pos 89): `deltaX > 0` on the leaf box. -/
theorem dxp_6384 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨89, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨89, by decide⟩ i)
      (CT755Cell35.leafHi ⟨89, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨89, by decide⟩ i)
      (CT755Cell35.leafHi ⟨89, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6393 (main, cell 35 pos 98): `deltaX > 0` on the leaf box. -/
theorem dxp_6393 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨98, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨98, by decide⟩ i)
      (CT755Cell35.leafHi ⟨98, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨98, by decide⟩ i)
      (CT755Cell35.leafHi ⟨98, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6397 (main, cell 35 pos 102): `deltaX > 0` on the leaf box. -/
theorem dxp_6397 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨102, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨102, by decide⟩ i)
      (CT755Cell35.leafHi ⟨102, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨102, by decide⟩ i)
      (CT755Cell35.leafHi ⟨102, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6400 (main, cell 35 pos 105): `deltaX > 0` on the leaf box. -/
theorem dxp_6400 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨105, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨105, by decide⟩ i)
      (CT755Cell35.leafHi ⟨105, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨105, by decide⟩ i)
      (CT755Cell35.leafHi ⟨105, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6401 (main, cell 35 pos 106): `deltaX > 0` on the leaf box. -/
theorem dxp_6401 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨106, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨106, by decide⟩ i)
      (CT755Cell35.leafHi ⟨106, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨106, by decide⟩ i)
      (CT755Cell35.leafHi ⟨106, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6404 (main, cell 35 pos 109): `deltaX > 0` on the leaf box. -/
theorem dxp_6404 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨109, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨109, by decide⟩ i)
      (CT755Cell35.leafHi ⟨109, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨109, by decide⟩ i)
      (CT755Cell35.leafHi ⟨109, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6405 (main, cell 35 pos 110): `deltaX > 0` on the leaf box. -/
theorem dxp_6405 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨110, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨110, by decide⟩ i)
      (CT755Cell35.leafHi ⟨110, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨110, by decide⟩ i)
      (CT755Cell35.leafHi ⟨110, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6407 (main, cell 35 pos 112): `deltaX > 0` on the leaf box. -/
theorem dxp_6407 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨112, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨112, by decide⟩ i)
      (CT755Cell35.leafHi ⟨112, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨112, by decide⟩ i)
      (CT755Cell35.leafHi ⟨112, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6408 (main, cell 35 pos 113): `deltaX > 0` on the leaf box. -/
theorem dxp_6408 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨113, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨113, by decide⟩ i)
      (CT755Cell35.leafHi ⟨113, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨113, by decide⟩ i)
      (CT755Cell35.leafHi ⟨113, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6411 (main, cell 35 pos 116): `deltaX > 0` on the leaf box. -/
theorem dxp_6411 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨116, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨116, by decide⟩ i)
      (CT755Cell35.leafHi ⟨116, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨116, by decide⟩ i)
      (CT755Cell35.leafHi ⟨116, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6415 (main, cell 35 pos 120): `deltaX > 0` on the leaf box. -/
theorem dxp_6415 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨120, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨120, by decide⟩ i)
      (CT755Cell35.leafHi ⟨120, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨120, by decide⟩ i)
      (CT755Cell35.leafHi ⟨120, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6419 (main, cell 35 pos 124): `deltaX > 0` on the leaf box. -/
theorem dxp_6419 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨124, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨124, by decide⟩ i)
      (CT755Cell35.leafHi ⟨124, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨124, by decide⟩ i)
      (CT755Cell35.leafHi ⟨124, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6421 (main, cell 35 pos 126): `deltaX > 0` on the leaf box. -/
theorem dxp_6421 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨126, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨126, by decide⟩ i)
      (CT755Cell35.leafHi ⟨126, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨126, by decide⟩ i)
      (CT755Cell35.leafHi ⟨126, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6424 (main, cell 35 pos 129): `deltaX > 0` on the leaf box. -/
theorem dxp_6424 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨129, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨129, by decide⟩ i)
      (CT755Cell35.leafHi ⟨129, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨129, by decide⟩ i)
      (CT755Cell35.leafHi ⟨129, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6426 (main, cell 35 pos 131): `deltaX > 0` on the leaf box. -/
theorem dxp_6426 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨131, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨131, by decide⟩ i)
      (CT755Cell35.leafHi ⟨131, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨131, by decide⟩ i)
      (CT755Cell35.leafHi ⟨131, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6429 (main, cell 35 pos 134): `deltaX > 0` on the leaf box. -/
theorem dxp_6429 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨134, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨134, by decide⟩ i)
      (CT755Cell35.leafHi ⟨134, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨134, by decide⟩ i)
      (CT755Cell35.leafHi ⟨134, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6431 (main, cell 35 pos 136): `deltaX > 0` on the leaf box. -/
theorem dxp_6431 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨136, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨136, by decide⟩ i)
      (CT755Cell35.leafHi ⟨136, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨136, by decide⟩ i)
      (CT755Cell35.leafHi ⟨136, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6434 (main, cell 35 pos 139): `deltaX > 0` on the leaf box. -/
theorem dxp_6434 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨139, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨139, by decide⟩ i)
      (CT755Cell35.leafHi ⟨139, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨139, by decide⟩ i)
      (CT755Cell35.leafHi ⟨139, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6436 (main, cell 35 pos 141): `deltaX > 0` on the leaf box. -/
theorem dxp_6436 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨141, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨141, by decide⟩ i)
      (CT755Cell35.leafHi ⟨141, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨141, by decide⟩ i)
      (CT755Cell35.leafHi ⟨141, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6437 (main, cell 35 pos 142): `deltaX > 0` on the leaf box. -/
theorem dxp_6437 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨142, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨142, by decide⟩ i)
      (CT755Cell35.leafHi ⟨142, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨142, by decide⟩ i)
      (CT755Cell35.leafHi ⟨142, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6439 (main, cell 35 pos 144): `deltaX > 0` on the leaf box. -/
theorem dxp_6439 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨144, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨144, by decide⟩ i)
      (CT755Cell35.leafHi ⟨144, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨144, by decide⟩ i)
      (CT755Cell35.leafHi ⟨144, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6440 (main, cell 35 pos 145): `deltaX > 0` on the leaf box. -/
theorem dxp_6440 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨145, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨145, by decide⟩ i)
      (CT755Cell35.leafHi ⟨145, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨145, by decide⟩ i)
      (CT755Cell35.leafHi ⟨145, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6441 (main, cell 35 pos 146): `deltaX > 0` on the leaf box. -/
theorem dxp_6441 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨146, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨146, by decide⟩ i)
      (CT755Cell35.leafHi ⟨146, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨146, by decide⟩ i)
      (CT755Cell35.leafHi ⟨146, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6443 (main, cell 35 pos 148): `deltaX > 0` on the leaf box. -/
theorem dxp_6443 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨148, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨148, by decide⟩ i)
      (CT755Cell35.leafHi ⟨148, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨148, by decide⟩ i)
      (CT755Cell35.leafHi ⟨148, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6445 (main, cell 35 pos 150): `deltaX > 0` on the leaf box. -/
theorem dxp_6445 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨150, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨150, by decide⟩ i)
      (CT755Cell35.leafHi ⟨150, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨150, by decide⟩ i)
      (CT755Cell35.leafHi ⟨150, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6446 (main, cell 35 pos 151): `deltaX > 0` on the leaf box. -/
theorem dxp_6446 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨151, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨151, by decide⟩ i)
      (CT755Cell35.leafHi ⟨151, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨151, by decide⟩ i)
      (CT755Cell35.leafHi ⟨151, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6447 (main, cell 35 pos 152): `deltaX > 0` on the leaf box. -/
theorem dxp_6447 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨152, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨152, by decide⟩ i)
      (CT755Cell35.leafHi ⟨152, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨152, by decide⟩ i)
      (CT755Cell35.leafHi ⟨152, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6448 (main, cell 35 pos 153): `deltaX > 0` on the leaf box. -/
theorem dxp_6448 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨153, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨153, by decide⟩ i)
      (CT755Cell35.leafHi ⟨153, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨153, by decide⟩ i)
      (CT755Cell35.leafHi ⟨153, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6450 (main, cell 35 pos 155): `deltaX > 0` on the leaf box. -/
theorem dxp_6450 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨155, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨155, by decide⟩ i)
      (CT755Cell35.leafHi ⟨155, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨155, by decide⟩ i)
      (CT755Cell35.leafHi ⟨155, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6452 (main, cell 35 pos 157): `deltaX > 0` on the leaf box. -/
theorem dxp_6452 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨157, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨157, by decide⟩ i)
      (CT755Cell35.leafHi ⟨157, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨157, by decide⟩ i)
      (CT755Cell35.leafHi ⟨157, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6453 (main, cell 35 pos 158): `deltaX > 0` on the leaf box. -/
theorem dxp_6453 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨158, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨158, by decide⟩ i)
      (CT755Cell35.leafHi ⟨158, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨158, by decide⟩ i)
      (CT755Cell35.leafHi ⟨158, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6455 (main, cell 35 pos 160): `deltaX > 0` on the leaf box. -/
theorem dxp_6455 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨160, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨160, by decide⟩ i)
      (CT755Cell35.leafHi ⟨160, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨160, by decide⟩ i)
      (CT755Cell35.leafHi ⟨160, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6458 (main, cell 35 pos 163): `deltaX > 0` on the leaf box. -/
theorem dxp_6458 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨163, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨163, by decide⟩ i)
      (CT755Cell35.leafHi ⟨163, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨163, by decide⟩ i)
      (CT755Cell35.leafHi ⟨163, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6460 (main, cell 35 pos 165): `deltaX > 0` on the leaf box. -/
theorem dxp_6460 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨165, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨165, by decide⟩ i)
      (CT755Cell35.leafHi ⟨165, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨165, by decide⟩ i)
      (CT755Cell35.leafHi ⟨165, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6462 (main, cell 35 pos 167): `deltaX > 0` on the leaf box. -/
theorem dxp_6462 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨167, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨167, by decide⟩ i)
      (CT755Cell35.leafHi ⟨167, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨167, by decide⟩ i)
      (CT755Cell35.leafHi ⟨167, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6463 (main, cell 35 pos 168): `deltaX > 0` on the leaf box. -/
theorem dxp_6463 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨168, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨168, by decide⟩ i)
      (CT755Cell35.leafHi ⟨168, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨168, by decide⟩ i)
      (CT755Cell35.leafHi ⟨168, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6467 (main, cell 35 pos 172): `deltaX > 0` on the leaf box. -/
theorem dxp_6467 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨172, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨172, by decide⟩ i)
      (CT755Cell35.leafHi ⟨172, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨172, by decide⟩ i)
      (CT755Cell35.leafHi ⟨172, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6471 (main, cell 35 pos 176): `deltaX > 0` on the leaf box. -/
theorem dxp_6471 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨176, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨176, by decide⟩ i)
      (CT755Cell35.leafHi ⟨176, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨176, by decide⟩ i)
      (CT755Cell35.leafHi ⟨176, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6485 (main, cell 35 pos 190): `deltaX > 0` on the leaf box. -/
theorem dxp_6485 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨190, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨190, by decide⟩ i)
      (CT755Cell35.leafHi ⟨190, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨190, by decide⟩ i)
      (CT755Cell35.leafHi ⟨190, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6488 (main, cell 35 pos 193): `deltaX > 0` on the leaf box. -/
theorem dxp_6488 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨193, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨193, by decide⟩ i)
      (CT755Cell35.leafHi ⟨193, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨193, by decide⟩ i)
      (CT755Cell35.leafHi ⟨193, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6491 (main, cell 35 pos 196): `deltaX > 0` on the leaf box. -/
theorem dxp_6491 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨196, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨196, by decide⟩ i)
      (CT755Cell35.leafHi ⟨196, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨196, by decide⟩ i)
      (CT755Cell35.leafHi ⟨196, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6494 (main, cell 35 pos 199): `deltaX > 0` on the leaf box. -/
theorem dxp_6494 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨199, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨199, by decide⟩ i)
      (CT755Cell35.leafHi ⟨199, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨199, by decide⟩ i)
      (CT755Cell35.leafHi ⟨199, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6497 (main, cell 35 pos 202): `deltaX > 0` on the leaf box. -/
theorem dxp_6497 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨202, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨202, by decide⟩ i)
      (CT755Cell35.leafHi ⟨202, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨202, by decide⟩ i)
      (CT755Cell35.leafHi ⟨202, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6499 (main, cell 35 pos 204): `deltaX > 0` on the leaf box. -/
theorem dxp_6499 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨204, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨204, by decide⟩ i)
      (CT755Cell35.leafHi ⟨204, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨204, by decide⟩ i)
      (CT755Cell35.leafHi ⟨204, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6502 (main, cell 35 pos 207): `deltaX > 0` on the leaf box. -/
theorem dxp_6502 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨207, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨207, by decide⟩ i)
      (CT755Cell35.leafHi ⟨207, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨207, by decide⟩ i)
      (CT755Cell35.leafHi ⟨207, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6504 (main, cell 35 pos 209): `deltaX > 0` on the leaf box. -/
theorem dxp_6504 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨209, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨209, by decide⟩ i)
      (CT755Cell35.leafHi ⟨209, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨209, by decide⟩ i)
      (CT755Cell35.leafHi ⟨209, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6506 (main, cell 35 pos 211): `deltaX > 0` on the leaf box. -/
theorem dxp_6506 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨211, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨211, by decide⟩ i)
      (CT755Cell35.leafHi ⟨211, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨211, by decide⟩ i)
      (CT755Cell35.leafHi ⟨211, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6507 (main, cell 35 pos 212): `deltaX > 0` on the leaf box. -/
theorem dxp_6507 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨212, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨212, by decide⟩ i)
      (CT755Cell35.leafHi ⟨212, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨212, by decide⟩ i)
      (CT755Cell35.leafHi ⟨212, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6508 (main, cell 35 pos 213): `deltaX > 0` on the leaf box. -/
theorem dxp_6508 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨213, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨213, by decide⟩ i)
      (CT755Cell35.leafHi ⟨213, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨213, by decide⟩ i)
      (CT755Cell35.leafHi ⟨213, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6509 (main, cell 35 pos 214): `deltaX > 0` on the leaf box. -/
theorem dxp_6509 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨214, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨214, by decide⟩ i)
      (CT755Cell35.leafHi ⟨214, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨214, by decide⟩ i)
      (CT755Cell35.leafHi ⟨214, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6510 (main, cell 35 pos 215): `deltaX > 0` on the leaf box. -/
theorem dxp_6510 (x : Fin 6 → ℝ)
    (hx : (CT755Cell35.leafB ⟨215, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell35.leafLo ⟨215, by decide⟩ i)
      (CT755Cell35.leafHi ⟨215, by decide⟩ i))
    (fun i => halfQ (CT755Cell35.leafLo ⟨215, by decide⟩ i)
      (CT755Cell35.leafHi ⟨215, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- The cell leaves as one dispatch. -/
theorem all_leaves (j : Fin 216) : ∀ x : Fin 6 → ℝ,
    (CT755Cell35.leafB j).mem x → SB755.P x := by
  intro x hx
  fin_cases j
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨0, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨0, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L6295.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨1, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨1, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L6296.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨2, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨2, by decide⟩ i)
        (hx i).1)
      (dxp_6297 x hx)
      (P2LmainB130.L6297.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨3, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨3, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L6298.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨4, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨4, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L6299.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨5, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨5, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L6300.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨6, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨6, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L6301.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨7, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨7, by decide⟩ i)
        (hx i).1)
      (dxp_6302 x hx)
      (P2LmainB130.L6302.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨8, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨8, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L6303.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨9, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨9, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L6304.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨10, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨10, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L6305.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨11, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨11, by decide⟩ i)
        (hx i).1)
      (dxp_6306 x hx)
      (P2LmainB130.L6306.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨12, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨12, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L6307.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨13, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨13, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L6308.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨14, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨14, by decide⟩ i)
        (hx i).1)
      (dxp_6309 x hx)
      (P2LmainB130.L6309.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨15, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨15, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B6.L6310.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨16, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨16, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B6.L6311.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨17, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨17, by decide⟩ i)
        (hx i).1)
      (dxp_6312 x hx)
      (P2LmainB130.L6312.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨18, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨18, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B6.L6313.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨19, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨19, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B6.L6314.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨20, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨20, by decide⟩ i)
        (hx i).1)
      (dxp_6315 x hx)
      (P2LmainB130.L6315.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨21, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨21, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B6.L6316.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨22, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨22, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L6317.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨23, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨23, by decide⟩ i)
        (hx i).1)
      (dxp_6318 x hx)
      (P2LmainB130.L6318.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨24, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨24, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L6319.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨25, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨25, by decide⟩ i)
        (hx i).1)
      (dxp_6320 x hx)
      (P2LmainB130.L6320.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨26, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨26, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L6321.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨27, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨27, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L6322.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨28, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨28, by decide⟩ i)
        (hx i).1)
      (dxp_6323 x hx)
      (P2LmainB130.L6323.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨29, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨29, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L6324.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨30, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨30, by decide⟩ i)
        (hx i).1)
      (dxp_6325 x hx)
      (P2LmainB131.L6325.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨31, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨31, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L6326.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨32, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨32, by decide⟩ i)
        (hx i).1)
      (dxp_6327 x hx)
      (P2LmainB131.L6327.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨33, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨33, by decide⟩ i)
        (hx i).1)
      (dxp_6328 x hx)
      (P2LmainB131.L6328.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨34, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨34, by decide⟩ i)
        (hx i).1)
      (dxp_6329 x hx)
      (P2LmainB131.L6329.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨35, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨35, by decide⟩ i)
        (hx i).1)
      (dxp_6330 x hx)
      (P2LmainB131.L6330.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨36, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨36, by decide⟩ i)
        (hx i).1)
      (dxp_6331 x hx)
      (P2LmainB131.L6331.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨37, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨37, by decide⟩ i)
        (hx i).1)
      (dxp_6332 x hx)
      (P2LmainB131.L6332.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨38, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨38, by decide⟩ i)
        (hx i).1)
      (dxp_6333 x hx)
      (P2LmainB131.L6333.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨39, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨39, by decide⟩ i)
        (hx i).1)
      (dxp_6334 x hx)
      (P2LmainB131.L6334.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨40, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨40, by decide⟩ i)
        (hx i).1)
      (dxp_6335 x hx)
      (P2LmainB131.L6335.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨41, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨41, by decide⟩ i)
        (hx i).1)
      (dxp_6336 x hx)
      (P2LmainB131.L6336.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨42, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨42, by decide⟩ i)
        (hx i).1)
      (dxp_6337 x hx)
      (P2LmainB131.L6337.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨43, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨43, by decide⟩ i)
        (hx i).1)
      (dxp_6338 x hx)
      (P2LmainB131.L6338.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨44, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨44, by decide⟩ i)
        (hx i).1)
      (dxp_6339 x hx)
      (P2LmainB131.L6339.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨45, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨45, by decide⟩ i)
        (hx i).1)
      (dxp_6340 x hx)
      (P2LmainB131.L6340.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨46, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨46, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B6.L6341.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨47, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨47, by decide⟩ i)
        (hx i).1)
      (dxp_6342 x hx)
      (P2LmainB131.L6342.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨48, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨48, by decide⟩ i)
        (hx i).1)
      (dxp_6343 x hx)
      (P2LmainB131.L6343.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨49, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨49, by decide⟩ i)
        (hx i).1)
      (dxp_6344 x hx)
      (P2LmainB131.L6344.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨50, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨50, by decide⟩ i)
        (hx i).1)
      (dxp_6345 x hx)
      (P2LmainB131.L6345.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨51, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨51, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B6.L6346.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨52, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨52, by decide⟩ i)
        (hx i).1)
      (dxp_6347 x hx)
      (P2LmainB131.L6347.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨53, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨53, by decide⟩ i)
        (hx i).1)
      (dxp_6348 x hx)
      (P2LmainB131.L6348.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨54, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨54, by decide⟩ i)
        (hx i).1)
      (dxp_6349 x hx)
      (P2LmainB131.L6349.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨55, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨55, by decide⟩ i)
        (hx i).1)
      (dxp_6350 x hx)
      (P2LmainB131.L6350.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨56, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨56, by decide⟩ i)
        (hx i).1)
      (dxp_6351 x hx)
      (P2LmainB131.L6351.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨57, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨57, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B6.L6352.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨58, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨58, by decide⟩ i)
        (hx i).1)
      (dxp_6353 x hx)
      (P2LmainB131.L6353.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨59, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨59, by decide⟩ i)
        (hx i).1)
      (dxp_6354 x hx)
      (P2LmainB132.L6354.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨60, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨60, by decide⟩ i)
        (hx i).1)
      (dxp_6355 x hx)
      (P2LmainB132.L6355.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨61, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨61, by decide⟩ i)
        (hx i).1)
      (dxp_6356 x hx)
      (P2LmainB132.L6356.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨62, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨62, by decide⟩ i)
        (hx i).1)
      (dxp_6357 x hx)
      (P2LmainB132.L6357.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨63, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨63, by decide⟩ i)
        (hx i).1)
      (dxp_6358 x hx)
      (P2LmainB132.L6358.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨64, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨64, by decide⟩ i)
        (hx i).1)
      (dxp_6359 x hx)
      (P2LmainB132.L6359.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨65, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨65, by decide⟩ i)
        (hx i).1)
      (dxp_6360 x hx)
      (P2LmainB132.L6360.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨66, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨66, by decide⟩ i)
        (hx i).1)
      (dxp_6361 x hx)
      (P2LmainB132.L6361.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨67, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨67, by decide⟩ i)
        (hx i).1)
      (dxp_6362 x hx)
      (P2LmainB132.L6362.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨68, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨68, by decide⟩ i)
        (hx i).1)
      (dxp_6363 x hx)
      (P2LmainB132.L6363.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨69, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨69, by decide⟩ i)
        (hx i).1)
      (dxp_6364 x hx)
      (P2LmainB132.L6364.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨70, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨70, by decide⟩ i)
        (hx i).1)
      (dxp_6365 x hx)
      (P2LmainB132.L6365.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨71, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨71, by decide⟩ i)
        (hx i).1)
      (dxp_6366 x hx)
      (P2LmainB132.L6366.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨72, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨72, by decide⟩ i)
        (hx i).1)
      (dxp_6367 x hx)
      (P2LmainB132.L6367.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨73, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨73, by decide⟩ i)
        (hx i).1)
      (dxp_6368 x hx)
      (P2LmainB132.L6368.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨74, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨74, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B6.L6369.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L6370.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨76, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨76, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L6371.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L6372.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨78, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨78, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L6373.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L6374.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨80, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨80, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B6.L6375.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨81, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨81, by decide⟩ i)
        (hx i).1)
      (dxp_6376 x hx)
      (P2LmainB132.L6376.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L6377.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L6378.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨84, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨84, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B6.L6379.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨85, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨85, by decide⟩ i)
        (hx i).1)
      (dxp_6380 x hx)
      (P2LmainB132.L6380.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L6381.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L6382.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨88, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨88, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B6.L6383.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨89, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨89, by decide⟩ i)
        (hx i).1)
      (dxp_6384 x hx)
      (P2LmainB132.L6384.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L6385.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L6386.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨92, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨92, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B6.L6387.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨93, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨93, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B6.L6388.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨94, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨94, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B6.L6389.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L6390.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L6391.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨97, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨97, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B6.L6392.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨98, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨98, by decide⟩ i)
        (hx i).1)
      (dxp_6393 x hx)
      (P2LmainB132.L6393.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L6394.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L6395.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨101, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨101, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B6.L6396.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨102, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨102, by decide⟩ i)
        (hx i).1)
      (dxp_6397 x hx)
      (P2LmainB132.L6397.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L6398.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L6399.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨105, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨105, by decide⟩ i)
        (hx i).1)
      (dxp_6400 x hx)
      (P2LmainB132.L6400.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨106, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨106, by decide⟩ i)
        (hx i).1)
      (dxp_6401 x hx)
      (P2LmainB132.L6401.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L6402.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L6403.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨109, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨109, by decide⟩ i)
        (hx i).1)
      (dxp_6404 x hx)
      (P2LmainB132.L6404.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨110, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨110, by decide⟩ i)
        (hx i).1)
      (dxp_6405 x hx)
      (P2LmainB132.L6405.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L6406.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨112, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨112, by decide⟩ i)
        (hx i).1)
      (dxp_6407 x hx)
      (P2LmainB132.L6407.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨113, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨113, by decide⟩ i)
        (hx i).1)
      (dxp_6408 x hx)
      (P2LmainB133.L6408.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨114, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨114, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L6409.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨115, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨115, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B6.L6410.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨116, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨116, by decide⟩ i)
        (hx i).1)
      (dxp_6411 x hx)
      (P2LmainB133.L6411.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨117, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨117, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B6.L6412.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨118, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨118, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L6413.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨119, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨119, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B6.L6414.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨120, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨120, by decide⟩ i)
        (hx i).1)
      (dxp_6415 x hx)
      (P2LmainB133.L6415.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨121, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨121, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B6.L6416.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨122, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨122, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L6417.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨123, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨123, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L6418.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨124, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨124, by decide⟩ i)
        (hx i).1)
      (dxp_6419 x hx)
      (P2LmainB133.L6419.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨125, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨125, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L6420.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨126, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨126, by decide⟩ i)
        (hx i).1)
      (dxp_6421 x hx)
      (P2LmainB133.L6421.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨127, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨127, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L6422.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨128, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨128, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L6423.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨129, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨129, by decide⟩ i)
        (hx i).1)
      (dxp_6424 x hx)
      (P2LmainB133.L6424.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨130, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨130, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L6425.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨131, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨131, by decide⟩ i)
        (hx i).1)
      (dxp_6426 x hx)
      (P2LmainB133.L6426.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨132, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨132, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L6427.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨133, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨133, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L6428.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨134, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨134, by decide⟩ i)
        (hx i).1)
      (dxp_6429 x hx)
      (P2LmainB133.L6429.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨135, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨135, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L6430.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨136, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨136, by decide⟩ i)
        (hx i).1)
      (dxp_6431 x hx)
      (P2LmainB133.L6431.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨137, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨137, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L6432.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨138, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨138, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L6433.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨139, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨139, by decide⟩ i)
        (hx i).1)
      (dxp_6434 x hx)
      (P2LmainB133.L6434.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨140, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨140, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L6435.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨141, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨141, by decide⟩ i)
        (hx i).1)
      (dxp_6436 x hx)
      (P2LmainB133.L6436.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨142, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨142, by decide⟩ i)
        (hx i).1)
      (dxp_6437 x hx)
      (P2LmainB133.L6437.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨143, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨143, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L6438.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨144, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨144, by decide⟩ i)
        (hx i).1)
      (dxp_6439 x hx)
      (P2LmainB133.L6439.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨145, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨145, by decide⟩ i)
        (hx i).1)
      (dxp_6440 x hx)
      (P2LmainB133.L6440.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨146, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨146, by decide⟩ i)
        (hx i).1)
      (dxp_6441 x hx)
      (P2LmainB133.L6441.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨147, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨147, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L6442.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨148, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨148, by decide⟩ i)
        (hx i).1)
      (dxp_6443 x hx)
      (P2LmainB133.L6443.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨149, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨149, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L6444.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨150, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨150, by decide⟩ i)
        (hx i).1)
      (dxp_6445 x hx)
      (P2LmainB133.L6445.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨151, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨151, by decide⟩ i)
        (hx i).1)
      (dxp_6446 x hx)
      (P2LmainB133.L6446.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨152, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨152, by decide⟩ i)
        (hx i).1)
      (dxp_6447 x hx)
      (P2LmainB133.L6447.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨153, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨153, by decide⟩ i)
        (hx i).1)
      (dxp_6448 x hx)
      (P2LmainB133.L6448.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨154, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨154, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L6449.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨155, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨155, by decide⟩ i)
        (hx i).1)
      (dxp_6450 x hx)
      (P2LmainB133.L6450.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨156, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨156, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L6451.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨157, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨157, by decide⟩ i)
        (hx i).1)
      (dxp_6452 x hx)
      (P2LmainB133.L6452.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨158, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨158, by decide⟩ i)
        (hx i).1)
      (dxp_6453 x hx)
      (P2LmainB133.L6453.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨159, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨159, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L6454.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨160, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨160, by decide⟩ i)
        (hx i).1)
      (dxp_6455 x hx)
      (P2LmainB133.L6455.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨161, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨161, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L6456.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨162, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨162, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L6457.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨163, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨163, by decide⟩ i)
        (hx i).1)
      (dxp_6458 x hx)
      (P2LmainB133.L6458.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨164, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨164, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B11.L6459.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨165, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨165, by decide⟩ i)
        (hx i).1)
      (dxp_6460 x hx)
      (P2LmainB134.L6460.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨166, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨166, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B11.L6461.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨167, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨167, by decide⟩ i)
        (hx i).1)
      (dxp_6462 x hx)
      (P2LmainB134.L6462.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨168, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨168, by decide⟩ i)
        (hx i).1)
      (dxp_6463 x hx)
      (P2LmainB134.L6463.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨169, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨169, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B6.L6464.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨170, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨170, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B11.L6465.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨171, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨171, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B6.L6466.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨172, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨172, by decide⟩ i)
        (hx i).1)
      (dxp_6467 x hx)
      (P2LmainB134.L6467.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨173, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨173, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B6.L6468.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨174, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨174, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B11.L6469.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨175, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨175, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B6.L6470.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨176, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨176, by decide⟩ i)
        (hx i).1)
      (dxp_6471 x hx)
      (P2LmainB134.L6471.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨177, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨177, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B6.L6472.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨178, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨178, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B11.L6473.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨179, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨179, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B6.L6474.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨180, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨180, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B6.L6475.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨181, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨181, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B6.L6476.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨182, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨182, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B6.L6477.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨183, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨183, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B11.L6478.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨184, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨184, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B6.L6479.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨185, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨185, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B6.L6480.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨186, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨186, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B6.L6481.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨187, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨187, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B6.L6482.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨188, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨188, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B11.L6483.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨189, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨189, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B6.L6484.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨190, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨190, by decide⟩ i)
        (hx i).1)
      (dxp_6485 x hx)
      (P2LmainB134.L6485.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨191, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨191, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B6.L6486.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨192, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨192, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B6.L6487.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨193, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨193, by decide⟩ i)
        (hx i).1)
      (dxp_6488 x hx)
      (P2LmainB134.L6488.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨194, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨194, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B6.L6489.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨195, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨195, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B6.L6490.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨196, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨196, by decide⟩ i)
        (hx i).1)
      (dxp_6491 x hx)
      (P2LmainB134.L6491.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨197, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨197, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B6.L6492.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨198, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨198, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B6.L6493.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨199, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨199, by decide⟩ i)
        (hx i).1)
      (dxp_6494 x hx)
      (P2LmainB134.L6494.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨200, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨200, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B6.L6495.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨201, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨201, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B11.L6496.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨202, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨202, by decide⟩ i)
        (hx i).1)
      (dxp_6497 x hx)
      (P2LmainB134.L6497.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨203, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨203, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B6.L6498.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨204, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨204, by decide⟩ i)
        (hx i).1)
      (dxp_6499 x hx)
      (P2LmainB134.L6499.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨205, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨205, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B11.L6500.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨206, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨206, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B11.L6501.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨207, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨207, by decide⟩ i)
        (hx i).1)
      (dxp_6502 x hx)
      (P2LmainB134.L6502.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨208, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨208, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B6.L6503.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨209, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨209, by decide⟩ i)
        (hx i).1)
      (dxp_6504 x hx)
      (P2LmainB134.L6504.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨210, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨210, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B11.L6505.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨211, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨211, by decide⟩ i)
        (hx i).1)
      (dxp_6506 x hx)
      (P2LmainB134.L6506.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨212, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨212, by decide⟩ i)
        (hx i).1)
      (dxp_6507 x hx)
      (P2LmainB134.L6507.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨213, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨213, by decide⟩ i)
        (hx i).1)
      (dxp_6508 x hx)
      (P2LmainB134.L6508.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨214, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨214, by decide⟩ i)
        (hx i).1)
      (dxp_6509 x hx)
      (P2LmainB134.L6509.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell35.leafLo ⟨215, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨215, by decide⟩ i)
        (hx i).1)
      (dxp_6510 x hx)
      (P2LmainB134.L6510.target_pos x hx)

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
