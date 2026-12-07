/-
P2RT18 — lane `t11-222-land-w1` (2026-12-06).

Cell 18: 259 leaves (main:138, c234:5, c126:2, c135:24, s45:90).
Per-leaf disjunct dispatch + the cell cover through `CT755Cell18.coverTree`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.DeltaXTaylor
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Disj
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc126B2
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc135B8
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc234B1
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB57
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB58
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB59
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB60
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB61
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB62
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Ls45B1

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot755
namespace RT755Cell18

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero toQ_lt toQ_dZero)

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section

/-- Every cell leaf box has a strictly positive lower corner. -/
theorem leafLo_pos (j : Fin 259) (i : Fin 6) :
    (0 : ℚ) < ((CT755Cell18.leafLo j i).toQ) := by
  have h : (dZero.lt (CT755Cell18.leafLo j i)) = true := by
    revert j i
    decide +kernel
  have h2 := (toQ_lt dZero (CT755Cell18.leafLo j i)).mp h
  rwa [toQ_dZero] at h2

/-- Leaf 3289 (main, cell 18 pos 4): `deltaX > 0` on the leaf box. -/
theorem dxp_3289 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨4, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨4, by decide⟩ i)
      (CT755Cell18.leafHi ⟨4, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨4, by decide⟩ i)
      (CT755Cell18.leafHi ⟨4, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3294 (main, cell 18 pos 9): `deltaX > 0` on the leaf box. -/
theorem dxp_3294 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨9, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨9, by decide⟩ i)
      (CT755Cell18.leafHi ⟨9, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨9, by decide⟩ i)
      (CT755Cell18.leafHi ⟨9, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3295 (main, cell 18 pos 10): `deltaX > 0` on the leaf box. -/
theorem dxp_3295 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨10, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨10, by decide⟩ i)
      (CT755Cell18.leafHi ⟨10, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨10, by decide⟩ i)
      (CT755Cell18.leafHi ⟨10, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3298 (main, cell 18 pos 13): `deltaX > 0` on the leaf box. -/
theorem dxp_3298 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨13, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨13, by decide⟩ i)
      (CT755Cell18.leafHi ⟨13, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨13, by decide⟩ i)
      (CT755Cell18.leafHi ⟨13, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3299 (main, cell 18 pos 14): `deltaX > 0` on the leaf box. -/
theorem dxp_3299 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨14, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨14, by decide⟩ i)
      (CT755Cell18.leafHi ⟨14, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨14, by decide⟩ i)
      (CT755Cell18.leafHi ⟨14, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3300 (main, cell 18 pos 15): `deltaX > 0` on the leaf box. -/
theorem dxp_3300 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨15, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨15, by decide⟩ i)
      (CT755Cell18.leafHi ⟨15, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨15, by decide⟩ i)
      (CT755Cell18.leafHi ⟨15, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3304 (main, cell 18 pos 19): `deltaX > 0` on the leaf box. -/
theorem dxp_3304 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨19, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨19, by decide⟩ i)
      (CT755Cell18.leafHi ⟨19, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨19, by decide⟩ i)
      (CT755Cell18.leafHi ⟨19, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3308 (main, cell 18 pos 23): `deltaX > 0` on the leaf box. -/
theorem dxp_3308 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨23, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨23, by decide⟩ i)
      (CT755Cell18.leafHi ⟨23, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨23, by decide⟩ i)
      (CT755Cell18.leafHi ⟨23, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3310 (main, cell 18 pos 25): `deltaX > 0` on the leaf box. -/
theorem dxp_3310 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨25, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨25, by decide⟩ i)
      (CT755Cell18.leafHi ⟨25, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨25, by decide⟩ i)
      (CT755Cell18.leafHi ⟨25, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3311 (main, cell 18 pos 26): `deltaX > 0` on the leaf box. -/
theorem dxp_3311 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨26, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨26, by decide⟩ i)
      (CT755Cell18.leafHi ⟨26, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨26, by decide⟩ i)
      (CT755Cell18.leafHi ⟨26, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3315 (main, cell 18 pos 30): `deltaX > 0` on the leaf box. -/
theorem dxp_3315 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨30, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨30, by decide⟩ i)
      (CT755Cell18.leafHi ⟨30, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨30, by decide⟩ i)
      (CT755Cell18.leafHi ⟨30, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3316 (main, cell 18 pos 31): `deltaX > 0` on the leaf box. -/
theorem dxp_3316 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨31, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨31, by decide⟩ i)
      (CT755Cell18.leafHi ⟨31, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨31, by decide⟩ i)
      (CT755Cell18.leafHi ⟨31, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3319 (main, cell 18 pos 34): `deltaX > 0` on the leaf box. -/
theorem dxp_3319 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨34, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨34, by decide⟩ i)
      (CT755Cell18.leafHi ⟨34, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨34, by decide⟩ i)
      (CT755Cell18.leafHi ⟨34, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3321 (main, cell 18 pos 36): `deltaX > 0` on the leaf box. -/
theorem dxp_3321 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨36, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨36, by decide⟩ i)
      (CT755Cell18.leafHi ⟨36, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨36, by decide⟩ i)
      (CT755Cell18.leafHi ⟨36, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3324 (main, cell 18 pos 39): `deltaX > 0` on the leaf box. -/
theorem dxp_3324 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨39, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨39, by decide⟩ i)
      (CT755Cell18.leafHi ⟨39, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨39, by decide⟩ i)
      (CT755Cell18.leafHi ⟨39, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3326 (main, cell 18 pos 41): `deltaX > 0` on the leaf box. -/
theorem dxp_3326 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨41, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨41, by decide⟩ i)
      (CT755Cell18.leafHi ⟨41, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨41, by decide⟩ i)
      (CT755Cell18.leafHi ⟨41, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3327 (main, cell 18 pos 42): `deltaX > 0` on the leaf box. -/
theorem dxp_3327 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨42, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨42, by decide⟩ i)
      (CT755Cell18.leafHi ⟨42, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨42, by decide⟩ i)
      (CT755Cell18.leafHi ⟨42, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3330 (main, cell 18 pos 45): `deltaX > 0` on the leaf box. -/
theorem dxp_3330 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨45, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨45, by decide⟩ i)
      (CT755Cell18.leafHi ⟨45, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨45, by decide⟩ i)
      (CT755Cell18.leafHi ⟨45, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3332 (main, cell 18 pos 47): `deltaX > 0` on the leaf box. -/
theorem dxp_3332 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨47, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨47, by decide⟩ i)
      (CT755Cell18.leafHi ⟨47, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨47, by decide⟩ i)
      (CT755Cell18.leafHi ⟨47, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3333 (main, cell 18 pos 48): `deltaX > 0` on the leaf box. -/
theorem dxp_3333 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨48, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨48, by decide⟩ i)
      (CT755Cell18.leafHi ⟨48, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨48, by decide⟩ i)
      (CT755Cell18.leafHi ⟨48, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3335 (main, cell 18 pos 50): `deltaX > 0` on the leaf box. -/
theorem dxp_3335 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨50, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨50, by decide⟩ i)
      (CT755Cell18.leafHi ⟨50, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨50, by decide⟩ i)
      (CT755Cell18.leafHi ⟨50, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3340 (main, cell 18 pos 55): `deltaX > 0` on the leaf box. -/
theorem dxp_3340 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨55, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨55, by decide⟩ i)
      (CT755Cell18.leafHi ⟨55, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨55, by decide⟩ i)
      (CT755Cell18.leafHi ⟨55, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3341 (main, cell 18 pos 56): `deltaX > 0` on the leaf box. -/
theorem dxp_3341 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨56, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨56, by decide⟩ i)
      (CT755Cell18.leafHi ⟨56, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨56, by decide⟩ i)
      (CT755Cell18.leafHi ⟨56, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3347 (main, cell 18 pos 62): `deltaX > 0` on the leaf box. -/
theorem dxp_3347 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨62, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨62, by decide⟩ i)
      (CT755Cell18.leafHi ⟨62, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨62, by decide⟩ i)
      (CT755Cell18.leafHi ⟨62, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3353 (main, cell 18 pos 68): `deltaX > 0` on the leaf box. -/
theorem dxp_3353 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨68, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨68, by decide⟩ i)
      (CT755Cell18.leafHi ⟨68, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨68, by decide⟩ i)
      (CT755Cell18.leafHi ⟨68, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3357 (main, cell 18 pos 72): `deltaX > 0` on the leaf box. -/
theorem dxp_3357 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨72, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨72, by decide⟩ i)
      (CT755Cell18.leafHi ⟨72, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨72, by decide⟩ i)
      (CT755Cell18.leafHi ⟨72, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3358 (main, cell 18 pos 73): `deltaX > 0` on the leaf box. -/
theorem dxp_3358 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨73, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨73, by decide⟩ i)
      (CT755Cell18.leafHi ⟨73, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨73, by decide⟩ i)
      (CT755Cell18.leafHi ⟨73, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3361 (main, cell 18 pos 76): `deltaX > 0` on the leaf box. -/
theorem dxp_3361 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨76, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨76, by decide⟩ i)
      (CT755Cell18.leafHi ⟨76, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨76, by decide⟩ i)
      (CT755Cell18.leafHi ⟨76, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3365 (main, cell 18 pos 80): `deltaX > 0` on the leaf box. -/
theorem dxp_3365 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨80, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨80, by decide⟩ i)
      (CT755Cell18.leafHi ⟨80, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨80, by decide⟩ i)
      (CT755Cell18.leafHi ⟨80, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3368 (main, cell 18 pos 83): `deltaX > 0` on the leaf box. -/
theorem dxp_3368 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨83, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨83, by decide⟩ i)
      (CT755Cell18.leafHi ⟨83, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨83, by decide⟩ i)
      (CT755Cell18.leafHi ⟨83, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3369 (main, cell 18 pos 84): `deltaX > 0` on the leaf box. -/
theorem dxp_3369 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨84, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨84, by decide⟩ i)
      (CT755Cell18.leafHi ⟨84, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨84, by decide⟩ i)
      (CT755Cell18.leafHi ⟨84, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3374 (main, cell 18 pos 89): `deltaX > 0` on the leaf box. -/
theorem dxp_3374 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨89, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨89, by decide⟩ i)
      (CT755Cell18.leafHi ⟨89, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨89, by decide⟩ i)
      (CT755Cell18.leafHi ⟨89, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3375 (main, cell 18 pos 90): `deltaX > 0` on the leaf box. -/
theorem dxp_3375 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨90, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨90, by decide⟩ i)
      (CT755Cell18.leafHi ⟨90, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨90, by decide⟩ i)
      (CT755Cell18.leafHi ⟨90, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3377 (main, cell 18 pos 92): `deltaX > 0` on the leaf box. -/
theorem dxp_3377 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨92, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨92, by decide⟩ i)
      (CT755Cell18.leafHi ⟨92, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨92, by decide⟩ i)
      (CT755Cell18.leafHi ⟨92, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3378 (main, cell 18 pos 93): `deltaX > 0` on the leaf box. -/
theorem dxp_3378 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨93, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨93, by decide⟩ i)
      (CT755Cell18.leafHi ⟨93, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨93, by decide⟩ i)
      (CT755Cell18.leafHi ⟨93, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3380 (main, cell 18 pos 95): `deltaX > 0` on the leaf box. -/
theorem dxp_3380 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨95, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨95, by decide⟩ i)
      (CT755Cell18.leafHi ⟨95, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨95, by decide⟩ i)
      (CT755Cell18.leafHi ⟨95, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3382 (main, cell 18 pos 97): `deltaX > 0` on the leaf box. -/
theorem dxp_3382 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨97, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨97, by decide⟩ i)
      (CT755Cell18.leafHi ⟨97, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨97, by decide⟩ i)
      (CT755Cell18.leafHi ⟨97, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3384 (main, cell 18 pos 99): `deltaX > 0` on the leaf box. -/
theorem dxp_3384 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨99, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨99, by decide⟩ i)
      (CT755Cell18.leafHi ⟨99, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨99, by decide⟩ i)
      (CT755Cell18.leafHi ⟨99, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3385 (main, cell 18 pos 100): `deltaX > 0` on the leaf box. -/
theorem dxp_3385 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨100, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨100, by decide⟩ i)
      (CT755Cell18.leafHi ⟨100, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨100, by decide⟩ i)
      (CT755Cell18.leafHi ⟨100, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3387 (main, cell 18 pos 102): `deltaX > 0` on the leaf box. -/
theorem dxp_3387 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨102, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨102, by decide⟩ i)
      (CT755Cell18.leafHi ⟨102, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨102, by decide⟩ i)
      (CT755Cell18.leafHi ⟨102, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3388 (main, cell 18 pos 103): `deltaX > 0` on the leaf box. -/
theorem dxp_3388 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨103, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨103, by decide⟩ i)
      (CT755Cell18.leafHi ⟨103, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨103, by decide⟩ i)
      (CT755Cell18.leafHi ⟨103, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3389 (main, cell 18 pos 104): `deltaX > 0` on the leaf box. -/
theorem dxp_3389 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨104, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨104, by decide⟩ i)
      (CT755Cell18.leafHi ⟨104, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨104, by decide⟩ i)
      (CT755Cell18.leafHi ⟨104, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3392 (main, cell 18 pos 107): `deltaX > 0` on the leaf box. -/
theorem dxp_3392 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨107, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨107, by decide⟩ i)
      (CT755Cell18.leafHi ⟨107, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨107, by decide⟩ i)
      (CT755Cell18.leafHi ⟨107, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3393 (main, cell 18 pos 108): `deltaX > 0` on the leaf box. -/
theorem dxp_3393 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨108, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨108, by decide⟩ i)
      (CT755Cell18.leafHi ⟨108, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨108, by decide⟩ i)
      (CT755Cell18.leafHi ⟨108, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3396 (main, cell 18 pos 111): `deltaX > 0` on the leaf box. -/
theorem dxp_3396 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨111, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨111, by decide⟩ i)
      (CT755Cell18.leafHi ⟨111, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨111, by decide⟩ i)
      (CT755Cell18.leafHi ⟨111, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3398 (main, cell 18 pos 113): `deltaX > 0` on the leaf box. -/
theorem dxp_3398 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨113, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨113, by decide⟩ i)
      (CT755Cell18.leafHi ⟨113, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨113, by decide⟩ i)
      (CT755Cell18.leafHi ⟨113, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3400 (main, cell 18 pos 115): `deltaX > 0` on the leaf box. -/
theorem dxp_3400 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨115, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨115, by decide⟩ i)
      (CT755Cell18.leafHi ⟨115, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨115, by decide⟩ i)
      (CT755Cell18.leafHi ⟨115, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3402 (main, cell 18 pos 117): `deltaX > 0` on the leaf box. -/
theorem dxp_3402 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨117, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨117, by decide⟩ i)
      (CT755Cell18.leafHi ⟨117, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨117, by decide⟩ i)
      (CT755Cell18.leafHi ⟨117, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3403 (main, cell 18 pos 118): `deltaX > 0` on the leaf box. -/
theorem dxp_3403 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨118, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨118, by decide⟩ i)
      (CT755Cell18.leafHi ⟨118, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨118, by decide⟩ i)
      (CT755Cell18.leafHi ⟨118, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3405 (main, cell 18 pos 120): `deltaX > 0` on the leaf box. -/
theorem dxp_3405 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨120, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨120, by decide⟩ i)
      (CT755Cell18.leafHi ⟨120, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨120, by decide⟩ i)
      (CT755Cell18.leafHi ⟨120, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3406 (main, cell 18 pos 121): `deltaX > 0` on the leaf box. -/
theorem dxp_3406 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨121, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨121, by decide⟩ i)
      (CT755Cell18.leafHi ⟨121, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨121, by decide⟩ i)
      (CT755Cell18.leafHi ⟨121, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3407 (main, cell 18 pos 122): `deltaX > 0` on the leaf box. -/
theorem dxp_3407 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨122, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨122, by decide⟩ i)
      (CT755Cell18.leafHi ⟨122, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨122, by decide⟩ i)
      (CT755Cell18.leafHi ⟨122, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3409 (main, cell 18 pos 124): `deltaX > 0` on the leaf box. -/
theorem dxp_3409 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨124, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨124, by decide⟩ i)
      (CT755Cell18.leafHi ⟨124, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨124, by decide⟩ i)
      (CT755Cell18.leafHi ⟨124, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3410 (main, cell 18 pos 125): `deltaX > 0` on the leaf box. -/
theorem dxp_3410 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨125, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨125, by decide⟩ i)
      (CT755Cell18.leafHi ⟨125, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨125, by decide⟩ i)
      (CT755Cell18.leafHi ⟨125, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3411 (main, cell 18 pos 126): `deltaX > 0` on the leaf box. -/
theorem dxp_3411 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨126, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨126, by decide⟩ i)
      (CT755Cell18.leafHi ⟨126, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨126, by decide⟩ i)
      (CT755Cell18.leafHi ⟨126, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3416 (main, cell 18 pos 131): `deltaX > 0` on the leaf box. -/
theorem dxp_3416 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨131, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨131, by decide⟩ i)
      (CT755Cell18.leafHi ⟨131, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨131, by decide⟩ i)
      (CT755Cell18.leafHi ⟨131, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3419 (main, cell 18 pos 134): `deltaX > 0` on the leaf box. -/
theorem dxp_3419 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨134, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨134, by decide⟩ i)
      (CT755Cell18.leafHi ⟨134, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨134, by decide⟩ i)
      (CT755Cell18.leafHi ⟨134, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3421 (main, cell 18 pos 136): `deltaX > 0` on the leaf box. -/
theorem dxp_3421 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨136, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨136, by decide⟩ i)
      (CT755Cell18.leafHi ⟨136, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨136, by decide⟩ i)
      (CT755Cell18.leafHi ⟨136, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3424 (main, cell 18 pos 139): `deltaX > 0` on the leaf box. -/
theorem dxp_3424 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨139, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨139, by decide⟩ i)
      (CT755Cell18.leafHi ⟨139, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨139, by decide⟩ i)
      (CT755Cell18.leafHi ⟨139, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3425 (main, cell 18 pos 140): `deltaX > 0` on the leaf box. -/
theorem dxp_3425 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨140, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨140, by decide⟩ i)
      (CT755Cell18.leafHi ⟨140, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨140, by decide⟩ i)
      (CT755Cell18.leafHi ⟨140, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3427 (main, cell 18 pos 142): `deltaX > 0` on the leaf box. -/
theorem dxp_3427 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨142, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨142, by decide⟩ i)
      (CT755Cell18.leafHi ⟨142, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨142, by decide⟩ i)
      (CT755Cell18.leafHi ⟨142, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3428 (main, cell 18 pos 143): `deltaX > 0` on the leaf box. -/
theorem dxp_3428 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨143, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨143, by decide⟩ i)
      (CT755Cell18.leafHi ⟨143, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨143, by decide⟩ i)
      (CT755Cell18.leafHi ⟨143, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3429 (main, cell 18 pos 144): `deltaX > 0` on the leaf box. -/
theorem dxp_3429 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨144, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨144, by decide⟩ i)
      (CT755Cell18.leafHi ⟨144, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨144, by decide⟩ i)
      (CT755Cell18.leafHi ⟨144, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3432 (main, cell 18 pos 147): `deltaX > 0` on the leaf box. -/
theorem dxp_3432 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨147, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨147, by decide⟩ i)
      (CT755Cell18.leafHi ⟨147, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨147, by decide⟩ i)
      (CT755Cell18.leafHi ⟨147, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3436 (main, cell 18 pos 151): `deltaX > 0` on the leaf box. -/
theorem dxp_3436 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨151, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨151, by decide⟩ i)
      (CT755Cell18.leafHi ⟨151, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨151, by decide⟩ i)
      (CT755Cell18.leafHi ⟨151, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3438 (main, cell 18 pos 153): `deltaX > 0` on the leaf box. -/
theorem dxp_3438 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨153, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨153, by decide⟩ i)
      (CT755Cell18.leafHi ⟨153, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨153, by decide⟩ i)
      (CT755Cell18.leafHi ⟨153, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3441 (main, cell 18 pos 156): `deltaX > 0` on the leaf box. -/
theorem dxp_3441 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨156, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨156, by decide⟩ i)
      (CT755Cell18.leafHi ⟨156, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨156, by decide⟩ i)
      (CT755Cell18.leafHi ⟨156, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3442 (main, cell 18 pos 157): `deltaX > 0` on the leaf box. -/
theorem dxp_3442 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨157, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨157, by decide⟩ i)
      (CT755Cell18.leafHi ⟨157, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨157, by decide⟩ i)
      (CT755Cell18.leafHi ⟨157, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3444 (main, cell 18 pos 159): `deltaX > 0` on the leaf box. -/
theorem dxp_3444 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨159, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨159, by decide⟩ i)
      (CT755Cell18.leafHi ⟨159, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨159, by decide⟩ i)
      (CT755Cell18.leafHi ⟨159, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3447 (main, cell 18 pos 162): `deltaX > 0` on the leaf box. -/
theorem dxp_3447 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨162, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨162, by decide⟩ i)
      (CT755Cell18.leafHi ⟨162, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨162, by decide⟩ i)
      (CT755Cell18.leafHi ⟨162, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3448 (main, cell 18 pos 163): `deltaX > 0` on the leaf box. -/
theorem dxp_3448 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨163, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨163, by decide⟩ i)
      (CT755Cell18.leafHi ⟨163, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨163, by decide⟩ i)
      (CT755Cell18.leafHi ⟨163, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3449 (main, cell 18 pos 164): `deltaX > 0` on the leaf box. -/
theorem dxp_3449 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨164, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨164, by decide⟩ i)
      (CT755Cell18.leafHi ⟨164, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨164, by decide⟩ i)
      (CT755Cell18.leafHi ⟨164, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3450 (main, cell 18 pos 165): `deltaX > 0` on the leaf box. -/
theorem dxp_3450 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨165, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨165, by decide⟩ i)
      (CT755Cell18.leafHi ⟨165, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨165, by decide⟩ i)
      (CT755Cell18.leafHi ⟨165, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3451 (main, cell 18 pos 166): `deltaX > 0` on the leaf box. -/
theorem dxp_3451 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨166, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨166, by decide⟩ i)
      (CT755Cell18.leafHi ⟨166, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨166, by decide⟩ i)
      (CT755Cell18.leafHi ⟨166, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3453 (main, cell 18 pos 168): `deltaX > 0` on the leaf box. -/
theorem dxp_3453 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨168, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨168, by decide⟩ i)
      (CT755Cell18.leafHi ⟨168, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨168, by decide⟩ i)
      (CT755Cell18.leafHi ⟨168, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3454 (main, cell 18 pos 169): `deltaX > 0` on the leaf box. -/
theorem dxp_3454 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨169, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨169, by decide⟩ i)
      (CT755Cell18.leafHi ⟨169, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨169, by decide⟩ i)
      (CT755Cell18.leafHi ⟨169, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3455 (main, cell 18 pos 170): `deltaX > 0` on the leaf box. -/
theorem dxp_3455 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨170, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨170, by decide⟩ i)
      (CT755Cell18.leafHi ⟨170, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨170, by decide⟩ i)
      (CT755Cell18.leafHi ⟨170, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3456 (main, cell 18 pos 171): `deltaX > 0` on the leaf box. -/
theorem dxp_3456 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨171, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨171, by decide⟩ i)
      (CT755Cell18.leafHi ⟨171, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨171, by decide⟩ i)
      (CT755Cell18.leafHi ⟨171, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3457 (main, cell 18 pos 172): `deltaX > 0` on the leaf box. -/
theorem dxp_3457 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨172, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨172, by decide⟩ i)
      (CT755Cell18.leafHi ⟨172, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨172, by decide⟩ i)
      (CT755Cell18.leafHi ⟨172, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3458 (main, cell 18 pos 173): `deltaX > 0` on the leaf box. -/
theorem dxp_3458 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨173, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨173, by decide⟩ i)
      (CT755Cell18.leafHi ⟨173, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨173, by decide⟩ i)
      (CT755Cell18.leafHi ⟨173, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3462 (main, cell 18 pos 177): `deltaX > 0` on the leaf box. -/
theorem dxp_3462 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨177, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨177, by decide⟩ i)
      (CT755Cell18.leafHi ⟨177, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨177, by decide⟩ i)
      (CT755Cell18.leafHi ⟨177, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3463 (main, cell 18 pos 178): `deltaX > 0` on the leaf box. -/
theorem dxp_3463 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨178, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨178, by decide⟩ i)
      (CT755Cell18.leafHi ⟨178, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨178, by decide⟩ i)
      (CT755Cell18.leafHi ⟨178, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3465 (main, cell 18 pos 180): `deltaX > 0` on the leaf box. -/
theorem dxp_3465 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨180, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨180, by decide⟩ i)
      (CT755Cell18.leafHi ⟨180, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨180, by decide⟩ i)
      (CT755Cell18.leafHi ⟨180, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3466 (main, cell 18 pos 181): `deltaX > 0` on the leaf box. -/
theorem dxp_3466 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨181, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨181, by decide⟩ i)
      (CT755Cell18.leafHi ⟨181, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨181, by decide⟩ i)
      (CT755Cell18.leafHi ⟨181, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3468 (main, cell 18 pos 183): `deltaX > 0` on the leaf box. -/
theorem dxp_3468 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨183, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨183, by decide⟩ i)
      (CT755Cell18.leafHi ⟨183, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨183, by decide⟩ i)
      (CT755Cell18.leafHi ⟨183, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3470 (main, cell 18 pos 185): `deltaX > 0` on the leaf box. -/
theorem dxp_3470 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨185, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨185, by decide⟩ i)
      (CT755Cell18.leafHi ⟨185, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨185, by decide⟩ i)
      (CT755Cell18.leafHi ⟨185, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3472 (main, cell 18 pos 187): `deltaX > 0` on the leaf box. -/
theorem dxp_3472 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨187, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨187, by decide⟩ i)
      (CT755Cell18.leafHi ⟨187, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨187, by decide⟩ i)
      (CT755Cell18.leafHi ⟨187, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3473 (main, cell 18 pos 188): `deltaX > 0` on the leaf box. -/
theorem dxp_3473 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨188, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨188, by decide⟩ i)
      (CT755Cell18.leafHi ⟨188, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨188, by decide⟩ i)
      (CT755Cell18.leafHi ⟨188, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3475 (main, cell 18 pos 190): `deltaX > 0` on the leaf box. -/
theorem dxp_3475 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨190, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨190, by decide⟩ i)
      (CT755Cell18.leafHi ⟨190, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨190, by decide⟩ i)
      (CT755Cell18.leafHi ⟨190, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3476 (main, cell 18 pos 191): `deltaX > 0` on the leaf box. -/
theorem dxp_3476 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨191, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨191, by decide⟩ i)
      (CT755Cell18.leafHi ⟨191, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨191, by decide⟩ i)
      (CT755Cell18.leafHi ⟨191, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3477 (main, cell 18 pos 192): `deltaX > 0` on the leaf box. -/
theorem dxp_3477 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨192, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨192, by decide⟩ i)
      (CT755Cell18.leafHi ⟨192, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨192, by decide⟩ i)
      (CT755Cell18.leafHi ⟨192, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3480 (main, cell 18 pos 195): `deltaX > 0` on the leaf box. -/
theorem dxp_3480 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨195, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨195, by decide⟩ i)
      (CT755Cell18.leafHi ⟨195, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨195, by decide⟩ i)
      (CT755Cell18.leafHi ⟨195, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3481 (main, cell 18 pos 196): `deltaX > 0` on the leaf box. -/
theorem dxp_3481 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨196, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨196, by decide⟩ i)
      (CT755Cell18.leafHi ⟨196, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨196, by decide⟩ i)
      (CT755Cell18.leafHi ⟨196, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3484 (main, cell 18 pos 199): `deltaX > 0` on the leaf box. -/
theorem dxp_3484 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨199, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨199, by decide⟩ i)
      (CT755Cell18.leafHi ⟨199, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨199, by decide⟩ i)
      (CT755Cell18.leafHi ⟨199, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3486 (main, cell 18 pos 201): `deltaX > 0` on the leaf box. -/
theorem dxp_3486 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨201, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨201, by decide⟩ i)
      (CT755Cell18.leafHi ⟨201, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨201, by decide⟩ i)
      (CT755Cell18.leafHi ⟨201, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3487 (main, cell 18 pos 202): `deltaX > 0` on the leaf box. -/
theorem dxp_3487 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨202, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨202, by decide⟩ i)
      (CT755Cell18.leafHi ⟨202, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨202, by decide⟩ i)
      (CT755Cell18.leafHi ⟨202, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3489 (main, cell 18 pos 204): `deltaX > 0` on the leaf box. -/
theorem dxp_3489 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨204, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨204, by decide⟩ i)
      (CT755Cell18.leafHi ⟨204, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨204, by decide⟩ i)
      (CT755Cell18.leafHi ⟨204, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3490 (main, cell 18 pos 205): `deltaX > 0` on the leaf box. -/
theorem dxp_3490 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨205, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨205, by decide⟩ i)
      (CT755Cell18.leafHi ⟨205, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨205, by decide⟩ i)
      (CT755Cell18.leafHi ⟨205, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3492 (main, cell 18 pos 207): `deltaX > 0` on the leaf box. -/
theorem dxp_3492 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨207, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨207, by decide⟩ i)
      (CT755Cell18.leafHi ⟨207, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨207, by decide⟩ i)
      (CT755Cell18.leafHi ⟨207, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3493 (main, cell 18 pos 208): `deltaX > 0` on the leaf box. -/
theorem dxp_3493 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨208, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨208, by decide⟩ i)
      (CT755Cell18.leafHi ⟨208, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨208, by decide⟩ i)
      (CT755Cell18.leafHi ⟨208, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3495 (main, cell 18 pos 210): `deltaX > 0` on the leaf box. -/
theorem dxp_3495 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨210, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨210, by decide⟩ i)
      (CT755Cell18.leafHi ⟨210, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨210, by decide⟩ i)
      (CT755Cell18.leafHi ⟨210, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3497 (main, cell 18 pos 212): `deltaX > 0` on the leaf box. -/
theorem dxp_3497 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨212, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨212, by decide⟩ i)
      (CT755Cell18.leafHi ⟨212, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨212, by decide⟩ i)
      (CT755Cell18.leafHi ⟨212, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3498 (main, cell 18 pos 213): `deltaX > 0` on the leaf box. -/
theorem dxp_3498 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨213, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨213, by decide⟩ i)
      (CT755Cell18.leafHi ⟨213, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨213, by decide⟩ i)
      (CT755Cell18.leafHi ⟨213, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3499 (main, cell 18 pos 214): `deltaX > 0` on the leaf box. -/
theorem dxp_3499 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨214, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨214, by decide⟩ i)
      (CT755Cell18.leafHi ⟨214, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨214, by decide⟩ i)
      (CT755Cell18.leafHi ⟨214, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3502 (main, cell 18 pos 217): `deltaX > 0` on the leaf box. -/
theorem dxp_3502 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨217, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨217, by decide⟩ i)
      (CT755Cell18.leafHi ⟨217, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨217, by decide⟩ i)
      (CT755Cell18.leafHi ⟨217, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3503 (main, cell 18 pos 218): `deltaX > 0` on the leaf box. -/
theorem dxp_3503 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨218, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨218, by decide⟩ i)
      (CT755Cell18.leafHi ⟨218, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨218, by decide⟩ i)
      (CT755Cell18.leafHi ⟨218, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3504 (main, cell 18 pos 219): `deltaX > 0` on the leaf box. -/
theorem dxp_3504 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨219, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨219, by decide⟩ i)
      (CT755Cell18.leafHi ⟨219, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨219, by decide⟩ i)
      (CT755Cell18.leafHi ⟨219, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3505 (main, cell 18 pos 220): `deltaX > 0` on the leaf box. -/
theorem dxp_3505 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨220, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨220, by decide⟩ i)
      (CT755Cell18.leafHi ⟨220, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨220, by decide⟩ i)
      (CT755Cell18.leafHi ⟨220, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3506 (main, cell 18 pos 221): `deltaX > 0` on the leaf box. -/
theorem dxp_3506 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨221, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨221, by decide⟩ i)
      (CT755Cell18.leafHi ⟨221, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨221, by decide⟩ i)
      (CT755Cell18.leafHi ⟨221, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3508 (main, cell 18 pos 223): `deltaX > 0` on the leaf box. -/
theorem dxp_3508 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨223, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨223, by decide⟩ i)
      (CT755Cell18.leafHi ⟨223, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨223, by decide⟩ i)
      (CT755Cell18.leafHi ⟨223, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3509 (main, cell 18 pos 224): `deltaX > 0` on the leaf box. -/
theorem dxp_3509 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨224, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨224, by decide⟩ i)
      (CT755Cell18.leafHi ⟨224, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨224, by decide⟩ i)
      (CT755Cell18.leafHi ⟨224, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3510 (main, cell 18 pos 225): `deltaX > 0` on the leaf box. -/
theorem dxp_3510 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨225, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨225, by decide⟩ i)
      (CT755Cell18.leafHi ⟨225, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨225, by decide⟩ i)
      (CT755Cell18.leafHi ⟨225, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3511 (main, cell 18 pos 226): `deltaX > 0` on the leaf box. -/
theorem dxp_3511 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨226, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨226, by decide⟩ i)
      (CT755Cell18.leafHi ⟨226, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨226, by decide⟩ i)
      (CT755Cell18.leafHi ⟨226, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3512 (main, cell 18 pos 227): `deltaX > 0` on the leaf box. -/
theorem dxp_3512 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨227, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨227, by decide⟩ i)
      (CT755Cell18.leafHi ⟨227, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨227, by decide⟩ i)
      (CT755Cell18.leafHi ⟨227, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3515 (main, cell 18 pos 230): `deltaX > 0` on the leaf box. -/
theorem dxp_3515 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨230, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨230, by decide⟩ i)
      (CT755Cell18.leafHi ⟨230, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨230, by decide⟩ i)
      (CT755Cell18.leafHi ⟨230, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3516 (main, cell 18 pos 231): `deltaX > 0` on the leaf box. -/
theorem dxp_3516 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨231, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨231, by decide⟩ i)
      (CT755Cell18.leafHi ⟨231, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨231, by decide⟩ i)
      (CT755Cell18.leafHi ⟨231, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3517 (main, cell 18 pos 232): `deltaX > 0` on the leaf box. -/
theorem dxp_3517 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨232, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨232, by decide⟩ i)
      (CT755Cell18.leafHi ⟨232, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨232, by decide⟩ i)
      (CT755Cell18.leafHi ⟨232, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3518 (main, cell 18 pos 233): `deltaX > 0` on the leaf box. -/
theorem dxp_3518 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨233, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨233, by decide⟩ i)
      (CT755Cell18.leafHi ⟨233, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨233, by decide⟩ i)
      (CT755Cell18.leafHi ⟨233, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3519 (main, cell 18 pos 234): `deltaX > 0` on the leaf box. -/
theorem dxp_3519 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨234, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨234, by decide⟩ i)
      (CT755Cell18.leafHi ⟨234, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨234, by decide⟩ i)
      (CT755Cell18.leafHi ⟨234, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3520 (main, cell 18 pos 235): `deltaX > 0` on the leaf box. -/
theorem dxp_3520 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨235, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨235, by decide⟩ i)
      (CT755Cell18.leafHi ⟨235, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨235, by decide⟩ i)
      (CT755Cell18.leafHi ⟨235, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3521 (main, cell 18 pos 236): `deltaX > 0` on the leaf box. -/
theorem dxp_3521 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨236, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨236, by decide⟩ i)
      (CT755Cell18.leafHi ⟨236, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨236, by decide⟩ i)
      (CT755Cell18.leafHi ⟨236, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3522 (main, cell 18 pos 237): `deltaX > 0` on the leaf box. -/
theorem dxp_3522 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨237, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨237, by decide⟩ i)
      (CT755Cell18.leafHi ⟨237, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨237, by decide⟩ i)
      (CT755Cell18.leafHi ⟨237, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3524 (main, cell 18 pos 239): `deltaX > 0` on the leaf box. -/
theorem dxp_3524 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨239, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨239, by decide⟩ i)
      (CT755Cell18.leafHi ⟨239, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨239, by decide⟩ i)
      (CT755Cell18.leafHi ⟨239, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3525 (main, cell 18 pos 240): `deltaX > 0` on the leaf box. -/
theorem dxp_3525 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨240, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨240, by decide⟩ i)
      (CT755Cell18.leafHi ⟨240, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨240, by decide⟩ i)
      (CT755Cell18.leafHi ⟨240, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3526 (main, cell 18 pos 241): `deltaX > 0` on the leaf box. -/
theorem dxp_3526 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨241, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨241, by decide⟩ i)
      (CT755Cell18.leafHi ⟨241, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨241, by decide⟩ i)
      (CT755Cell18.leafHi ⟨241, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3527 (main, cell 18 pos 242): `deltaX > 0` on the leaf box. -/
theorem dxp_3527 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨242, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨242, by decide⟩ i)
      (CT755Cell18.leafHi ⟨242, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨242, by decide⟩ i)
      (CT755Cell18.leafHi ⟨242, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3528 (main, cell 18 pos 243): `deltaX > 0` on the leaf box. -/
theorem dxp_3528 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨243, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨243, by decide⟩ i)
      (CT755Cell18.leafHi ⟨243, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨243, by decide⟩ i)
      (CT755Cell18.leafHi ⟨243, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3529 (main, cell 18 pos 244): `deltaX > 0` on the leaf box. -/
theorem dxp_3529 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨244, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨244, by decide⟩ i)
      (CT755Cell18.leafHi ⟨244, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨244, by decide⟩ i)
      (CT755Cell18.leafHi ⟨244, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3530 (main, cell 18 pos 245): `deltaX > 0` on the leaf box. -/
theorem dxp_3530 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨245, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨245, by decide⟩ i)
      (CT755Cell18.leafHi ⟨245, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨245, by decide⟩ i)
      (CT755Cell18.leafHi ⟨245, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3531 (main, cell 18 pos 246): `deltaX > 0` on the leaf box. -/
theorem dxp_3531 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨246, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨246, by decide⟩ i)
      (CT755Cell18.leafHi ⟨246, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨246, by decide⟩ i)
      (CT755Cell18.leafHi ⟨246, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3534 (main, cell 18 pos 249): `deltaX > 0` on the leaf box. -/
theorem dxp_3534 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨249, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨249, by decide⟩ i)
      (CT755Cell18.leafHi ⟨249, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨249, by decide⟩ i)
      (CT755Cell18.leafHi ⟨249, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3535 (main, cell 18 pos 250): `deltaX > 0` on the leaf box. -/
theorem dxp_3535 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨250, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨250, by decide⟩ i)
      (CT755Cell18.leafHi ⟨250, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨250, by decide⟩ i)
      (CT755Cell18.leafHi ⟨250, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3536 (main, cell 18 pos 251): `deltaX > 0` on the leaf box. -/
theorem dxp_3536 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨251, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨251, by decide⟩ i)
      (CT755Cell18.leafHi ⟨251, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨251, by decide⟩ i)
      (CT755Cell18.leafHi ⟨251, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3537 (main, cell 18 pos 252): `deltaX > 0` on the leaf box. -/
theorem dxp_3537 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨252, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨252, by decide⟩ i)
      (CT755Cell18.leafHi ⟨252, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨252, by decide⟩ i)
      (CT755Cell18.leafHi ⟨252, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3539 (main, cell 18 pos 254): `deltaX > 0` on the leaf box. -/
theorem dxp_3539 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨254, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨254, by decide⟩ i)
      (CT755Cell18.leafHi ⟨254, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨254, by decide⟩ i)
      (CT755Cell18.leafHi ⟨254, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3540 (main, cell 18 pos 255): `deltaX > 0` on the leaf box. -/
theorem dxp_3540 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨255, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨255, by decide⟩ i)
      (CT755Cell18.leafHi ⟨255, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨255, by decide⟩ i)
      (CT755Cell18.leafHi ⟨255, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3541 (main, cell 18 pos 256): `deltaX > 0` on the leaf box. -/
theorem dxp_3541 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨256, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨256, by decide⟩ i)
      (CT755Cell18.leafHi ⟨256, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨256, by decide⟩ i)
      (CT755Cell18.leafHi ⟨256, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3542 (main, cell 18 pos 257): `deltaX > 0` on the leaf box. -/
theorem dxp_3542 (x : Fin 6 → ℝ)
    (hx : (CT755Cell18.leafB ⟨257, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell18.leafLo ⟨257, by decide⟩ i)
      (CT755Cell18.leafHi ⟨257, by decide⟩ i))
    (fun i => halfQ (CT755Cell18.leafLo ⟨257, by decide⟩ i)
      (CT755Cell18.leafHi ⟨257, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- The cell leaves as one dispatch. -/
theorem all_leaves (j : Fin 259) : ∀ x : Fin 6 → ℝ,
    (CT755Cell18.leafB j).mem x → SB755.P x := by
  intro x hx
  fin_cases j
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3285.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3286.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨2, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨2, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L3287.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨3, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨3, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B1.L3288.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨4, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨4, by decide⟩ i)
        (hx i).1)
      (dxp_3289 x hx)
      (P2LmainB57.L3289.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨5, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨5, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L3290.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3291.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3292.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨8, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨8, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L3293.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨9, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨9, by decide⟩ i)
        (hx i).1)
      (dxp_3294 x hx)
      (P2LmainB57.L3294.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨10, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨10, by decide⟩ i)
        (hx i).1)
      (dxp_3295 x hx)
      (P2LmainB57.L3295.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3296.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨12, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨12, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L3297.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨13, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨13, by decide⟩ i)
        (hx i).1)
      (dxp_3298 x hx)
      (P2LmainB57.L3298.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨14, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨14, by decide⟩ i)
        (hx i).1)
      (dxp_3299 x hx)
      (P2LmainB57.L3299.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨15, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨15, by decide⟩ i)
        (hx i).1)
      (dxp_3300 x hx)
      (P2LmainB57.L3300.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3301.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3302.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨18, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨18, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L3303.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨19, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨19, by decide⟩ i)
        (hx i).1)
      (dxp_3304 x hx)
      (P2LmainB57.L3304.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨20, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨20, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L3305.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3306.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3307.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨23, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨23, by decide⟩ i)
        (hx i).1)
      (dxp_3308 x hx)
      (P2LmainB57.L3308.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3309.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨25, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨25, by decide⟩ i)
        (hx i).1)
      (dxp_3310 x hx)
      (P2LmainB57.L3310.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨26, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨26, by decide⟩ i)
        (hx i).1)
      (dxp_3311 x hx)
      (P2LmainB57.L3311.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3312.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3313.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨29, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨29, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B1.L3314.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨30, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨30, by decide⟩ i)
        (hx i).1)
      (dxp_3315 x hx)
      (P2LmainB57.L3315.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨31, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨31, by decide⟩ i)
        (hx i).1)
      (dxp_3316 x hx)
      (P2LmainB57.L3316.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3317.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨33, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨33, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B1.L3318.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨34, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨34, by decide⟩ i)
        (hx i).1)
      (dxp_3319 x hx)
      (P2LmainB57.L3319.target_pos x hx)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨35, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨35, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B1.L3320.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨36, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨36, by decide⟩ i)
        (hx i).1)
      (dxp_3321 x hx)
      (P2LmainB57.L3321.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3322.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3323.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨39, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨39, by decide⟩ i)
        (hx i).1)
      (dxp_3324 x hx)
      (P2LmainB58.L3324.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3325.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨41, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨41, by decide⟩ i)
        (hx i).1)
      (dxp_3326 x hx)
      (P2LmainB58.L3326.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨42, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨42, by decide⟩ i)
        (hx i).1)
      (dxp_3327 x hx)
      (P2LmainB58.L3327.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3328.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3329.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨45, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨45, by decide⟩ i)
        (hx i).1)
      (dxp_3330 x hx)
      (P2LmainB58.L3330.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3331.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨47, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨47, by decide⟩ i)
        (hx i).1)
      (dxp_3332 x hx)
      (P2LmainB58.L3332.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨48, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨48, by decide⟩ i)
        (hx i).1)
      (dxp_3333 x hx)
      (P2LmainB58.L3333.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3334.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨50, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨50, by decide⟩ i)
        (hx i).1)
      (dxp_3335 x hx)
      (P2LmainB58.L3335.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3336.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨52, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨52, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L3337.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3338.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨54, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨54, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L3339.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨55, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨55, by decide⟩ i)
        (hx i).1)
      (dxp_3340 x hx)
      (P2LmainB58.L3340.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨56, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨56, by decide⟩ i)
        (hx i).1)
      (dxp_3341 x hx)
      (P2LmainB58.L3341.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨57, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨57, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L3342.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3343.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨59, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨59, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L3344.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3345.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨61, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨61, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L3346.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨62, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨62, by decide⟩ i)
        (hx i).1)
      (dxp_3347 x hx)
      (P2LmainB58.L3347.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨63, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨63, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L3348.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3349.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3350.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨66, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨66, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L3351.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨67, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨67, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B1.L3352.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨68, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨68, by decide⟩ i)
        (hx i).1)
      (dxp_3353 x hx)
      (P2LmainB58.L3353.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨69, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨69, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L3354.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3355.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3356.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨72, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨72, by decide⟩ i)
        (hx i).1)
      (dxp_3357 x hx)
      (P2LmainB58.L3357.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨73, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨73, by decide⟩ i)
        (hx i).1)
      (dxp_3358 x hx)
      (P2LmainB58.L3358.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3359.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨75, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨75, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L3360.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨76, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨76, by decide⟩ i)
        (hx i).1)
      (dxp_3361 x hx)
      (P2LmainB58.L3361.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3362.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3363.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨79, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨79, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L3364.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨80, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨80, by decide⟩ i)
        (hx i).1)
      (dxp_3365 x hx)
      (P2LmainB58.L3365.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨81, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨81, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L3366.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3367.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨83, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨83, by decide⟩ i)
        (hx i).1)
      (dxp_3368 x hx)
      (P2LmainB58.L3368.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨84, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨84, by decide⟩ i)
        (hx i).1)
      (dxp_3369 x hx)
      (P2LmainB58.L3369.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3370.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3371.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3372.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3373.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨89, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨89, by decide⟩ i)
        (hx i).1)
      (dxp_3374 x hx)
      (P2LmainB58.L3374.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨90, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨90, by decide⟩ i)
        (hx i).1)
      (dxp_3375 x hx)
      (P2LmainB58.L3375.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3376.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨92, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨92, by decide⟩ i)
        (hx i).1)
      (dxp_3377 x hx)
      (P2LmainB58.L3377.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨93, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨93, by decide⟩ i)
        (hx i).1)
      (dxp_3378 x hx)
      (P2LmainB58.L3378.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3379.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨95, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨95, by decide⟩ i)
        (hx i).1)
      (dxp_3380 x hx)
      (P2LmainB58.L3380.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3381.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨97, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨97, by decide⟩ i)
        (hx i).1)
      (dxp_3382 x hx)
      (P2LmainB58.L3382.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3383.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨99, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨99, by decide⟩ i)
        (hx i).1)
      (dxp_3384 x hx)
      (P2LmainB58.L3384.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨100, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨100, by decide⟩ i)
        (hx i).1)
      (dxp_3385 x hx)
      (P2LmainB58.L3385.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3386.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨102, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨102, by decide⟩ i)
        (hx i).1)
      (dxp_3387 x hx)
      (P2LmainB59.L3387.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨103, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨103, by decide⟩ i)
        (hx i).1)
      (dxp_3388 x hx)
      (P2LmainB59.L3388.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨104, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨104, by decide⟩ i)
        (hx i).1)
      (dxp_3389 x hx)
      (P2LmainB59.L3389.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3390.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3391.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨107, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨107, by decide⟩ i)
        (hx i).1)
      (dxp_3392 x hx)
      (P2LmainB59.L3392.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨108, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨108, by decide⟩ i)
        (hx i).1)
      (dxp_3393 x hx)
      (P2LmainB59.L3393.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3394.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨110, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨110, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L3395.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨111, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨111, by decide⟩ i)
        (hx i).1)
      (dxp_3396 x hx)
      (P2LmainB59.L3396.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3397.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨113, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨113, by decide⟩ i)
        (hx i).1)
      (dxp_3398 x hx)
      (P2LmainB59.L3398.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3399.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨115, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨115, by decide⟩ i)
        (hx i).1)
      (dxp_3400 x hx)
      (P2LmainB59.L3400.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3401.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨117, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨117, by decide⟩ i)
        (hx i).1)
      (dxp_3402 x hx)
      (P2LmainB59.L3402.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨118, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨118, by decide⟩ i)
        (hx i).1)
      (dxp_3403 x hx)
      (P2LmainB59.L3403.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3404.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨120, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨120, by decide⟩ i)
        (hx i).1)
      (dxp_3405 x hx)
      (P2LmainB59.L3405.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨121, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨121, by decide⟩ i)
        (hx i).1)
      (dxp_3406 x hx)
      (P2LmainB59.L3406.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨122, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨122, by decide⟩ i)
        (hx i).1)
      (dxp_3407 x hx)
      (P2LmainB59.L3407.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3408.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨124, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨124, by decide⟩ i)
        (hx i).1)
      (dxp_3409 x hx)
      (P2LmainB59.L3409.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨125, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨125, by decide⟩ i)
        (hx i).1)
      (dxp_3410 x hx)
      (P2LmainB59.L3410.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨126, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨126, by decide⟩ i)
        (hx i).1)
      (dxp_3411 x hx)
      (P2LmainB59.L3411.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3412.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3413.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3414.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨130, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨130, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L3415.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨131, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨131, by decide⟩ i)
        (hx i).1)
      (dxp_3416 x hx)
      (P2LmainB59.L3416.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨132, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨132, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L3417.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3418.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨134, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨134, by decide⟩ i)
        (hx i).1)
      (dxp_3419 x hx)
      (P2LmainB59.L3419.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3420.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨136, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨136, by decide⟩ i)
        (hx i).1)
      (dxp_3421 x hx)
      (P2LmainB59.L3421.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨137, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨137, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L3422.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3423.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨139, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨139, by decide⟩ i)
        (hx i).1)
      (dxp_3424 x hx)
      (P2LmainB59.L3424.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨140, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨140, by decide⟩ i)
        (hx i).1)
      (dxp_3425 x hx)
      (P2LmainB59.L3425.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3426.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨142, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨142, by decide⟩ i)
        (hx i).1)
      (dxp_3427 x hx)
      (P2LmainB59.L3427.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨143, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨143, by decide⟩ i)
        (hx i).1)
      (dxp_3428 x hx)
      (P2LmainB59.L3428.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨144, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨144, by decide⟩ i)
        (hx i).1)
      (dxp_3429 x hx)
      (P2LmainB59.L3429.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3430.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨146, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨146, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L3431.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨147, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨147, by decide⟩ i)
        (hx i).1)
      (dxp_3432 x hx)
      (P2LmainB59.L3432.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨148, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨148, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L3433.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3434.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨150, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨150, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L3435.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨151, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨151, by decide⟩ i)
        (hx i).1)
      (dxp_3436 x hx)
      (P2LmainB60.L3436.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3437.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨153, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨153, by decide⟩ i)
        (hx i).1)
      (dxp_3438 x hx)
      (P2LmainB60.L3438.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨154, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨154, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L3439.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3440.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨156, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨156, by decide⟩ i)
        (hx i).1)
      (dxp_3441 x hx)
      (P2LmainB60.L3441.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨157, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨157, by decide⟩ i)
        (hx i).1)
      (dxp_3442 x hx)
      (P2LmainB60.L3442.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3443.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨159, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨159, by decide⟩ i)
        (hx i).1)
      (dxp_3444 x hx)
      (P2LmainB60.L3444.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3445.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3446.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨162, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨162, by decide⟩ i)
        (hx i).1)
      (dxp_3447 x hx)
      (P2LmainB60.L3447.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨163, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨163, by decide⟩ i)
        (hx i).1)
      (dxp_3448 x hx)
      (P2LmainB60.L3448.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨164, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨164, by decide⟩ i)
        (hx i).1)
      (dxp_3449 x hx)
      (P2LmainB60.L3449.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨165, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨165, by decide⟩ i)
        (hx i).1)
      (dxp_3450 x hx)
      (P2LmainB60.L3450.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨166, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨166, by decide⟩ i)
        (hx i).1)
      (dxp_3451 x hx)
      (P2LmainB60.L3451.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3452.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨168, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨168, by decide⟩ i)
        (hx i).1)
      (dxp_3453 x hx)
      (P2LmainB60.L3453.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨169, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨169, by decide⟩ i)
        (hx i).1)
      (dxp_3454 x hx)
      (P2LmainB60.L3454.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨170, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨170, by decide⟩ i)
        (hx i).1)
      (dxp_3455 x hx)
      (P2LmainB60.L3455.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨171, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨171, by decide⟩ i)
        (hx i).1)
      (dxp_3456 x hx)
      (P2LmainB60.L3456.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨172, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨172, by decide⟩ i)
        (hx i).1)
      (dxp_3457 x hx)
      (P2LmainB60.L3457.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨173, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨173, by decide⟩ i)
        (hx i).1)
      (dxp_3458 x hx)
      (P2LmainB60.L3458.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3459.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3460.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3461.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨177, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨177, by decide⟩ i)
        (hx i).1)
      (dxp_3462 x hx)
      (P2LmainB60.L3462.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨178, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨178, by decide⟩ i)
        (hx i).1)
      (dxp_3463 x hx)
      (P2LmainB60.L3463.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3464.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨180, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨180, by decide⟩ i)
        (hx i).1)
      (dxp_3465 x hx)
      (P2LmainB60.L3465.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨181, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨181, by decide⟩ i)
        (hx i).1)
      (dxp_3466 x hx)
      (P2LmainB60.L3466.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3467.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨183, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨183, by decide⟩ i)
        (hx i).1)
      (dxp_3468 x hx)
      (P2LmainB60.L3468.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3469.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨185, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨185, by decide⟩ i)
        (hx i).1)
      (dxp_3470 x hx)
      (P2LmainB60.L3470.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3471.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨187, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨187, by decide⟩ i)
        (hx i).1)
      (dxp_3472 x hx)
      (P2LmainB60.L3472.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨188, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨188, by decide⟩ i)
        (hx i).1)
      (dxp_3473 x hx)
      (P2LmainB60.L3473.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3474.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨190, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨190, by decide⟩ i)
        (hx i).1)
      (dxp_3475 x hx)
      (P2LmainB60.L3475.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨191, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨191, by decide⟩ i)
        (hx i).1)
      (dxp_3476 x hx)
      (P2LmainB61.L3476.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨192, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨192, by decide⟩ i)
        (hx i).1)
      (dxp_3477 x hx)
      (P2LmainB61.L3477.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3478.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3479.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨195, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨195, by decide⟩ i)
        (hx i).1)
      (dxp_3480 x hx)
      (P2LmainB61.L3480.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨196, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨196, by decide⟩ i)
        (hx i).1)
      (dxp_3481 x hx)
      (P2LmainB61.L3481.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3482.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨198, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨198, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L3483.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨199, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨199, by decide⟩ i)
        (hx i).1)
      (dxp_3484 x hx)
      (P2LmainB61.L3484.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3485.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨201, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨201, by decide⟩ i)
        (hx i).1)
      (dxp_3486 x hx)
      (P2LmainB61.L3486.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨202, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨202, by decide⟩ i)
        (hx i).1)
      (dxp_3487 x hx)
      (P2LmainB61.L3487.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3488.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨204, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨204, by decide⟩ i)
        (hx i).1)
      (dxp_3489 x hx)
      (P2LmainB61.L3489.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨205, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨205, by decide⟩ i)
        (hx i).1)
      (dxp_3490 x hx)
      (P2LmainB61.L3490.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3491.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨207, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨207, by decide⟩ i)
        (hx i).1)
      (dxp_3492 x hx)
      (P2LmainB61.L3492.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨208, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨208, by decide⟩ i)
        (hx i).1)
      (dxp_3493 x hx)
      (P2LmainB61.L3493.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3494.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨210, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨210, by decide⟩ i)
        (hx i).1)
      (dxp_3495 x hx)
      (P2LmainB61.L3495.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3496.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨212, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨212, by decide⟩ i)
        (hx i).1)
      (dxp_3497 x hx)
      (P2LmainB61.L3497.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨213, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨213, by decide⟩ i)
        (hx i).1)
      (dxp_3498 x hx)
      (P2LmainB61.L3498.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨214, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨214, by decide⟩ i)
        (hx i).1)
      (dxp_3499 x hx)
      (P2LmainB61.L3499.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3500.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3501.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨217, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨217, by decide⟩ i)
        (hx i).1)
      (dxp_3502 x hx)
      (P2LmainB61.L3502.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨218, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨218, by decide⟩ i)
        (hx i).1)
      (dxp_3503 x hx)
      (P2LmainB61.L3503.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨219, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨219, by decide⟩ i)
        (hx i).1)
      (dxp_3504 x hx)
      (P2LmainB61.L3504.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨220, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨220, by decide⟩ i)
        (hx i).1)
      (dxp_3505 x hx)
      (P2LmainB61.L3505.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨221, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨221, by decide⟩ i)
        (hx i).1)
      (dxp_3506 x hx)
      (P2LmainB61.L3506.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3507.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨223, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨223, by decide⟩ i)
        (hx i).1)
      (dxp_3508 x hx)
      (P2LmainB61.L3508.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨224, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨224, by decide⟩ i)
        (hx i).1)
      (dxp_3509 x hx)
      (P2LmainB61.L3509.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨225, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨225, by decide⟩ i)
        (hx i).1)
      (dxp_3510 x hx)
      (P2LmainB61.L3510.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨226, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨226, by decide⟩ i)
        (hx i).1)
      (dxp_3511 x hx)
      (P2LmainB61.L3511.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨227, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨227, by decide⟩ i)
        (hx i).1)
      (dxp_3512 x hx)
      (P2LmainB61.L3512.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3513.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3514.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨230, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨230, by decide⟩ i)
        (hx i).1)
      (dxp_3515 x hx)
      (P2LmainB62.L3515.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨231, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨231, by decide⟩ i)
        (hx i).1)
      (dxp_3516 x hx)
      (P2LmainB62.L3516.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨232, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨232, by decide⟩ i)
        (hx i).1)
      (dxp_3517 x hx)
      (P2LmainB62.L3517.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨233, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨233, by decide⟩ i)
        (hx i).1)
      (dxp_3518 x hx)
      (P2LmainB62.L3518.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨234, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨234, by decide⟩ i)
        (hx i).1)
      (dxp_3519 x hx)
      (P2LmainB62.L3519.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨235, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨235, by decide⟩ i)
        (hx i).1)
      (dxp_3520 x hx)
      (P2LmainB62.L3520.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨236, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨236, by decide⟩ i)
        (hx i).1)
      (dxp_3521 x hx)
      (P2LmainB62.L3521.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨237, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨237, by decide⟩ i)
        (hx i).1)
      (dxp_3522 x hx)
      (P2LmainB62.L3522.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3523.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨239, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨239, by decide⟩ i)
        (hx i).1)
      (dxp_3524 x hx)
      (P2LmainB62.L3524.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨240, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨240, by decide⟩ i)
        (hx i).1)
      (dxp_3525 x hx)
      (P2LmainB62.L3525.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨241, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨241, by decide⟩ i)
        (hx i).1)
      (dxp_3526 x hx)
      (P2LmainB62.L3526.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨242, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨242, by decide⟩ i)
        (hx i).1)
      (dxp_3527 x hx)
      (P2LmainB62.L3527.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨243, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨243, by decide⟩ i)
        (hx i).1)
      (dxp_3528 x hx)
      (P2LmainB62.L3528.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨244, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨244, by decide⟩ i)
        (hx i).1)
      (dxp_3529 x hx)
      (P2LmainB62.L3529.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨245, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨245, by decide⟩ i)
        (hx i).1)
      (dxp_3530 x hx)
      (P2LmainB62.L3530.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨246, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨246, by decide⟩ i)
        (hx i).1)
      (dxp_3531 x hx)
      (P2LmainB62.L3531.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3532.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3533.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨249, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨249, by decide⟩ i)
        (hx i).1)
      (dxp_3534 x hx)
      (P2LmainB62.L3534.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨250, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨250, by decide⟩ i)
        (hx i).1)
      (dxp_3535 x hx)
      (P2LmainB62.L3535.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨251, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨251, by decide⟩ i)
        (hx i).1)
      (dxp_3536 x hx)
      (P2LmainB62.L3536.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨252, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨252, by decide⟩ i)
        (hx i).1)
      (dxp_3537 x hx)
      (P2LmainB62.L3537.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3538.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨254, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨254, by decide⟩ i)
        (hx i).1)
      (dxp_3539 x hx)
      (P2LmainB62.L3539.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨255, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨255, by decide⟩ i)
        (hx i).1)
      (dxp_3540 x hx)
      (P2LmainB62.L3540.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨256, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨256, by decide⟩ i)
        (hx i).1)
      (dxp_3541 x hx)
      (P2LmainB62.L3541.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell18.leafLo ⟨257, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨257, by decide⟩ i)
        (hx i).1)
      (dxp_3542 x hx)
      (P2LmainB62.L3542.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3543.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)

/-- **Cell cover**: the whole cell box satisfies the cover predicate. -/
theorem cell_cover (x : Fin 6 → ℝ) (hx : (SB755.cellBox 18).mem x) :
    SB755.P x :=
  CT755Cell18.coverTree_covers (fun j => all_leaves j) x hx

end

#print axioms cell_cover

end RT755Cell18
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
