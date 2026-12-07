/-
P2RT43 — lane `t11-222-land-w1` (2026-12-06).

Cell 43: 179 leaves (main:122, c135:57).
Per-leaf disjunct dispatch + the cell cover through `CT755Cell43.coverTree`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.DeltaXTaylor
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Disj
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc135B12
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc135B13
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB162
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB163
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB164
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB165
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB166
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB167

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot755
namespace RT755Cell43

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero toQ_lt toQ_dZero)

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section

/-- Every cell leaf box has a strictly positive lower corner. -/
theorem leafLo_pos (j : Fin 179) (i : Fin 6) :
    (0 : ℚ) < ((CT755Cell43.leafLo j i).toQ) := by
  have h : (dZero.lt (CT755Cell43.leafLo j i)) = true := by
    revert j i
    decide +kernel
  have h2 := (toQ_lt dZero (CT755Cell43.leafLo j i)).mp h
  rwa [toQ_dZero] at h2

/-- Leaf 7479 (main, cell 43 pos 1): `deltaX > 0` on the leaf box. -/
theorem dxp_7479 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨1, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨1, by decide⟩ i)
      (CT755Cell43.leafHi ⟨1, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨1, by decide⟩ i)
      (CT755Cell43.leafHi ⟨1, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7481 (main, cell 43 pos 3): `deltaX > 0` on the leaf box. -/
theorem dxp_7481 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨3, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨3, by decide⟩ i)
      (CT755Cell43.leafHi ⟨3, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨3, by decide⟩ i)
      (CT755Cell43.leafHi ⟨3, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7484 (main, cell 43 pos 6): `deltaX > 0` on the leaf box. -/
theorem dxp_7484 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨6, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨6, by decide⟩ i)
      (CT755Cell43.leafHi ⟨6, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨6, by decide⟩ i)
      (CT755Cell43.leafHi ⟨6, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7486 (main, cell 43 pos 8): `deltaX > 0` on the leaf box. -/
theorem dxp_7486 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨8, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨8, by decide⟩ i)
      (CT755Cell43.leafHi ⟨8, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨8, by decide⟩ i)
      (CT755Cell43.leafHi ⟨8, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7488 (main, cell 43 pos 10): `deltaX > 0` on the leaf box. -/
theorem dxp_7488 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨10, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨10, by decide⟩ i)
      (CT755Cell43.leafHi ⟨10, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨10, by decide⟩ i)
      (CT755Cell43.leafHi ⟨10, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7489 (main, cell 43 pos 11): `deltaX > 0` on the leaf box. -/
theorem dxp_7489 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨11, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨11, by decide⟩ i)
      (CT755Cell43.leafHi ⟨11, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨11, by decide⟩ i)
      (CT755Cell43.leafHi ⟨11, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7490 (main, cell 43 pos 12): `deltaX > 0` on the leaf box. -/
theorem dxp_7490 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨12, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨12, by decide⟩ i)
      (CT755Cell43.leafHi ⟨12, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨12, by decide⟩ i)
      (CT755Cell43.leafHi ⟨12, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7491 (main, cell 43 pos 13): `deltaX > 0` on the leaf box. -/
theorem dxp_7491 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨13, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨13, by decide⟩ i)
      (CT755Cell43.leafHi ⟨13, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨13, by decide⟩ i)
      (CT755Cell43.leafHi ⟨13, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7492 (main, cell 43 pos 14): `deltaX > 0` on the leaf box. -/
theorem dxp_7492 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨14, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨14, by decide⟩ i)
      (CT755Cell43.leafHi ⟨14, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨14, by decide⟩ i)
      (CT755Cell43.leafHi ⟨14, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7493 (main, cell 43 pos 15): `deltaX > 0` on the leaf box. -/
theorem dxp_7493 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨15, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨15, by decide⟩ i)
      (CT755Cell43.leafHi ⟨15, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨15, by decide⟩ i)
      (CT755Cell43.leafHi ⟨15, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7494 (main, cell 43 pos 16): `deltaX > 0` on the leaf box. -/
theorem dxp_7494 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨16, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨16, by decide⟩ i)
      (CT755Cell43.leafHi ⟨16, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨16, by decide⟩ i)
      (CT755Cell43.leafHi ⟨16, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7495 (main, cell 43 pos 17): `deltaX > 0` on the leaf box. -/
theorem dxp_7495 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨17, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨17, by decide⟩ i)
      (CT755Cell43.leafHi ⟨17, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨17, by decide⟩ i)
      (CT755Cell43.leafHi ⟨17, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7496 (main, cell 43 pos 18): `deltaX > 0` on the leaf box. -/
theorem dxp_7496 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨18, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨18, by decide⟩ i)
      (CT755Cell43.leafHi ⟨18, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨18, by decide⟩ i)
      (CT755Cell43.leafHi ⟨18, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7497 (main, cell 43 pos 19): `deltaX > 0` on the leaf box. -/
theorem dxp_7497 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨19, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨19, by decide⟩ i)
      (CT755Cell43.leafHi ⟨19, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨19, by decide⟩ i)
      (CT755Cell43.leafHi ⟨19, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7498 (main, cell 43 pos 20): `deltaX > 0` on the leaf box. -/
theorem dxp_7498 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨20, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨20, by decide⟩ i)
      (CT755Cell43.leafHi ⟨20, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨20, by decide⟩ i)
      (CT755Cell43.leafHi ⟨20, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7499 (main, cell 43 pos 21): `deltaX > 0` on the leaf box. -/
theorem dxp_7499 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨21, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨21, by decide⟩ i)
      (CT755Cell43.leafHi ⟨21, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨21, by decide⟩ i)
      (CT755Cell43.leafHi ⟨21, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7501 (main, cell 43 pos 23): `deltaX > 0` on the leaf box. -/
theorem dxp_7501 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨23, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨23, by decide⟩ i)
      (CT755Cell43.leafHi ⟨23, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨23, by decide⟩ i)
      (CT755Cell43.leafHi ⟨23, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7503 (main, cell 43 pos 25): `deltaX > 0` on the leaf box. -/
theorem dxp_7503 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨25, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨25, by decide⟩ i)
      (CT755Cell43.leafHi ⟨25, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨25, by decide⟩ i)
      (CT755Cell43.leafHi ⟨25, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7505 (main, cell 43 pos 27): `deltaX > 0` on the leaf box. -/
theorem dxp_7505 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨27, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨27, by decide⟩ i)
      (CT755Cell43.leafHi ⟨27, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨27, by decide⟩ i)
      (CT755Cell43.leafHi ⟨27, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7506 (main, cell 43 pos 28): `deltaX > 0` on the leaf box. -/
theorem dxp_7506 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨28, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨28, by decide⟩ i)
      (CT755Cell43.leafHi ⟨28, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨28, by decide⟩ i)
      (CT755Cell43.leafHi ⟨28, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7507 (main, cell 43 pos 29): `deltaX > 0` on the leaf box. -/
theorem dxp_7507 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨29, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨29, by decide⟩ i)
      (CT755Cell43.leafHi ⟨29, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨29, by decide⟩ i)
      (CT755Cell43.leafHi ⟨29, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7508 (main, cell 43 pos 30): `deltaX > 0` on the leaf box. -/
theorem dxp_7508 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨30, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨30, by decide⟩ i)
      (CT755Cell43.leafHi ⟨30, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨30, by decide⟩ i)
      (CT755Cell43.leafHi ⟨30, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7509 (main, cell 43 pos 31): `deltaX > 0` on the leaf box. -/
theorem dxp_7509 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨31, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨31, by decide⟩ i)
      (CT755Cell43.leafHi ⟨31, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨31, by decide⟩ i)
      (CT755Cell43.leafHi ⟨31, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7510 (main, cell 43 pos 32): `deltaX > 0` on the leaf box. -/
theorem dxp_7510 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨32, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨32, by decide⟩ i)
      (CT755Cell43.leafHi ⟨32, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨32, by decide⟩ i)
      (CT755Cell43.leafHi ⟨32, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7511 (main, cell 43 pos 33): `deltaX > 0` on the leaf box. -/
theorem dxp_7511 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨33, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨33, by decide⟩ i)
      (CT755Cell43.leafHi ⟨33, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨33, by decide⟩ i)
      (CT755Cell43.leafHi ⟨33, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7512 (main, cell 43 pos 34): `deltaX > 0` on the leaf box. -/
theorem dxp_7512 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨34, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨34, by decide⟩ i)
      (CT755Cell43.leafHi ⟨34, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨34, by decide⟩ i)
      (CT755Cell43.leafHi ⟨34, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7513 (main, cell 43 pos 35): `deltaX > 0` on the leaf box. -/
theorem dxp_7513 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨35, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨35, by decide⟩ i)
      (CT755Cell43.leafHi ⟨35, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨35, by decide⟩ i)
      (CT755Cell43.leafHi ⟨35, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7514 (main, cell 43 pos 36): `deltaX > 0` on the leaf box. -/
theorem dxp_7514 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨36, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨36, by decide⟩ i)
      (CT755Cell43.leafHi ⟨36, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨36, by decide⟩ i)
      (CT755Cell43.leafHi ⟨36, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7515 (main, cell 43 pos 37): `deltaX > 0` on the leaf box. -/
theorem dxp_7515 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨37, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨37, by decide⟩ i)
      (CT755Cell43.leafHi ⟨37, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨37, by decide⟩ i)
      (CT755Cell43.leafHi ⟨37, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7516 (main, cell 43 pos 38): `deltaX > 0` on the leaf box. -/
theorem dxp_7516 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨38, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨38, by decide⟩ i)
      (CT755Cell43.leafHi ⟨38, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨38, by decide⟩ i)
      (CT755Cell43.leafHi ⟨38, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7517 (main, cell 43 pos 39): `deltaX > 0` on the leaf box. -/
theorem dxp_7517 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨39, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨39, by decide⟩ i)
      (CT755Cell43.leafHi ⟨39, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨39, by decide⟩ i)
      (CT755Cell43.leafHi ⟨39, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7518 (main, cell 43 pos 40): `deltaX > 0` on the leaf box. -/
theorem dxp_7518 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨40, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨40, by decide⟩ i)
      (CT755Cell43.leafHi ⟨40, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨40, by decide⟩ i)
      (CT755Cell43.leafHi ⟨40, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7519 (main, cell 43 pos 41): `deltaX > 0` on the leaf box. -/
theorem dxp_7519 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨41, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨41, by decide⟩ i)
      (CT755Cell43.leafHi ⟨41, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨41, by decide⟩ i)
      (CT755Cell43.leafHi ⟨41, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7521 (main, cell 43 pos 43): `deltaX > 0` on the leaf box. -/
theorem dxp_7521 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨43, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨43, by decide⟩ i)
      (CT755Cell43.leafHi ⟨43, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨43, by decide⟩ i)
      (CT755Cell43.leafHi ⟨43, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7523 (main, cell 43 pos 45): `deltaX > 0` on the leaf box. -/
theorem dxp_7523 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨45, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨45, by decide⟩ i)
      (CT755Cell43.leafHi ⟨45, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨45, by decide⟩ i)
      (CT755Cell43.leafHi ⟨45, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7524 (main, cell 43 pos 46): `deltaX > 0` on the leaf box. -/
theorem dxp_7524 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨46, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨46, by decide⟩ i)
      (CT755Cell43.leafHi ⟨46, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨46, by decide⟩ i)
      (CT755Cell43.leafHi ⟨46, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7527 (main, cell 43 pos 49): `deltaX > 0` on the leaf box. -/
theorem dxp_7527 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨49, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨49, by decide⟩ i)
      (CT755Cell43.leafHi ⟨49, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨49, by decide⟩ i)
      (CT755Cell43.leafHi ⟨49, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7528 (main, cell 43 pos 50): `deltaX > 0` on the leaf box. -/
theorem dxp_7528 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨50, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨50, by decide⟩ i)
      (CT755Cell43.leafHi ⟨50, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨50, by decide⟩ i)
      (CT755Cell43.leafHi ⟨50, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7530 (main, cell 43 pos 52): `deltaX > 0` on the leaf box. -/
theorem dxp_7530 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨52, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨52, by decide⟩ i)
      (CT755Cell43.leafHi ⟨52, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨52, by decide⟩ i)
      (CT755Cell43.leafHi ⟨52, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7531 (main, cell 43 pos 53): `deltaX > 0` on the leaf box. -/
theorem dxp_7531 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨53, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨53, by decide⟩ i)
      (CT755Cell43.leafHi ⟨53, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨53, by decide⟩ i)
      (CT755Cell43.leafHi ⟨53, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7533 (main, cell 43 pos 55): `deltaX > 0` on the leaf box. -/
theorem dxp_7533 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨55, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨55, by decide⟩ i)
      (CT755Cell43.leafHi ⟨55, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨55, by decide⟩ i)
      (CT755Cell43.leafHi ⟨55, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7534 (main, cell 43 pos 56): `deltaX > 0` on the leaf box. -/
theorem dxp_7534 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨56, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨56, by decide⟩ i)
      (CT755Cell43.leafHi ⟨56, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨56, by decide⟩ i)
      (CT755Cell43.leafHi ⟨56, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7535 (main, cell 43 pos 57): `deltaX > 0` on the leaf box. -/
theorem dxp_7535 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨57, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨57, by decide⟩ i)
      (CT755Cell43.leafHi ⟨57, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨57, by decide⟩ i)
      (CT755Cell43.leafHi ⟨57, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7536 (main, cell 43 pos 58): `deltaX > 0` on the leaf box. -/
theorem dxp_7536 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨58, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨58, by decide⟩ i)
      (CT755Cell43.leafHi ⟨58, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨58, by decide⟩ i)
      (CT755Cell43.leafHi ⟨58, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7537 (main, cell 43 pos 59): `deltaX > 0` on the leaf box. -/
theorem dxp_7537 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨59, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨59, by decide⟩ i)
      (CT755Cell43.leafHi ⟨59, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨59, by decide⟩ i)
      (CT755Cell43.leafHi ⟨59, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7538 (main, cell 43 pos 60): `deltaX > 0` on the leaf box. -/
theorem dxp_7538 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨60, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨60, by decide⟩ i)
      (CT755Cell43.leafHi ⟨60, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨60, by decide⟩ i)
      (CT755Cell43.leafHi ⟨60, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7539 (main, cell 43 pos 61): `deltaX > 0` on the leaf box. -/
theorem dxp_7539 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨61, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨61, by decide⟩ i)
      (CT755Cell43.leafHi ⟨61, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨61, by decide⟩ i)
      (CT755Cell43.leafHi ⟨61, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7540 (main, cell 43 pos 62): `deltaX > 0` on the leaf box. -/
theorem dxp_7540 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨62, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨62, by decide⟩ i)
      (CT755Cell43.leafHi ⟨62, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨62, by decide⟩ i)
      (CT755Cell43.leafHi ⟨62, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7541 (main, cell 43 pos 63): `deltaX > 0` on the leaf box. -/
theorem dxp_7541 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨63, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨63, by decide⟩ i)
      (CT755Cell43.leafHi ⟨63, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨63, by decide⟩ i)
      (CT755Cell43.leafHi ⟨63, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7542 (main, cell 43 pos 64): `deltaX > 0` on the leaf box. -/
theorem dxp_7542 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨64, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨64, by decide⟩ i)
      (CT755Cell43.leafHi ⟨64, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨64, by decide⟩ i)
      (CT755Cell43.leafHi ⟨64, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7543 (main, cell 43 pos 65): `deltaX > 0` on the leaf box. -/
theorem dxp_7543 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨65, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨65, by decide⟩ i)
      (CT755Cell43.leafHi ⟨65, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨65, by decide⟩ i)
      (CT755Cell43.leafHi ⟨65, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7544 (main, cell 43 pos 66): `deltaX > 0` on the leaf box. -/
theorem dxp_7544 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨66, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨66, by decide⟩ i)
      (CT755Cell43.leafHi ⟨66, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨66, by decide⟩ i)
      (CT755Cell43.leafHi ⟨66, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7545 (main, cell 43 pos 67): `deltaX > 0` on the leaf box. -/
theorem dxp_7545 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨67, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨67, by decide⟩ i)
      (CT755Cell43.leafHi ⟨67, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨67, by decide⟩ i)
      (CT755Cell43.leafHi ⟨67, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7546 (main, cell 43 pos 68): `deltaX > 0` on the leaf box. -/
theorem dxp_7546 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨68, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨68, by decide⟩ i)
      (CT755Cell43.leafHi ⟨68, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨68, by decide⟩ i)
      (CT755Cell43.leafHi ⟨68, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7547 (main, cell 43 pos 69): `deltaX > 0` on the leaf box. -/
theorem dxp_7547 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨69, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨69, by decide⟩ i)
      (CT755Cell43.leafHi ⟨69, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨69, by decide⟩ i)
      (CT755Cell43.leafHi ⟨69, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7549 (main, cell 43 pos 71): `deltaX > 0` on the leaf box. -/
theorem dxp_7549 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨71, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨71, by decide⟩ i)
      (CT755Cell43.leafHi ⟨71, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨71, by decide⟩ i)
      (CT755Cell43.leafHi ⟨71, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7551 (main, cell 43 pos 73): `deltaX > 0` on the leaf box. -/
theorem dxp_7551 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨73, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨73, by decide⟩ i)
      (CT755Cell43.leafHi ⟨73, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨73, by decide⟩ i)
      (CT755Cell43.leafHi ⟨73, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7554 (main, cell 43 pos 76): `deltaX > 0` on the leaf box. -/
theorem dxp_7554 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨76, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨76, by decide⟩ i)
      (CT755Cell43.leafHi ⟨76, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨76, by decide⟩ i)
      (CT755Cell43.leafHi ⟨76, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7556 (main, cell 43 pos 78): `deltaX > 0` on the leaf box. -/
theorem dxp_7556 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨78, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨78, by decide⟩ i)
      (CT755Cell43.leafHi ⟨78, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨78, by decide⟩ i)
      (CT755Cell43.leafHi ⟨78, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7558 (main, cell 43 pos 80): `deltaX > 0` on the leaf box. -/
theorem dxp_7558 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨80, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨80, by decide⟩ i)
      (CT755Cell43.leafHi ⟨80, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨80, by decide⟩ i)
      (CT755Cell43.leafHi ⟨80, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7559 (main, cell 43 pos 81): `deltaX > 0` on the leaf box. -/
theorem dxp_7559 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨81, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨81, by decide⟩ i)
      (CT755Cell43.leafHi ⟨81, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨81, by decide⟩ i)
      (CT755Cell43.leafHi ⟨81, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7560 (main, cell 43 pos 82): `deltaX > 0` on the leaf box. -/
theorem dxp_7560 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨82, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨82, by decide⟩ i)
      (CT755Cell43.leafHi ⟨82, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨82, by decide⟩ i)
      (CT755Cell43.leafHi ⟨82, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7561 (main, cell 43 pos 83): `deltaX > 0` on the leaf box. -/
theorem dxp_7561 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨83, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨83, by decide⟩ i)
      (CT755Cell43.leafHi ⟨83, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨83, by decide⟩ i)
      (CT755Cell43.leafHi ⟨83, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7562 (main, cell 43 pos 84): `deltaX > 0` on the leaf box. -/
theorem dxp_7562 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨84, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨84, by decide⟩ i)
      (CT755Cell43.leafHi ⟨84, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨84, by decide⟩ i)
      (CT755Cell43.leafHi ⟨84, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7563 (main, cell 43 pos 85): `deltaX > 0` on the leaf box. -/
theorem dxp_7563 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨85, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨85, by decide⟩ i)
      (CT755Cell43.leafHi ⟨85, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨85, by decide⟩ i)
      (CT755Cell43.leafHi ⟨85, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7564 (main, cell 43 pos 86): `deltaX > 0` on the leaf box. -/
theorem dxp_7564 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨86, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨86, by decide⟩ i)
      (CT755Cell43.leafHi ⟨86, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨86, by decide⟩ i)
      (CT755Cell43.leafHi ⟨86, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7565 (main, cell 43 pos 87): `deltaX > 0` on the leaf box. -/
theorem dxp_7565 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨87, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨87, by decide⟩ i)
      (CT755Cell43.leafHi ⟨87, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨87, by decide⟩ i)
      (CT755Cell43.leafHi ⟨87, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7566 (main, cell 43 pos 88): `deltaX > 0` on the leaf box. -/
theorem dxp_7566 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨88, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨88, by decide⟩ i)
      (CT755Cell43.leafHi ⟨88, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨88, by decide⟩ i)
      (CT755Cell43.leafHi ⟨88, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7567 (main, cell 43 pos 89): `deltaX > 0` on the leaf box. -/
theorem dxp_7567 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨89, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨89, by decide⟩ i)
      (CT755Cell43.leafHi ⟨89, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨89, by decide⟩ i)
      (CT755Cell43.leafHi ⟨89, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7568 (main, cell 43 pos 90): `deltaX > 0` on the leaf box. -/
theorem dxp_7568 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨90, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨90, by decide⟩ i)
      (CT755Cell43.leafHi ⟨90, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨90, by decide⟩ i)
      (CT755Cell43.leafHi ⟨90, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7569 (main, cell 43 pos 91): `deltaX > 0` on the leaf box. -/
theorem dxp_7569 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨91, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨91, by decide⟩ i)
      (CT755Cell43.leafHi ⟨91, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨91, by decide⟩ i)
      (CT755Cell43.leafHi ⟨91, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7570 (main, cell 43 pos 92): `deltaX > 0` on the leaf box. -/
theorem dxp_7570 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨92, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨92, by decide⟩ i)
      (CT755Cell43.leafHi ⟨92, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨92, by decide⟩ i)
      (CT755Cell43.leafHi ⟨92, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7571 (main, cell 43 pos 93): `deltaX > 0` on the leaf box. -/
theorem dxp_7571 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨93, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨93, by decide⟩ i)
      (CT755Cell43.leafHi ⟨93, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨93, by decide⟩ i)
      (CT755Cell43.leafHi ⟨93, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7572 (main, cell 43 pos 94): `deltaX > 0` on the leaf box. -/
theorem dxp_7572 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨94, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨94, by decide⟩ i)
      (CT755Cell43.leafHi ⟨94, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨94, by decide⟩ i)
      (CT755Cell43.leafHi ⟨94, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7573 (main, cell 43 pos 95): `deltaX > 0` on the leaf box. -/
theorem dxp_7573 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨95, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨95, by decide⟩ i)
      (CT755Cell43.leafHi ⟨95, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨95, by decide⟩ i)
      (CT755Cell43.leafHi ⟨95, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7574 (main, cell 43 pos 96): `deltaX > 0` on the leaf box. -/
theorem dxp_7574 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨96, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨96, by decide⟩ i)
      (CT755Cell43.leafHi ⟨96, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨96, by decide⟩ i)
      (CT755Cell43.leafHi ⟨96, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7575 (main, cell 43 pos 97): `deltaX > 0` on the leaf box. -/
theorem dxp_7575 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨97, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨97, by decide⟩ i)
      (CT755Cell43.leafHi ⟨97, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨97, by decide⟩ i)
      (CT755Cell43.leafHi ⟨97, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7576 (main, cell 43 pos 98): `deltaX > 0` on the leaf box. -/
theorem dxp_7576 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨98, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨98, by decide⟩ i)
      (CT755Cell43.leafHi ⟨98, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨98, by decide⟩ i)
      (CT755Cell43.leafHi ⟨98, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7577 (main, cell 43 pos 99): `deltaX > 0` on the leaf box. -/
theorem dxp_7577 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨99, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨99, by decide⟩ i)
      (CT755Cell43.leafHi ⟨99, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨99, by decide⟩ i)
      (CT755Cell43.leafHi ⟨99, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7578 (main, cell 43 pos 100): `deltaX > 0` on the leaf box. -/
theorem dxp_7578 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨100, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨100, by decide⟩ i)
      (CT755Cell43.leafHi ⟨100, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨100, by decide⟩ i)
      (CT755Cell43.leafHi ⟨100, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7579 (main, cell 43 pos 101): `deltaX > 0` on the leaf box. -/
theorem dxp_7579 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨101, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨101, by decide⟩ i)
      (CT755Cell43.leafHi ⟨101, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨101, by decide⟩ i)
      (CT755Cell43.leafHi ⟨101, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7580 (main, cell 43 pos 102): `deltaX > 0` on the leaf box. -/
theorem dxp_7580 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨102, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨102, by decide⟩ i)
      (CT755Cell43.leafHi ⟨102, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨102, by decide⟩ i)
      (CT755Cell43.leafHi ⟨102, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7581 (main, cell 43 pos 103): `deltaX > 0` on the leaf box. -/
theorem dxp_7581 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨103, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨103, by decide⟩ i)
      (CT755Cell43.leafHi ⟨103, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨103, by decide⟩ i)
      (CT755Cell43.leafHi ⟨103, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7582 (main, cell 43 pos 104): `deltaX > 0` on the leaf box. -/
theorem dxp_7582 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨104, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨104, by decide⟩ i)
      (CT755Cell43.leafHi ⟨104, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨104, by decide⟩ i)
      (CT755Cell43.leafHi ⟨104, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7585 (main, cell 43 pos 107): `deltaX > 0` on the leaf box. -/
theorem dxp_7585 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨107, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨107, by decide⟩ i)
      (CT755Cell43.leafHi ⟨107, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨107, by decide⟩ i)
      (CT755Cell43.leafHi ⟨107, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7587 (main, cell 43 pos 109): `deltaX > 0` on the leaf box. -/
theorem dxp_7587 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨109, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨109, by decide⟩ i)
      (CT755Cell43.leafHi ⟨109, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨109, by decide⟩ i)
      (CT755Cell43.leafHi ⟨109, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7590 (main, cell 43 pos 112): `deltaX > 0` on the leaf box. -/
theorem dxp_7590 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨112, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨112, by decide⟩ i)
      (CT755Cell43.leafHi ⟨112, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨112, by decide⟩ i)
      (CT755Cell43.leafHi ⟨112, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7592 (main, cell 43 pos 114): `deltaX > 0` on the leaf box. -/
theorem dxp_7592 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨114, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨114, by decide⟩ i)
      (CT755Cell43.leafHi ⟨114, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨114, by decide⟩ i)
      (CT755Cell43.leafHi ⟨114, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7595 (main, cell 43 pos 117): `deltaX > 0` on the leaf box. -/
theorem dxp_7595 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨117, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨117, by decide⟩ i)
      (CT755Cell43.leafHi ⟨117, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨117, by decide⟩ i)
      (CT755Cell43.leafHi ⟨117, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7597 (main, cell 43 pos 119): `deltaX > 0` on the leaf box. -/
theorem dxp_7597 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨119, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨119, by decide⟩ i)
      (CT755Cell43.leafHi ⟨119, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨119, by decide⟩ i)
      (CT755Cell43.leafHi ⟨119, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7600 (main, cell 43 pos 122): `deltaX > 0` on the leaf box. -/
theorem dxp_7600 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨122, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨122, by decide⟩ i)
      (CT755Cell43.leafHi ⟨122, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨122, by decide⟩ i)
      (CT755Cell43.leafHi ⟨122, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7602 (main, cell 43 pos 124): `deltaX > 0` on the leaf box. -/
theorem dxp_7602 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨124, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨124, by decide⟩ i)
      (CT755Cell43.leafHi ⟨124, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨124, by decide⟩ i)
      (CT755Cell43.leafHi ⟨124, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7605 (main, cell 43 pos 127): `deltaX > 0` on the leaf box. -/
theorem dxp_7605 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨127, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨127, by decide⟩ i)
      (CT755Cell43.leafHi ⟨127, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨127, by decide⟩ i)
      (CT755Cell43.leafHi ⟨127, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7607 (main, cell 43 pos 129): `deltaX > 0` on the leaf box. -/
theorem dxp_7607 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨129, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨129, by decide⟩ i)
      (CT755Cell43.leafHi ⟨129, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨129, by decide⟩ i)
      (CT755Cell43.leafHi ⟨129, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7609 (main, cell 43 pos 131): `deltaX > 0` on the leaf box. -/
theorem dxp_7609 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨131, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨131, by decide⟩ i)
      (CT755Cell43.leafHi ⟨131, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨131, by decide⟩ i)
      (CT755Cell43.leafHi ⟨131, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7610 (main, cell 43 pos 132): `deltaX > 0` on the leaf box. -/
theorem dxp_7610 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨132, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨132, by decide⟩ i)
      (CT755Cell43.leafHi ⟨132, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨132, by decide⟩ i)
      (CT755Cell43.leafHi ⟨132, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7611 (main, cell 43 pos 133): `deltaX > 0` on the leaf box. -/
theorem dxp_7611 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨133, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨133, by decide⟩ i)
      (CT755Cell43.leafHi ⟨133, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨133, by decide⟩ i)
      (CT755Cell43.leafHi ⟨133, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7612 (main, cell 43 pos 134): `deltaX > 0` on the leaf box. -/
theorem dxp_7612 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨134, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨134, by decide⟩ i)
      (CT755Cell43.leafHi ⟨134, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨134, by decide⟩ i)
      (CT755Cell43.leafHi ⟨134, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7614 (main, cell 43 pos 136): `deltaX > 0` on the leaf box. -/
theorem dxp_7614 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨136, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨136, by decide⟩ i)
      (CT755Cell43.leafHi ⟨136, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨136, by decide⟩ i)
      (CT755Cell43.leafHi ⟨136, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7616 (main, cell 43 pos 138): `deltaX > 0` on the leaf box. -/
theorem dxp_7616 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨138, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨138, by decide⟩ i)
      (CT755Cell43.leafHi ⟨138, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨138, by decide⟩ i)
      (CT755Cell43.leafHi ⟨138, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7619 (main, cell 43 pos 141): `deltaX > 0` on the leaf box. -/
theorem dxp_7619 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨141, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨141, by decide⟩ i)
      (CT755Cell43.leafHi ⟨141, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨141, by decide⟩ i)
      (CT755Cell43.leafHi ⟨141, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7621 (main, cell 43 pos 143): `deltaX > 0` on the leaf box. -/
theorem dxp_7621 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨143, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨143, by decide⟩ i)
      (CT755Cell43.leafHi ⟨143, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨143, by decide⟩ i)
      (CT755Cell43.leafHi ⟨143, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7624 (main, cell 43 pos 146): `deltaX > 0` on the leaf box. -/
theorem dxp_7624 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨146, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨146, by decide⟩ i)
      (CT755Cell43.leafHi ⟨146, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨146, by decide⟩ i)
      (CT755Cell43.leafHi ⟨146, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7626 (main, cell 43 pos 148): `deltaX > 0` on the leaf box. -/
theorem dxp_7626 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨148, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨148, by decide⟩ i)
      (CT755Cell43.leafHi ⟨148, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨148, by decide⟩ i)
      (CT755Cell43.leafHi ⟨148, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7629 (main, cell 43 pos 151): `deltaX > 0` on the leaf box. -/
theorem dxp_7629 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨151, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨151, by decide⟩ i)
      (CT755Cell43.leafHi ⟨151, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨151, by decide⟩ i)
      (CT755Cell43.leafHi ⟨151, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7630 (main, cell 43 pos 152): `deltaX > 0` on the leaf box. -/
theorem dxp_7630 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨152, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨152, by decide⟩ i)
      (CT755Cell43.leafHi ⟨152, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨152, by decide⟩ i)
      (CT755Cell43.leafHi ⟨152, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7632 (main, cell 43 pos 154): `deltaX > 0` on the leaf box. -/
theorem dxp_7632 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨154, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨154, by decide⟩ i)
      (CT755Cell43.leafHi ⟨154, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨154, by decide⟩ i)
      (CT755Cell43.leafHi ⟨154, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7633 (main, cell 43 pos 155): `deltaX > 0` on the leaf box. -/
theorem dxp_7633 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨155, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨155, by decide⟩ i)
      (CT755Cell43.leafHi ⟨155, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨155, by decide⟩ i)
      (CT755Cell43.leafHi ⟨155, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7636 (main, cell 43 pos 158): `deltaX > 0` on the leaf box. -/
theorem dxp_7636 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨158, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨158, by decide⟩ i)
      (CT755Cell43.leafHi ⟨158, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨158, by decide⟩ i)
      (CT755Cell43.leafHi ⟨158, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7638 (main, cell 43 pos 160): `deltaX > 0` on the leaf box. -/
theorem dxp_7638 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨160, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨160, by decide⟩ i)
      (CT755Cell43.leafHi ⟨160, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨160, by decide⟩ i)
      (CT755Cell43.leafHi ⟨160, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7641 (main, cell 43 pos 163): `deltaX > 0` on the leaf box. -/
theorem dxp_7641 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨163, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨163, by decide⟩ i)
      (CT755Cell43.leafHi ⟨163, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨163, by decide⟩ i)
      (CT755Cell43.leafHi ⟨163, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7643 (main, cell 43 pos 165): `deltaX > 0` on the leaf box. -/
theorem dxp_7643 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨165, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨165, by decide⟩ i)
      (CT755Cell43.leafHi ⟨165, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨165, by decide⟩ i)
      (CT755Cell43.leafHi ⟨165, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7645 (main, cell 43 pos 167): `deltaX > 0` on the leaf box. -/
theorem dxp_7645 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨167, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨167, by decide⟩ i)
      (CT755Cell43.leafHi ⟨167, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨167, by decide⟩ i)
      (CT755Cell43.leafHi ⟨167, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7646 (main, cell 43 pos 168): `deltaX > 0` on the leaf box. -/
theorem dxp_7646 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨168, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨168, by decide⟩ i)
      (CT755Cell43.leafHi ⟨168, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨168, by decide⟩ i)
      (CT755Cell43.leafHi ⟨168, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7647 (main, cell 43 pos 169): `deltaX > 0` on the leaf box. -/
theorem dxp_7647 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨169, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨169, by decide⟩ i)
      (CT755Cell43.leafHi ⟨169, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨169, by decide⟩ i)
      (CT755Cell43.leafHi ⟨169, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7648 (main, cell 43 pos 170): `deltaX > 0` on the leaf box. -/
theorem dxp_7648 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨170, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨170, by decide⟩ i)
      (CT755Cell43.leafHi ⟨170, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨170, by decide⟩ i)
      (CT755Cell43.leafHi ⟨170, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7649 (main, cell 43 pos 171): `deltaX > 0` on the leaf box. -/
theorem dxp_7649 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨171, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨171, by decide⟩ i)
      (CT755Cell43.leafHi ⟨171, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨171, by decide⟩ i)
      (CT755Cell43.leafHi ⟨171, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7650 (main, cell 43 pos 172): `deltaX > 0` on the leaf box. -/
theorem dxp_7650 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨172, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨172, by decide⟩ i)
      (CT755Cell43.leafHi ⟨172, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨172, by decide⟩ i)
      (CT755Cell43.leafHi ⟨172, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7651 (main, cell 43 pos 173): `deltaX > 0` on the leaf box. -/
theorem dxp_7651 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨173, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨173, by decide⟩ i)
      (CT755Cell43.leafHi ⟨173, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨173, by decide⟩ i)
      (CT755Cell43.leafHi ⟨173, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7653 (main, cell 43 pos 175): `deltaX > 0` on the leaf box. -/
theorem dxp_7653 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨175, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨175, by decide⟩ i)
      (CT755Cell43.leafHi ⟨175, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨175, by decide⟩ i)
      (CT755Cell43.leafHi ⟨175, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7654 (main, cell 43 pos 176): `deltaX > 0` on the leaf box. -/
theorem dxp_7654 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨176, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨176, by decide⟩ i)
      (CT755Cell43.leafHi ⟨176, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨176, by decide⟩ i)
      (CT755Cell43.leafHi ⟨176, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7656 (main, cell 43 pos 178): `deltaX > 0` on the leaf box. -/
theorem dxp_7656 (x : Fin 6 → ℝ)
    (hx : (CT755Cell43.leafB ⟨178, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell43.leafLo ⟨178, by decide⟩ i)
      (CT755Cell43.leafHi ⟨178, by decide⟩ i))
    (fun i => halfQ (CT755Cell43.leafLo ⟨178, by decide⟩ i)
      (CT755Cell43.leafHi ⟨178, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- The cell leaves as one dispatch. -/
theorem all_leaves (j : Fin 179) : ∀ x : Fin 6 → ℝ,
    (CT755Cell43.leafB j).mem x → SB755.P x := by
  intro x hx
  fin_cases j
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨0, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨0, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7478.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨1, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨1, by decide⟩ i)
        (hx i).1)
      (dxp_7479 x hx)
      (P2LmainB162.L7479.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨2, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨2, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7480.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨3, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨3, by decide⟩ i)
        (hx i).1)
      (dxp_7481 x hx)
      (P2LmainB162.L7481.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨4, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨4, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7482.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨5, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨5, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7483.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨6, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨6, by decide⟩ i)
        (hx i).1)
      (dxp_7484 x hx)
      (P2LmainB162.L7484.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨7, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨7, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7485.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨8, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨8, by decide⟩ i)
        (hx i).1)
      (dxp_7486 x hx)
      (P2LmainB162.L7486.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨9, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨9, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7487.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨10, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨10, by decide⟩ i)
        (hx i).1)
      (dxp_7488 x hx)
      (P2LmainB162.L7488.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨11, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨11, by decide⟩ i)
        (hx i).1)
      (dxp_7489 x hx)
      (P2LmainB162.L7489.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨12, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨12, by decide⟩ i)
        (hx i).1)
      (dxp_7490 x hx)
      (P2LmainB162.L7490.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨13, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨13, by decide⟩ i)
        (hx i).1)
      (dxp_7491 x hx)
      (P2LmainB162.L7491.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨14, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨14, by decide⟩ i)
        (hx i).1)
      (dxp_7492 x hx)
      (P2LmainB163.L7492.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨15, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨15, by decide⟩ i)
        (hx i).1)
      (dxp_7493 x hx)
      (P2LmainB163.L7493.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨16, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨16, by decide⟩ i)
        (hx i).1)
      (dxp_7494 x hx)
      (P2LmainB163.L7494.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨17, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨17, by decide⟩ i)
        (hx i).1)
      (dxp_7495 x hx)
      (P2LmainB163.L7495.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨18, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨18, by decide⟩ i)
        (hx i).1)
      (dxp_7496 x hx)
      (P2LmainB163.L7496.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨19, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨19, by decide⟩ i)
        (hx i).1)
      (dxp_7497 x hx)
      (P2LmainB163.L7497.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨20, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨20, by decide⟩ i)
        (hx i).1)
      (dxp_7498 x hx)
      (P2LmainB163.L7498.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨21, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨21, by decide⟩ i)
        (hx i).1)
      (dxp_7499 x hx)
      (P2LmainB163.L7499.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨22, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨22, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7500.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨23, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨23, by decide⟩ i)
        (hx i).1)
      (dxp_7501 x hx)
      (P2LmainB163.L7501.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨24, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨24, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7502.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨25, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨25, by decide⟩ i)
        (hx i).1)
      (dxp_7503 x hx)
      (P2LmainB163.L7503.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨26, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨26, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7504.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨27, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨27, by decide⟩ i)
        (hx i).1)
      (dxp_7505 x hx)
      (P2LmainB163.L7505.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨28, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨28, by decide⟩ i)
        (hx i).1)
      (dxp_7506 x hx)
      (P2LmainB163.L7506.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨29, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨29, by decide⟩ i)
        (hx i).1)
      (dxp_7507 x hx)
      (P2LmainB163.L7507.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨30, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨30, by decide⟩ i)
        (hx i).1)
      (dxp_7508 x hx)
      (P2LmainB163.L7508.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨31, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨31, by decide⟩ i)
        (hx i).1)
      (dxp_7509 x hx)
      (P2LmainB163.L7509.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨32, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨32, by decide⟩ i)
        (hx i).1)
      (dxp_7510 x hx)
      (P2LmainB163.L7510.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨33, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨33, by decide⟩ i)
        (hx i).1)
      (dxp_7511 x hx)
      (P2LmainB163.L7511.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨34, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨34, by decide⟩ i)
        (hx i).1)
      (dxp_7512 x hx)
      (P2LmainB163.L7512.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨35, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨35, by decide⟩ i)
        (hx i).1)
      (dxp_7513 x hx)
      (P2LmainB163.L7513.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨36, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨36, by decide⟩ i)
        (hx i).1)
      (dxp_7514 x hx)
      (P2LmainB163.L7514.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨37, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨37, by decide⟩ i)
        (hx i).1)
      (dxp_7515 x hx)
      (P2LmainB163.L7515.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨38, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨38, by decide⟩ i)
        (hx i).1)
      (dxp_7516 x hx)
      (P2LmainB163.L7516.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨39, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨39, by decide⟩ i)
        (hx i).1)
      (dxp_7517 x hx)
      (P2LmainB163.L7517.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨40, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨40, by decide⟩ i)
        (hx i).1)
      (dxp_7518 x hx)
      (P2LmainB163.L7518.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨41, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨41, by decide⟩ i)
        (hx i).1)
      (dxp_7519 x hx)
      (P2LmainB163.L7519.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨42, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨42, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7520.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨43, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨43, by decide⟩ i)
        (hx i).1)
      (dxp_7521 x hx)
      (P2LmainB164.L7521.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨44, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨44, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7522.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨45, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨45, by decide⟩ i)
        (hx i).1)
      (dxp_7523 x hx)
      (P2LmainB164.L7523.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨46, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨46, by decide⟩ i)
        (hx i).1)
      (dxp_7524 x hx)
      (P2LmainB164.L7524.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨47, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨47, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7525.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨48, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨48, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7526.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨49, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨49, by decide⟩ i)
        (hx i).1)
      (dxp_7527 x hx)
      (P2LmainB164.L7527.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨50, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨50, by decide⟩ i)
        (hx i).1)
      (dxp_7528 x hx)
      (P2LmainB164.L7528.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨51, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨51, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7529.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨52, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨52, by decide⟩ i)
        (hx i).1)
      (dxp_7530 x hx)
      (P2LmainB164.L7530.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨53, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨53, by decide⟩ i)
        (hx i).1)
      (dxp_7531 x hx)
      (P2LmainB164.L7531.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨54, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨54, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7532.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨55, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨55, by decide⟩ i)
        (hx i).1)
      (dxp_7533 x hx)
      (P2LmainB164.L7533.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨56, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨56, by decide⟩ i)
        (hx i).1)
      (dxp_7534 x hx)
      (P2LmainB164.L7534.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨57, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨57, by decide⟩ i)
        (hx i).1)
      (dxp_7535 x hx)
      (P2LmainB164.L7535.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨58, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨58, by decide⟩ i)
        (hx i).1)
      (dxp_7536 x hx)
      (P2LmainB164.L7536.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨59, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨59, by decide⟩ i)
        (hx i).1)
      (dxp_7537 x hx)
      (P2LmainB164.L7537.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨60, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨60, by decide⟩ i)
        (hx i).1)
      (dxp_7538 x hx)
      (P2LmainB164.L7538.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨61, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨61, by decide⟩ i)
        (hx i).1)
      (dxp_7539 x hx)
      (P2LmainB164.L7539.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨62, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨62, by decide⟩ i)
        (hx i).1)
      (dxp_7540 x hx)
      (P2LmainB164.L7540.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨63, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨63, by decide⟩ i)
        (hx i).1)
      (dxp_7541 x hx)
      (P2LmainB164.L7541.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨64, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨64, by decide⟩ i)
        (hx i).1)
      (dxp_7542 x hx)
      (P2LmainB164.L7542.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨65, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨65, by decide⟩ i)
        (hx i).1)
      (dxp_7543 x hx)
      (P2LmainB164.L7543.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨66, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨66, by decide⟩ i)
        (hx i).1)
      (dxp_7544 x hx)
      (P2LmainB164.L7544.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨67, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨67, by decide⟩ i)
        (hx i).1)
      (dxp_7545 x hx)
      (P2LmainB164.L7545.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨68, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨68, by decide⟩ i)
        (hx i).1)
      (dxp_7546 x hx)
      (P2LmainB164.L7546.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨69, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨69, by decide⟩ i)
        (hx i).1)
      (dxp_7547 x hx)
      (P2LmainB164.L7547.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨70, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨70, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7548.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨71, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨71, by decide⟩ i)
        (hx i).1)
      (dxp_7549 x hx)
      (P2LmainB164.L7549.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨72, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨72, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7550.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨73, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨73, by decide⟩ i)
        (hx i).1)
      (dxp_7551 x hx)
      (P2LmainB164.L7551.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨74, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨74, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7552.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨75, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨75, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7553.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨76, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨76, by decide⟩ i)
        (hx i).1)
      (dxp_7554 x hx)
      (P2LmainB164.L7554.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨77, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨77, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7555.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨78, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨78, by decide⟩ i)
        (hx i).1)
      (dxp_7556 x hx)
      (P2LmainB165.L7556.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨79, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨79, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7557.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨80, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨80, by decide⟩ i)
        (hx i).1)
      (dxp_7558 x hx)
      (P2LmainB165.L7558.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨81, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨81, by decide⟩ i)
        (hx i).1)
      (dxp_7559 x hx)
      (P2LmainB165.L7559.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨82, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨82, by decide⟩ i)
        (hx i).1)
      (dxp_7560 x hx)
      (P2LmainB165.L7560.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨83, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨83, by decide⟩ i)
        (hx i).1)
      (dxp_7561 x hx)
      (P2LmainB165.L7561.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨84, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨84, by decide⟩ i)
        (hx i).1)
      (dxp_7562 x hx)
      (P2LmainB165.L7562.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨85, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨85, by decide⟩ i)
        (hx i).1)
      (dxp_7563 x hx)
      (P2LmainB165.L7563.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨86, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨86, by decide⟩ i)
        (hx i).1)
      (dxp_7564 x hx)
      (P2LmainB165.L7564.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨87, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨87, by decide⟩ i)
        (hx i).1)
      (dxp_7565 x hx)
      (P2LmainB165.L7565.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨88, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨88, by decide⟩ i)
        (hx i).1)
      (dxp_7566 x hx)
      (P2LmainB165.L7566.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨89, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨89, by decide⟩ i)
        (hx i).1)
      (dxp_7567 x hx)
      (P2LmainB165.L7567.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨90, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨90, by decide⟩ i)
        (hx i).1)
      (dxp_7568 x hx)
      (P2LmainB165.L7568.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨91, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨91, by decide⟩ i)
        (hx i).1)
      (dxp_7569 x hx)
      (P2LmainB165.L7569.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨92, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨92, by decide⟩ i)
        (hx i).1)
      (dxp_7570 x hx)
      (P2LmainB165.L7570.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨93, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨93, by decide⟩ i)
        (hx i).1)
      (dxp_7571 x hx)
      (P2LmainB165.L7571.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨94, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨94, by decide⟩ i)
        (hx i).1)
      (dxp_7572 x hx)
      (P2LmainB165.L7572.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨95, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨95, by decide⟩ i)
        (hx i).1)
      (dxp_7573 x hx)
      (P2LmainB165.L7573.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨96, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨96, by decide⟩ i)
        (hx i).1)
      (dxp_7574 x hx)
      (P2LmainB165.L7574.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨97, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨97, by decide⟩ i)
        (hx i).1)
      (dxp_7575 x hx)
      (P2LmainB165.L7575.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨98, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨98, by decide⟩ i)
        (hx i).1)
      (dxp_7576 x hx)
      (P2LmainB165.L7576.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨99, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨99, by decide⟩ i)
        (hx i).1)
      (dxp_7577 x hx)
      (P2LmainB165.L7577.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨100, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨100, by decide⟩ i)
        (hx i).1)
      (dxp_7578 x hx)
      (P2LmainB165.L7578.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨101, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨101, by decide⟩ i)
        (hx i).1)
      (dxp_7579 x hx)
      (P2LmainB165.L7579.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨102, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨102, by decide⟩ i)
        (hx i).1)
      (dxp_7580 x hx)
      (P2LmainB165.L7580.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨103, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨103, by decide⟩ i)
        (hx i).1)
      (dxp_7581 x hx)
      (P2LmainB165.L7581.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨104, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨104, by decide⟩ i)
        (hx i).1)
      (dxp_7582 x hx)
      (P2LmainB166.L7582.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨105, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨105, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7583.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨106, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨106, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7584.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨107, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨107, by decide⟩ i)
        (hx i).1)
      (dxp_7585 x hx)
      (P2LmainB166.L7585.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨108, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨108, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7586.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨109, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨109, by decide⟩ i)
        (hx i).1)
      (dxp_7587 x hx)
      (P2LmainB166.L7587.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨110, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨110, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7588.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨111, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨111, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7589.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨112, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨112, by decide⟩ i)
        (hx i).1)
      (dxp_7590 x hx)
      (P2LmainB166.L7590.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨113, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨113, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7591.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨114, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨114, by decide⟩ i)
        (hx i).1)
      (dxp_7592 x hx)
      (P2LmainB166.L7592.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨115, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨115, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7593.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨116, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨116, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7594.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨117, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨117, by decide⟩ i)
        (hx i).1)
      (dxp_7595 x hx)
      (P2LmainB166.L7595.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨118, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨118, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7596.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨119, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨119, by decide⟩ i)
        (hx i).1)
      (dxp_7597 x hx)
      (P2LmainB166.L7597.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨120, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨120, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7598.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨121, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨121, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7599.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨122, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨122, by decide⟩ i)
        (hx i).1)
      (dxp_7600 x hx)
      (P2LmainB166.L7600.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨123, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨123, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7601.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨124, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨124, by decide⟩ i)
        (hx i).1)
      (dxp_7602 x hx)
      (P2LmainB166.L7602.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨125, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨125, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7603.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨126, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨126, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7604.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨127, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨127, by decide⟩ i)
        (hx i).1)
      (dxp_7605 x hx)
      (P2LmainB166.L7605.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨128, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨128, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7606.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨129, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨129, by decide⟩ i)
        (hx i).1)
      (dxp_7607 x hx)
      (P2LmainB166.L7607.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨130, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨130, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7608.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨131, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨131, by decide⟩ i)
        (hx i).1)
      (dxp_7609 x hx)
      (P2LmainB166.L7609.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨132, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨132, by decide⟩ i)
        (hx i).1)
      (dxp_7610 x hx)
      (P2LmainB166.L7610.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨133, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨133, by decide⟩ i)
        (hx i).1)
      (dxp_7611 x hx)
      (P2LmainB166.L7611.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨134, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨134, by decide⟩ i)
        (hx i).1)
      (dxp_7612 x hx)
      (P2LmainB166.L7612.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨135, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨135, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7613.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨136, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨136, by decide⟩ i)
        (hx i).1)
      (dxp_7614 x hx)
      (P2LmainB166.L7614.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨137, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨137, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7615.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨138, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨138, by decide⟩ i)
        (hx i).1)
      (dxp_7616 x hx)
      (P2LmainB166.L7616.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨139, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨139, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7617.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨140, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨140, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7618.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨141, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨141, by decide⟩ i)
        (hx i).1)
      (dxp_7619 x hx)
      (P2LmainB166.L7619.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨142, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨142, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B13.L7620.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨143, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨143, by decide⟩ i)
        (hx i).1)
      (dxp_7621 x hx)
      (P2LmainB166.L7621.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨144, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨144, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B13.L7622.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨145, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨145, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B13.L7623.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨146, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨146, by decide⟩ i)
        (hx i).1)
      (dxp_7624 x hx)
      (P2LmainB166.L7624.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨147, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨147, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B13.L7625.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨148, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨148, by decide⟩ i)
        (hx i).1)
      (dxp_7626 x hx)
      (P2LmainB166.L7626.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨149, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨149, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B13.L7627.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨150, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨150, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B13.L7628.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨151, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨151, by decide⟩ i)
        (hx i).1)
      (dxp_7629 x hx)
      (P2LmainB166.L7629.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨152, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨152, by decide⟩ i)
        (hx i).1)
      (dxp_7630 x hx)
      (P2LmainB166.L7630.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨153, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨153, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B13.L7631.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨154, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨154, by decide⟩ i)
        (hx i).1)
      (dxp_7632 x hx)
      (P2LmainB166.L7632.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨155, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨155, by decide⟩ i)
        (hx i).1)
      (dxp_7633 x hx)
      (P2LmainB166.L7633.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨156, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨156, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B13.L7634.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨157, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨157, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B13.L7635.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨158, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨158, by decide⟩ i)
        (hx i).1)
      (dxp_7636 x hx)
      (P2LmainB167.L7636.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨159, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨159, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B13.L7637.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨160, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨160, by decide⟩ i)
        (hx i).1)
      (dxp_7638 x hx)
      (P2LmainB167.L7638.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨161, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨161, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B13.L7639.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨162, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨162, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B13.L7640.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨163, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨163, by decide⟩ i)
        (hx i).1)
      (dxp_7641 x hx)
      (P2LmainB167.L7641.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨164, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨164, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B13.L7642.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨165, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨165, by decide⟩ i)
        (hx i).1)
      (dxp_7643 x hx)
      (P2LmainB167.L7643.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨166, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨166, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B13.L7644.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨167, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨167, by decide⟩ i)
        (hx i).1)
      (dxp_7645 x hx)
      (P2LmainB167.L7645.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨168, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨168, by decide⟩ i)
        (hx i).1)
      (dxp_7646 x hx)
      (P2LmainB167.L7646.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨169, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨169, by decide⟩ i)
        (hx i).1)
      (dxp_7647 x hx)
      (P2LmainB167.L7647.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨170, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨170, by decide⟩ i)
        (hx i).1)
      (dxp_7648 x hx)
      (P2LmainB167.L7648.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨171, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨171, by decide⟩ i)
        (hx i).1)
      (dxp_7649 x hx)
      (P2LmainB167.L7649.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨172, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨172, by decide⟩ i)
        (hx i).1)
      (dxp_7650 x hx)
      (P2LmainB167.L7650.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨173, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨173, by decide⟩ i)
        (hx i).1)
      (dxp_7651 x hx)
      (P2LmainB167.L7651.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨174, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨174, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B13.L7652.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨175, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨175, by decide⟩ i)
        (hx i).1)
      (dxp_7653 x hx)
      (P2LmainB167.L7653.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨176, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨176, by decide⟩ i)
        (hx i).1)
      (dxp_7654 x hx)
      (P2LmainB167.L7654.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨177, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨177, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B13.L7655.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell43.leafLo ⟨178, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨178, by decide⟩ i)
        (hx i).1)
      (dxp_7656 x hx)
      (P2LmainB167.L7656.target_pos x hx)

/-- **Cell cover**: the whole cell box satisfies the cover predicate. -/
theorem cell_cover (x : Fin 6 → ℝ) (hx : (SB755.cellBox 43).mem x) :
    SB755.P x :=
  CT755Cell43.coverTree_covers (fun j => all_leaves j) x hx

end

#print axioms cell_cover

end RT755Cell43
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
