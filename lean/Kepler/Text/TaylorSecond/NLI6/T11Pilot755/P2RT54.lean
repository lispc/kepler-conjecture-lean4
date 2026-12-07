/-
P2RT54 — lane `t11-222-land-w1` (2026-12-06).

Cell 54: 88 leaves (main:84, c126:4).
Per-leaf disjunct dispatch + the cell cover through `CT755Cell54.coverTree`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.DeltaXTaylor
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Disj
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc126B7
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB192
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB193
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB194
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB195

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot755
namespace RT755Cell54

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero toQ_lt toQ_dZero)

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section

/-- Every cell leaf box has a strictly positive lower corner. -/
theorem leafLo_pos (j : Fin 88) (i : Fin 6) :
    (0 : ℚ) < ((CT755Cell54.leafLo j i).toQ) := by
  have h : (dZero.lt (CT755Cell54.leafLo j i)) = true := by
    revert j i
    decide +kernel
  have h2 := (toQ_lt dZero (CT755Cell54.leafLo j i)).mp h
  rwa [toQ_dZero] at h2

/-- Leaf 8442 (main, cell 54 pos 0): `deltaX > 0` on the leaf box. -/
theorem dxp_8442 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨0, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨0, by decide⟩ i)
      (CT755Cell54.leafHi ⟨0, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨0, by decide⟩ i)
      (CT755Cell54.leafHi ⟨0, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8443 (main, cell 54 pos 1): `deltaX > 0` on the leaf box. -/
theorem dxp_8443 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨1, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨1, by decide⟩ i)
      (CT755Cell54.leafHi ⟨1, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨1, by decide⟩ i)
      (CT755Cell54.leafHi ⟨1, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8444 (main, cell 54 pos 2): `deltaX > 0` on the leaf box. -/
theorem dxp_8444 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨2, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨2, by decide⟩ i)
      (CT755Cell54.leafHi ⟨2, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨2, by decide⟩ i)
      (CT755Cell54.leafHi ⟨2, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8445 (main, cell 54 pos 3): `deltaX > 0` on the leaf box. -/
theorem dxp_8445 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨3, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨3, by decide⟩ i)
      (CT755Cell54.leafHi ⟨3, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨3, by decide⟩ i)
      (CT755Cell54.leafHi ⟨3, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8446 (main, cell 54 pos 4): `deltaX > 0` on the leaf box. -/
theorem dxp_8446 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨4, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨4, by decide⟩ i)
      (CT755Cell54.leafHi ⟨4, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨4, by decide⟩ i)
      (CT755Cell54.leafHi ⟨4, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8447 (main, cell 54 pos 5): `deltaX > 0` on the leaf box. -/
theorem dxp_8447 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨5, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨5, by decide⟩ i)
      (CT755Cell54.leafHi ⟨5, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨5, by decide⟩ i)
      (CT755Cell54.leafHi ⟨5, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8448 (main, cell 54 pos 6): `deltaX > 0` on the leaf box. -/
theorem dxp_8448 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨6, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨6, by decide⟩ i)
      (CT755Cell54.leafHi ⟨6, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨6, by decide⟩ i)
      (CT755Cell54.leafHi ⟨6, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8449 (main, cell 54 pos 7): `deltaX > 0` on the leaf box. -/
theorem dxp_8449 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨7, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨7, by decide⟩ i)
      (CT755Cell54.leafHi ⟨7, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨7, by decide⟩ i)
      (CT755Cell54.leafHi ⟨7, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8450 (main, cell 54 pos 8): `deltaX > 0` on the leaf box. -/
theorem dxp_8450 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨8, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨8, by decide⟩ i)
      (CT755Cell54.leafHi ⟨8, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨8, by decide⟩ i)
      (CT755Cell54.leafHi ⟨8, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8451 (main, cell 54 pos 9): `deltaX > 0` on the leaf box. -/
theorem dxp_8451 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨9, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨9, by decide⟩ i)
      (CT755Cell54.leafHi ⟨9, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨9, by decide⟩ i)
      (CT755Cell54.leafHi ⟨9, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8452 (main, cell 54 pos 10): `deltaX > 0` on the leaf box. -/
theorem dxp_8452 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨10, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨10, by decide⟩ i)
      (CT755Cell54.leafHi ⟨10, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨10, by decide⟩ i)
      (CT755Cell54.leafHi ⟨10, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8453 (main, cell 54 pos 11): `deltaX > 0` on the leaf box. -/
theorem dxp_8453 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨11, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨11, by decide⟩ i)
      (CT755Cell54.leafHi ⟨11, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨11, by decide⟩ i)
      (CT755Cell54.leafHi ⟨11, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8454 (main, cell 54 pos 12): `deltaX > 0` on the leaf box. -/
theorem dxp_8454 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨12, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨12, by decide⟩ i)
      (CT755Cell54.leafHi ⟨12, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨12, by decide⟩ i)
      (CT755Cell54.leafHi ⟨12, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8455 (main, cell 54 pos 13): `deltaX > 0` on the leaf box. -/
theorem dxp_8455 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨13, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨13, by decide⟩ i)
      (CT755Cell54.leafHi ⟨13, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨13, by decide⟩ i)
      (CT755Cell54.leafHi ⟨13, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8456 (main, cell 54 pos 14): `deltaX > 0` on the leaf box. -/
theorem dxp_8456 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨14, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨14, by decide⟩ i)
      (CT755Cell54.leafHi ⟨14, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨14, by decide⟩ i)
      (CT755Cell54.leafHi ⟨14, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8457 (main, cell 54 pos 15): `deltaX > 0` on the leaf box. -/
theorem dxp_8457 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨15, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨15, by decide⟩ i)
      (CT755Cell54.leafHi ⟨15, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨15, by decide⟩ i)
      (CT755Cell54.leafHi ⟨15, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8458 (main, cell 54 pos 16): `deltaX > 0` on the leaf box. -/
theorem dxp_8458 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨16, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨16, by decide⟩ i)
      (CT755Cell54.leafHi ⟨16, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨16, by decide⟩ i)
      (CT755Cell54.leafHi ⟨16, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8459 (main, cell 54 pos 17): `deltaX > 0` on the leaf box. -/
theorem dxp_8459 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨17, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨17, by decide⟩ i)
      (CT755Cell54.leafHi ⟨17, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨17, by decide⟩ i)
      (CT755Cell54.leafHi ⟨17, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8460 (main, cell 54 pos 18): `deltaX > 0` on the leaf box. -/
theorem dxp_8460 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨18, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨18, by decide⟩ i)
      (CT755Cell54.leafHi ⟨18, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨18, by decide⟩ i)
      (CT755Cell54.leafHi ⟨18, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8461 (main, cell 54 pos 19): `deltaX > 0` on the leaf box. -/
theorem dxp_8461 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨19, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨19, by decide⟩ i)
      (CT755Cell54.leafHi ⟨19, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨19, by decide⟩ i)
      (CT755Cell54.leafHi ⟨19, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8462 (main, cell 54 pos 20): `deltaX > 0` on the leaf box. -/
theorem dxp_8462 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨20, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨20, by decide⟩ i)
      (CT755Cell54.leafHi ⟨20, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨20, by decide⟩ i)
      (CT755Cell54.leafHi ⟨20, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8463 (main, cell 54 pos 21): `deltaX > 0` on the leaf box. -/
theorem dxp_8463 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨21, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨21, by decide⟩ i)
      (CT755Cell54.leafHi ⟨21, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨21, by decide⟩ i)
      (CT755Cell54.leafHi ⟨21, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8464 (main, cell 54 pos 22): `deltaX > 0` on the leaf box. -/
theorem dxp_8464 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨22, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨22, by decide⟩ i)
      (CT755Cell54.leafHi ⟨22, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨22, by decide⟩ i)
      (CT755Cell54.leafHi ⟨22, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8465 (main, cell 54 pos 23): `deltaX > 0` on the leaf box. -/
theorem dxp_8465 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨23, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨23, by decide⟩ i)
      (CT755Cell54.leafHi ⟨23, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨23, by decide⟩ i)
      (CT755Cell54.leafHi ⟨23, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8466 (main, cell 54 pos 24): `deltaX > 0` on the leaf box. -/
theorem dxp_8466 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨24, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨24, by decide⟩ i)
      (CT755Cell54.leafHi ⟨24, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨24, by decide⟩ i)
      (CT755Cell54.leafHi ⟨24, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8467 (main, cell 54 pos 25): `deltaX > 0` on the leaf box. -/
theorem dxp_8467 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨25, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨25, by decide⟩ i)
      (CT755Cell54.leafHi ⟨25, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨25, by decide⟩ i)
      (CT755Cell54.leafHi ⟨25, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8468 (main, cell 54 pos 26): `deltaX > 0` on the leaf box. -/
theorem dxp_8468 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨26, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨26, by decide⟩ i)
      (CT755Cell54.leafHi ⟨26, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨26, by decide⟩ i)
      (CT755Cell54.leafHi ⟨26, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8469 (main, cell 54 pos 27): `deltaX > 0` on the leaf box. -/
theorem dxp_8469 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨27, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨27, by decide⟩ i)
      (CT755Cell54.leafHi ⟨27, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨27, by decide⟩ i)
      (CT755Cell54.leafHi ⟨27, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8470 (main, cell 54 pos 28): `deltaX > 0` on the leaf box. -/
theorem dxp_8470 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨28, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨28, by decide⟩ i)
      (CT755Cell54.leafHi ⟨28, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨28, by decide⟩ i)
      (CT755Cell54.leafHi ⟨28, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8471 (main, cell 54 pos 29): `deltaX > 0` on the leaf box. -/
theorem dxp_8471 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨29, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨29, by decide⟩ i)
      (CT755Cell54.leafHi ⟨29, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨29, by decide⟩ i)
      (CT755Cell54.leafHi ⟨29, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8472 (main, cell 54 pos 30): `deltaX > 0` on the leaf box. -/
theorem dxp_8472 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨30, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨30, by decide⟩ i)
      (CT755Cell54.leafHi ⟨30, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨30, by decide⟩ i)
      (CT755Cell54.leafHi ⟨30, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8473 (main, cell 54 pos 31): `deltaX > 0` on the leaf box. -/
theorem dxp_8473 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨31, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨31, by decide⟩ i)
      (CT755Cell54.leafHi ⟨31, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨31, by decide⟩ i)
      (CT755Cell54.leafHi ⟨31, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8474 (main, cell 54 pos 32): `deltaX > 0` on the leaf box. -/
theorem dxp_8474 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨32, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨32, by decide⟩ i)
      (CT755Cell54.leafHi ⟨32, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨32, by decide⟩ i)
      (CT755Cell54.leafHi ⟨32, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8475 (main, cell 54 pos 33): `deltaX > 0` on the leaf box. -/
theorem dxp_8475 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨33, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨33, by decide⟩ i)
      (CT755Cell54.leafHi ⟨33, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨33, by decide⟩ i)
      (CT755Cell54.leafHi ⟨33, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8476 (main, cell 54 pos 34): `deltaX > 0` on the leaf box. -/
theorem dxp_8476 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨34, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨34, by decide⟩ i)
      (CT755Cell54.leafHi ⟨34, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨34, by decide⟩ i)
      (CT755Cell54.leafHi ⟨34, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8478 (main, cell 54 pos 36): `deltaX > 0` on the leaf box. -/
theorem dxp_8478 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨36, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨36, by decide⟩ i)
      (CT755Cell54.leafHi ⟨36, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨36, by decide⟩ i)
      (CT755Cell54.leafHi ⟨36, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8479 (main, cell 54 pos 37): `deltaX > 0` on the leaf box. -/
theorem dxp_8479 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨37, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨37, by decide⟩ i)
      (CT755Cell54.leafHi ⟨37, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨37, by decide⟩ i)
      (CT755Cell54.leafHi ⟨37, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8480 (main, cell 54 pos 38): `deltaX > 0` on the leaf box. -/
theorem dxp_8480 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨38, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨38, by decide⟩ i)
      (CT755Cell54.leafHi ⟨38, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨38, by decide⟩ i)
      (CT755Cell54.leafHi ⟨38, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8481 (main, cell 54 pos 39): `deltaX > 0` on the leaf box. -/
theorem dxp_8481 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨39, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨39, by decide⟩ i)
      (CT755Cell54.leafHi ⟨39, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨39, by decide⟩ i)
      (CT755Cell54.leafHi ⟨39, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8482 (main, cell 54 pos 40): `deltaX > 0` on the leaf box. -/
theorem dxp_8482 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨40, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨40, by decide⟩ i)
      (CT755Cell54.leafHi ⟨40, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨40, by decide⟩ i)
      (CT755Cell54.leafHi ⟨40, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8484 (main, cell 54 pos 42): `deltaX > 0` on the leaf box. -/
theorem dxp_8484 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨42, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨42, by decide⟩ i)
      (CT755Cell54.leafHi ⟨42, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨42, by decide⟩ i)
      (CT755Cell54.leafHi ⟨42, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8485 (main, cell 54 pos 43): `deltaX > 0` on the leaf box. -/
theorem dxp_8485 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨43, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨43, by decide⟩ i)
      (CT755Cell54.leafHi ⟨43, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨43, by decide⟩ i)
      (CT755Cell54.leafHi ⟨43, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8486 (main, cell 54 pos 44): `deltaX > 0` on the leaf box. -/
theorem dxp_8486 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨44, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨44, by decide⟩ i)
      (CT755Cell54.leafHi ⟨44, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨44, by decide⟩ i)
      (CT755Cell54.leafHi ⟨44, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8487 (main, cell 54 pos 45): `deltaX > 0` on the leaf box. -/
theorem dxp_8487 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨45, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨45, by decide⟩ i)
      (CT755Cell54.leafHi ⟨45, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨45, by decide⟩ i)
      (CT755Cell54.leafHi ⟨45, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8488 (main, cell 54 pos 46): `deltaX > 0` on the leaf box. -/
theorem dxp_8488 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨46, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨46, by decide⟩ i)
      (CT755Cell54.leafHi ⟨46, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨46, by decide⟩ i)
      (CT755Cell54.leafHi ⟨46, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8490 (main, cell 54 pos 48): `deltaX > 0` on the leaf box. -/
theorem dxp_8490 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨48, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨48, by decide⟩ i)
      (CT755Cell54.leafHi ⟨48, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨48, by decide⟩ i)
      (CT755Cell54.leafHi ⟨48, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8491 (main, cell 54 pos 49): `deltaX > 0` on the leaf box. -/
theorem dxp_8491 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨49, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨49, by decide⟩ i)
      (CT755Cell54.leafHi ⟨49, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨49, by decide⟩ i)
      (CT755Cell54.leafHi ⟨49, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8492 (main, cell 54 pos 50): `deltaX > 0` on the leaf box. -/
theorem dxp_8492 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨50, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨50, by decide⟩ i)
      (CT755Cell54.leafHi ⟨50, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨50, by decide⟩ i)
      (CT755Cell54.leafHi ⟨50, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8493 (main, cell 54 pos 51): `deltaX > 0` on the leaf box. -/
theorem dxp_8493 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨51, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨51, by decide⟩ i)
      (CT755Cell54.leafHi ⟨51, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨51, by decide⟩ i)
      (CT755Cell54.leafHi ⟨51, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8494 (main, cell 54 pos 52): `deltaX > 0` on the leaf box. -/
theorem dxp_8494 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨52, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨52, by decide⟩ i)
      (CT755Cell54.leafHi ⟨52, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨52, by decide⟩ i)
      (CT755Cell54.leafHi ⟨52, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8496 (main, cell 54 pos 54): `deltaX > 0` on the leaf box. -/
theorem dxp_8496 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨54, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨54, by decide⟩ i)
      (CT755Cell54.leafHi ⟨54, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨54, by decide⟩ i)
      (CT755Cell54.leafHi ⟨54, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8497 (main, cell 54 pos 55): `deltaX > 0` on the leaf box. -/
theorem dxp_8497 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨55, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨55, by decide⟩ i)
      (CT755Cell54.leafHi ⟨55, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨55, by decide⟩ i)
      (CT755Cell54.leafHi ⟨55, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8498 (main, cell 54 pos 56): `deltaX > 0` on the leaf box. -/
theorem dxp_8498 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨56, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨56, by decide⟩ i)
      (CT755Cell54.leafHi ⟨56, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨56, by decide⟩ i)
      (CT755Cell54.leafHi ⟨56, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8499 (main, cell 54 pos 57): `deltaX > 0` on the leaf box. -/
theorem dxp_8499 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨57, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨57, by decide⟩ i)
      (CT755Cell54.leafHi ⟨57, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨57, by decide⟩ i)
      (CT755Cell54.leafHi ⟨57, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8500 (main, cell 54 pos 58): `deltaX > 0` on the leaf box. -/
theorem dxp_8500 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨58, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨58, by decide⟩ i)
      (CT755Cell54.leafHi ⟨58, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨58, by decide⟩ i)
      (CT755Cell54.leafHi ⟨58, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8501 (main, cell 54 pos 59): `deltaX > 0` on the leaf box. -/
theorem dxp_8501 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨59, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨59, by decide⟩ i)
      (CT755Cell54.leafHi ⟨59, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨59, by decide⟩ i)
      (CT755Cell54.leafHi ⟨59, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8502 (main, cell 54 pos 60): `deltaX > 0` on the leaf box. -/
theorem dxp_8502 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨60, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨60, by decide⟩ i)
      (CT755Cell54.leafHi ⟨60, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨60, by decide⟩ i)
      (CT755Cell54.leafHi ⟨60, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8503 (main, cell 54 pos 61): `deltaX > 0` on the leaf box. -/
theorem dxp_8503 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨61, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨61, by decide⟩ i)
      (CT755Cell54.leafHi ⟨61, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨61, by decide⟩ i)
      (CT755Cell54.leafHi ⟨61, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8504 (main, cell 54 pos 62): `deltaX > 0` on the leaf box. -/
theorem dxp_8504 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨62, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨62, by decide⟩ i)
      (CT755Cell54.leafHi ⟨62, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨62, by decide⟩ i)
      (CT755Cell54.leafHi ⟨62, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8505 (main, cell 54 pos 63): `deltaX > 0` on the leaf box. -/
theorem dxp_8505 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨63, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨63, by decide⟩ i)
      (CT755Cell54.leafHi ⟨63, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨63, by decide⟩ i)
      (CT755Cell54.leafHi ⟨63, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8506 (main, cell 54 pos 64): `deltaX > 0` on the leaf box. -/
theorem dxp_8506 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨64, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨64, by decide⟩ i)
      (CT755Cell54.leafHi ⟨64, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨64, by decide⟩ i)
      (CT755Cell54.leafHi ⟨64, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8507 (main, cell 54 pos 65): `deltaX > 0` on the leaf box. -/
theorem dxp_8507 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨65, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨65, by decide⟩ i)
      (CT755Cell54.leafHi ⟨65, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨65, by decide⟩ i)
      (CT755Cell54.leafHi ⟨65, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8508 (main, cell 54 pos 66): `deltaX > 0` on the leaf box. -/
theorem dxp_8508 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨66, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨66, by decide⟩ i)
      (CT755Cell54.leafHi ⟨66, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨66, by decide⟩ i)
      (CT755Cell54.leafHi ⟨66, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8509 (main, cell 54 pos 67): `deltaX > 0` on the leaf box. -/
theorem dxp_8509 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨67, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨67, by decide⟩ i)
      (CT755Cell54.leafHi ⟨67, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨67, by decide⟩ i)
      (CT755Cell54.leafHi ⟨67, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8510 (main, cell 54 pos 68): `deltaX > 0` on the leaf box. -/
theorem dxp_8510 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨68, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨68, by decide⟩ i)
      (CT755Cell54.leafHi ⟨68, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨68, by decide⟩ i)
      (CT755Cell54.leafHi ⟨68, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8511 (main, cell 54 pos 69): `deltaX > 0` on the leaf box. -/
theorem dxp_8511 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨69, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨69, by decide⟩ i)
      (CT755Cell54.leafHi ⟨69, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨69, by decide⟩ i)
      (CT755Cell54.leafHi ⟨69, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8512 (main, cell 54 pos 70): `deltaX > 0` on the leaf box. -/
theorem dxp_8512 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨70, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨70, by decide⟩ i)
      (CT755Cell54.leafHi ⟨70, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨70, by decide⟩ i)
      (CT755Cell54.leafHi ⟨70, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8513 (main, cell 54 pos 71): `deltaX > 0` on the leaf box. -/
theorem dxp_8513 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨71, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨71, by decide⟩ i)
      (CT755Cell54.leafHi ⟨71, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨71, by decide⟩ i)
      (CT755Cell54.leafHi ⟨71, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8514 (main, cell 54 pos 72): `deltaX > 0` on the leaf box. -/
theorem dxp_8514 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨72, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨72, by decide⟩ i)
      (CT755Cell54.leafHi ⟨72, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨72, by decide⟩ i)
      (CT755Cell54.leafHi ⟨72, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8515 (main, cell 54 pos 73): `deltaX > 0` on the leaf box. -/
theorem dxp_8515 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨73, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨73, by decide⟩ i)
      (CT755Cell54.leafHi ⟨73, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨73, by decide⟩ i)
      (CT755Cell54.leafHi ⟨73, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8516 (main, cell 54 pos 74): `deltaX > 0` on the leaf box. -/
theorem dxp_8516 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨74, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨74, by decide⟩ i)
      (CT755Cell54.leafHi ⟨74, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨74, by decide⟩ i)
      (CT755Cell54.leafHi ⟨74, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8517 (main, cell 54 pos 75): `deltaX > 0` on the leaf box. -/
theorem dxp_8517 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨75, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨75, by decide⟩ i)
      (CT755Cell54.leafHi ⟨75, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨75, by decide⟩ i)
      (CT755Cell54.leafHi ⟨75, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8518 (main, cell 54 pos 76): `deltaX > 0` on the leaf box. -/
theorem dxp_8518 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨76, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨76, by decide⟩ i)
      (CT755Cell54.leafHi ⟨76, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨76, by decide⟩ i)
      (CT755Cell54.leafHi ⟨76, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8519 (main, cell 54 pos 77): `deltaX > 0` on the leaf box. -/
theorem dxp_8519 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨77, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨77, by decide⟩ i)
      (CT755Cell54.leafHi ⟨77, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨77, by decide⟩ i)
      (CT755Cell54.leafHi ⟨77, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8520 (main, cell 54 pos 78): `deltaX > 0` on the leaf box. -/
theorem dxp_8520 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨78, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨78, by decide⟩ i)
      (CT755Cell54.leafHi ⟨78, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨78, by decide⟩ i)
      (CT755Cell54.leafHi ⟨78, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8521 (main, cell 54 pos 79): `deltaX > 0` on the leaf box. -/
theorem dxp_8521 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨79, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨79, by decide⟩ i)
      (CT755Cell54.leafHi ⟨79, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨79, by decide⟩ i)
      (CT755Cell54.leafHi ⟨79, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8522 (main, cell 54 pos 80): `deltaX > 0` on the leaf box. -/
theorem dxp_8522 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨80, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨80, by decide⟩ i)
      (CT755Cell54.leafHi ⟨80, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨80, by decide⟩ i)
      (CT755Cell54.leafHi ⟨80, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8523 (main, cell 54 pos 81): `deltaX > 0` on the leaf box. -/
theorem dxp_8523 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨81, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨81, by decide⟩ i)
      (CT755Cell54.leafHi ⟨81, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨81, by decide⟩ i)
      (CT755Cell54.leafHi ⟨81, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8524 (main, cell 54 pos 82): `deltaX > 0` on the leaf box. -/
theorem dxp_8524 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨82, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨82, by decide⟩ i)
      (CT755Cell54.leafHi ⟨82, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨82, by decide⟩ i)
      (CT755Cell54.leafHi ⟨82, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8525 (main, cell 54 pos 83): `deltaX > 0` on the leaf box. -/
theorem dxp_8525 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨83, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨83, by decide⟩ i)
      (CT755Cell54.leafHi ⟨83, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨83, by decide⟩ i)
      (CT755Cell54.leafHi ⟨83, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8526 (main, cell 54 pos 84): `deltaX > 0` on the leaf box. -/
theorem dxp_8526 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨84, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨84, by decide⟩ i)
      (CT755Cell54.leafHi ⟨84, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨84, by decide⟩ i)
      (CT755Cell54.leafHi ⟨84, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8527 (main, cell 54 pos 85): `deltaX > 0` on the leaf box. -/
theorem dxp_8527 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨85, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨85, by decide⟩ i)
      (CT755Cell54.leafHi ⟨85, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨85, by decide⟩ i)
      (CT755Cell54.leafHi ⟨85, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8528 (main, cell 54 pos 86): `deltaX > 0` on the leaf box. -/
theorem dxp_8528 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨86, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨86, by decide⟩ i)
      (CT755Cell54.leafHi ⟨86, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨86, by decide⟩ i)
      (CT755Cell54.leafHi ⟨86, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8529 (main, cell 54 pos 87): `deltaX > 0` on the leaf box. -/
theorem dxp_8529 (x : Fin 6 → ℝ)
    (hx : (CT755Cell54.leafB ⟨87, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell54.leafLo ⟨87, by decide⟩ i)
      (CT755Cell54.leafHi ⟨87, by decide⟩ i))
    (fun i => halfQ (CT755Cell54.leafLo ⟨87, by decide⟩ i)
      (CT755Cell54.leafHi ⟨87, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- The cell leaves as one dispatch. -/
theorem all_leaves (j : Fin 88) : ∀ x : Fin 6 → ℝ,
    (CT755Cell54.leafB j).mem x → SB755.P x := by
  intro x hx
  fin_cases j
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨0, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨0, by decide⟩ i)
        (hx i).1)
      (dxp_8442 x hx)
      (P2LmainB192.L8442.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨1, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨1, by decide⟩ i)
        (hx i).1)
      (dxp_8443 x hx)
      (P2LmainB192.L8443.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨2, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨2, by decide⟩ i)
        (hx i).1)
      (dxp_8444 x hx)
      (P2LmainB192.L8444.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨3, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨3, by decide⟩ i)
        (hx i).1)
      (dxp_8445 x hx)
      (P2LmainB192.L8445.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨4, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨4, by decide⟩ i)
        (hx i).1)
      (dxp_8446 x hx)
      (P2LmainB192.L8446.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨5, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨5, by decide⟩ i)
        (hx i).1)
      (dxp_8447 x hx)
      (P2LmainB192.L8447.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨6, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨6, by decide⟩ i)
        (hx i).1)
      (dxp_8448 x hx)
      (P2LmainB192.L8448.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨7, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨7, by decide⟩ i)
        (hx i).1)
      (dxp_8449 x hx)
      (P2LmainB192.L8449.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨8, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨8, by decide⟩ i)
        (hx i).1)
      (dxp_8450 x hx)
      (P2LmainB192.L8450.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨9, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨9, by decide⟩ i)
        (hx i).1)
      (dxp_8451 x hx)
      (P2LmainB192.L8451.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨10, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨10, by decide⟩ i)
        (hx i).1)
      (dxp_8452 x hx)
      (P2LmainB192.L8452.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨11, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨11, by decide⟩ i)
        (hx i).1)
      (dxp_8453 x hx)
      (P2LmainB192.L8453.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨12, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨12, by decide⟩ i)
        (hx i).1)
      (dxp_8454 x hx)
      (P2LmainB193.L8454.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨13, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨13, by decide⟩ i)
        (hx i).1)
      (dxp_8455 x hx)
      (P2LmainB193.L8455.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨14, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨14, by decide⟩ i)
        (hx i).1)
      (dxp_8456 x hx)
      (P2LmainB193.L8456.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨15, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨15, by decide⟩ i)
        (hx i).1)
      (dxp_8457 x hx)
      (P2LmainB193.L8457.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨16, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨16, by decide⟩ i)
        (hx i).1)
      (dxp_8458 x hx)
      (P2LmainB193.L8458.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨17, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨17, by decide⟩ i)
        (hx i).1)
      (dxp_8459 x hx)
      (P2LmainB193.L8459.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨18, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨18, by decide⟩ i)
        (hx i).1)
      (dxp_8460 x hx)
      (P2LmainB193.L8460.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨19, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨19, by decide⟩ i)
        (hx i).1)
      (dxp_8461 x hx)
      (P2LmainB193.L8461.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨20, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨20, by decide⟩ i)
        (hx i).1)
      (dxp_8462 x hx)
      (P2LmainB193.L8462.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨21, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨21, by decide⟩ i)
        (hx i).1)
      (dxp_8463 x hx)
      (P2LmainB193.L8463.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨22, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨22, by decide⟩ i)
        (hx i).1)
      (dxp_8464 x hx)
      (P2LmainB193.L8464.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨23, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨23, by decide⟩ i)
        (hx i).1)
      (dxp_8465 x hx)
      (P2LmainB193.L8465.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨24, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨24, by decide⟩ i)
        (hx i).1)
      (dxp_8466 x hx)
      (P2LmainB193.L8466.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨25, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨25, by decide⟩ i)
        (hx i).1)
      (dxp_8467 x hx)
      (P2LmainB193.L8467.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨26, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨26, by decide⟩ i)
        (hx i).1)
      (dxp_8468 x hx)
      (P2LmainB193.L8468.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨27, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨27, by decide⟩ i)
        (hx i).1)
      (dxp_8469 x hx)
      (P2LmainB193.L8469.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨28, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨28, by decide⟩ i)
        (hx i).1)
      (dxp_8470 x hx)
      (P2LmainB193.L8470.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨29, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨29, by decide⟩ i)
        (hx i).1)
      (dxp_8471 x hx)
      (P2LmainB193.L8471.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨30, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨30, by decide⟩ i)
        (hx i).1)
      (dxp_8472 x hx)
      (P2LmainB193.L8472.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨31, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨31, by decide⟩ i)
        (hx i).1)
      (dxp_8473 x hx)
      (P2LmainB193.L8473.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨32, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨32, by decide⟩ i)
        (hx i).1)
      (dxp_8474 x hx)
      (P2LmainB193.L8474.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨33, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨33, by decide⟩ i)
        (hx i).1)
      (dxp_8475 x hx)
      (P2LmainB193.L8475.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨34, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨34, by decide⟩ i)
        (hx i).1)
      (dxp_8476 x hx)
      (P2LmainB193.L8476.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨35, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨35, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B7.L8477.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨36, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨36, by decide⟩ i)
        (hx i).1)
      (dxp_8478 x hx)
      (P2LmainB193.L8478.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨37, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨37, by decide⟩ i)
        (hx i).1)
      (dxp_8479 x hx)
      (P2LmainB193.L8479.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨38, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨38, by decide⟩ i)
        (hx i).1)
      (dxp_8480 x hx)
      (P2LmainB194.L8480.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨39, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨39, by decide⟩ i)
        (hx i).1)
      (dxp_8481 x hx)
      (P2LmainB194.L8481.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨40, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨40, by decide⟩ i)
        (hx i).1)
      (dxp_8482 x hx)
      (P2LmainB194.L8482.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨41, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨41, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B7.L8483.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨42, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨42, by decide⟩ i)
        (hx i).1)
      (dxp_8484 x hx)
      (P2LmainB194.L8484.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨43, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨43, by decide⟩ i)
        (hx i).1)
      (dxp_8485 x hx)
      (P2LmainB194.L8485.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨44, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨44, by decide⟩ i)
        (hx i).1)
      (dxp_8486 x hx)
      (P2LmainB194.L8486.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨45, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨45, by decide⟩ i)
        (hx i).1)
      (dxp_8487 x hx)
      (P2LmainB194.L8487.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨46, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨46, by decide⟩ i)
        (hx i).1)
      (dxp_8488 x hx)
      (P2LmainB194.L8488.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨47, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨47, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B7.L8489.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨48, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨48, by decide⟩ i)
        (hx i).1)
      (dxp_8490 x hx)
      (P2LmainB194.L8490.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨49, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨49, by decide⟩ i)
        (hx i).1)
      (dxp_8491 x hx)
      (P2LmainB194.L8491.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨50, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨50, by decide⟩ i)
        (hx i).1)
      (dxp_8492 x hx)
      (P2LmainB194.L8492.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨51, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨51, by decide⟩ i)
        (hx i).1)
      (dxp_8493 x hx)
      (P2LmainB194.L8493.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨52, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨52, by decide⟩ i)
        (hx i).1)
      (dxp_8494 x hx)
      (P2LmainB194.L8494.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨53, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨53, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B7.L8495.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨54, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨54, by decide⟩ i)
        (hx i).1)
      (dxp_8496 x hx)
      (P2LmainB194.L8496.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨55, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨55, by decide⟩ i)
        (hx i).1)
      (dxp_8497 x hx)
      (P2LmainB194.L8497.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨56, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨56, by decide⟩ i)
        (hx i).1)
      (dxp_8498 x hx)
      (P2LmainB194.L8498.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨57, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨57, by decide⟩ i)
        (hx i).1)
      (dxp_8499 x hx)
      (P2LmainB194.L8499.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨58, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨58, by decide⟩ i)
        (hx i).1)
      (dxp_8500 x hx)
      (P2LmainB194.L8500.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨59, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨59, by decide⟩ i)
        (hx i).1)
      (dxp_8501 x hx)
      (P2LmainB194.L8501.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨60, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨60, by decide⟩ i)
        (hx i).1)
      (dxp_8502 x hx)
      (P2LmainB194.L8502.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨61, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨61, by decide⟩ i)
        (hx i).1)
      (dxp_8503 x hx)
      (P2LmainB194.L8503.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨62, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨62, by decide⟩ i)
        (hx i).1)
      (dxp_8504 x hx)
      (P2LmainB194.L8504.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨63, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨63, by decide⟩ i)
        (hx i).1)
      (dxp_8505 x hx)
      (P2LmainB194.L8505.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨64, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨64, by decide⟩ i)
        (hx i).1)
      (dxp_8506 x hx)
      (P2LmainB194.L8506.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨65, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨65, by decide⟩ i)
        (hx i).1)
      (dxp_8507 x hx)
      (P2LmainB194.L8507.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨66, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨66, by decide⟩ i)
        (hx i).1)
      (dxp_8508 x hx)
      (P2LmainB195.L8508.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨67, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨67, by decide⟩ i)
        (hx i).1)
      (dxp_8509 x hx)
      (P2LmainB195.L8509.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨68, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨68, by decide⟩ i)
        (hx i).1)
      (dxp_8510 x hx)
      (P2LmainB195.L8510.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨69, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨69, by decide⟩ i)
        (hx i).1)
      (dxp_8511 x hx)
      (P2LmainB195.L8511.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨70, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨70, by decide⟩ i)
        (hx i).1)
      (dxp_8512 x hx)
      (P2LmainB195.L8512.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨71, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨71, by decide⟩ i)
        (hx i).1)
      (dxp_8513 x hx)
      (P2LmainB195.L8513.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨72, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨72, by decide⟩ i)
        (hx i).1)
      (dxp_8514 x hx)
      (P2LmainB195.L8514.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨73, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨73, by decide⟩ i)
        (hx i).1)
      (dxp_8515 x hx)
      (P2LmainB195.L8515.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨74, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨74, by decide⟩ i)
        (hx i).1)
      (dxp_8516 x hx)
      (P2LmainB195.L8516.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨75, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨75, by decide⟩ i)
        (hx i).1)
      (dxp_8517 x hx)
      (P2LmainB195.L8517.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨76, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨76, by decide⟩ i)
        (hx i).1)
      (dxp_8518 x hx)
      (P2LmainB195.L8518.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨77, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨77, by decide⟩ i)
        (hx i).1)
      (dxp_8519 x hx)
      (P2LmainB195.L8519.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨78, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨78, by decide⟩ i)
        (hx i).1)
      (dxp_8520 x hx)
      (P2LmainB195.L8520.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨79, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨79, by decide⟩ i)
        (hx i).1)
      (dxp_8521 x hx)
      (P2LmainB195.L8521.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨80, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨80, by decide⟩ i)
        (hx i).1)
      (dxp_8522 x hx)
      (P2LmainB195.L8522.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨81, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨81, by decide⟩ i)
        (hx i).1)
      (dxp_8523 x hx)
      (P2LmainB195.L8523.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨82, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨82, by decide⟩ i)
        (hx i).1)
      (dxp_8524 x hx)
      (P2LmainB195.L8524.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨83, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨83, by decide⟩ i)
        (hx i).1)
      (dxp_8525 x hx)
      (P2LmainB195.L8525.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨84, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨84, by decide⟩ i)
        (hx i).1)
      (dxp_8526 x hx)
      (P2LmainB195.L8526.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨85, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨85, by decide⟩ i)
        (hx i).1)
      (dxp_8527 x hx)
      (P2LmainB195.L8527.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨86, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨86, by decide⟩ i)
        (hx i).1)
      (dxp_8528 x hx)
      (P2LmainB195.L8528.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell54.leafLo ⟨87, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨87, by decide⟩ i)
        (hx i).1)
      (dxp_8529 x hx)
      (P2LmainB195.L8529.target_pos x hx)

/-- **Cell cover**: the whole cell box satisfies the cover predicate. -/
theorem cell_cover (x : Fin 6 → ℝ) (hx : (SB755.cellBox 54).mem x) :
    SB755.P x :=
  CT755Cell54.coverTree_covers (fun j => all_leaves j) x hx

end

#print axioms cell_cover

end RT755Cell54
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
