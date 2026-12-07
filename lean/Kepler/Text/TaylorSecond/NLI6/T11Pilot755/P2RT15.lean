/-
P2RT15 — lane `t11-222-land-w1` (2026-12-06).

Cell 15: 151 leaves (main:110, c135:41).
Per-leaf disjunct dispatch + the cell cover through `CT755Cell15.coverTree`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.DeltaXTaylor
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Disj
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc135B7
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc135B8
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB43
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB44
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB45
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB46
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB47

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot755
namespace RT755Cell15

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero toQ_lt toQ_dZero)

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section

/-- Every cell leaf box has a strictly positive lower corner. -/
theorem leafLo_pos (j : Fin 151) (i : Fin 6) :
    (0 : ℚ) < ((CT755Cell15.leafLo j i).toQ) := by
  have h : (dZero.lt (CT755Cell15.leafLo j i)) = true := by
    revert j i
    decide +kernel
  have h2 := (toQ_lt dZero (CT755Cell15.leafLo j i)).mp h
  rwa [toQ_dZero] at h2

/-- Leaf 2555 (main, cell 15 pos 1): `deltaX > 0` on the leaf box. -/
theorem dxp_2555 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨1, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨1, by decide⟩ i)
      (CT755Cell15.leafHi ⟨1, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨1, by decide⟩ i)
      (CT755Cell15.leafHi ⟨1, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2556 (main, cell 15 pos 2): `deltaX > 0` on the leaf box. -/
theorem dxp_2556 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨2, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨2, by decide⟩ i)
      (CT755Cell15.leafHi ⟨2, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨2, by decide⟩ i)
      (CT755Cell15.leafHi ⟨2, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2558 (main, cell 15 pos 4): `deltaX > 0` on the leaf box. -/
theorem dxp_2558 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨4, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨4, by decide⟩ i)
      (CT755Cell15.leafHi ⟨4, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨4, by decide⟩ i)
      (CT755Cell15.leafHi ⟨4, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2559 (main, cell 15 pos 5): `deltaX > 0` on the leaf box. -/
theorem dxp_2559 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨5, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨5, by decide⟩ i)
      (CT755Cell15.leafHi ⟨5, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨5, by decide⟩ i)
      (CT755Cell15.leafHi ⟨5, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2562 (main, cell 15 pos 8): `deltaX > 0` on the leaf box. -/
theorem dxp_2562 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨8, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨8, by decide⟩ i)
      (CT755Cell15.leafHi ⟨8, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨8, by decide⟩ i)
      (CT755Cell15.leafHi ⟨8, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2565 (main, cell 15 pos 11): `deltaX > 0` on the leaf box. -/
theorem dxp_2565 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨11, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨11, by decide⟩ i)
      (CT755Cell15.leafHi ⟨11, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨11, by decide⟩ i)
      (CT755Cell15.leafHi ⟨11, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2567 (main, cell 15 pos 13): `deltaX > 0` on the leaf box. -/
theorem dxp_2567 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨13, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨13, by decide⟩ i)
      (CT755Cell15.leafHi ⟨13, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨13, by decide⟩ i)
      (CT755Cell15.leafHi ⟨13, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2568 (main, cell 15 pos 14): `deltaX > 0` on the leaf box. -/
theorem dxp_2568 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨14, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨14, by decide⟩ i)
      (CT755Cell15.leafHi ⟨14, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨14, by decide⟩ i)
      (CT755Cell15.leafHi ⟨14, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2569 (main, cell 15 pos 15): `deltaX > 0` on the leaf box. -/
theorem dxp_2569 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨15, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨15, by decide⟩ i)
      (CT755Cell15.leafHi ⟨15, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨15, by decide⟩ i)
      (CT755Cell15.leafHi ⟨15, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2571 (main, cell 15 pos 17): `deltaX > 0` on the leaf box. -/
theorem dxp_2571 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨17, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨17, by decide⟩ i)
      (CT755Cell15.leafHi ⟨17, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨17, by decide⟩ i)
      (CT755Cell15.leafHi ⟨17, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2572 (main, cell 15 pos 18): `deltaX > 0` on the leaf box. -/
theorem dxp_2572 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨18, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨18, by decide⟩ i)
      (CT755Cell15.leafHi ⟨18, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨18, by decide⟩ i)
      (CT755Cell15.leafHi ⟨18, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2575 (main, cell 15 pos 21): `deltaX > 0` on the leaf box. -/
theorem dxp_2575 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨21, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨21, by decide⟩ i)
      (CT755Cell15.leafHi ⟨21, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨21, by decide⟩ i)
      (CT755Cell15.leafHi ⟨21, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2578 (main, cell 15 pos 24): `deltaX > 0` on the leaf box. -/
theorem dxp_2578 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨24, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨24, by decide⟩ i)
      (CT755Cell15.leafHi ⟨24, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨24, by decide⟩ i)
      (CT755Cell15.leafHi ⟨24, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2580 (main, cell 15 pos 26): `deltaX > 0` on the leaf box. -/
theorem dxp_2580 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨26, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨26, by decide⟩ i)
      (CT755Cell15.leafHi ⟨26, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨26, by decide⟩ i)
      (CT755Cell15.leafHi ⟨26, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2581 (main, cell 15 pos 27): `deltaX > 0` on the leaf box. -/
theorem dxp_2581 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨27, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨27, by decide⟩ i)
      (CT755Cell15.leafHi ⟨27, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨27, by decide⟩ i)
      (CT755Cell15.leafHi ⟨27, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2582 (main, cell 15 pos 28): `deltaX > 0` on the leaf box. -/
theorem dxp_2582 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨28, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨28, by decide⟩ i)
      (CT755Cell15.leafHi ⟨28, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨28, by decide⟩ i)
      (CT755Cell15.leafHi ⟨28, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2584 (main, cell 15 pos 30): `deltaX > 0` on the leaf box. -/
theorem dxp_2584 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨30, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨30, by decide⟩ i)
      (CT755Cell15.leafHi ⟨30, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨30, by decide⟩ i)
      (CT755Cell15.leafHi ⟨30, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2585 (main, cell 15 pos 31): `deltaX > 0` on the leaf box. -/
theorem dxp_2585 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨31, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨31, by decide⟩ i)
      (CT755Cell15.leafHi ⟨31, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨31, by decide⟩ i)
      (CT755Cell15.leafHi ⟨31, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2588 (main, cell 15 pos 34): `deltaX > 0` on the leaf box. -/
theorem dxp_2588 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨34, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨34, by decide⟩ i)
      (CT755Cell15.leafHi ⟨34, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨34, by decide⟩ i)
      (CT755Cell15.leafHi ⟨34, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2591 (main, cell 15 pos 37): `deltaX > 0` on the leaf box. -/
theorem dxp_2591 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨37, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨37, by decide⟩ i)
      (CT755Cell15.leafHi ⟨37, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨37, by decide⟩ i)
      (CT755Cell15.leafHi ⟨37, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2593 (main, cell 15 pos 39): `deltaX > 0` on the leaf box. -/
theorem dxp_2593 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨39, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨39, by decide⟩ i)
      (CT755Cell15.leafHi ⟨39, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨39, by decide⟩ i)
      (CT755Cell15.leafHi ⟨39, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2594 (main, cell 15 pos 40): `deltaX > 0` on the leaf box. -/
theorem dxp_2594 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨40, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨40, by decide⟩ i)
      (CT755Cell15.leafHi ⟨40, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨40, by decide⟩ i)
      (CT755Cell15.leafHi ⟨40, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2595 (main, cell 15 pos 41): `deltaX > 0` on the leaf box. -/
theorem dxp_2595 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨41, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨41, by decide⟩ i)
      (CT755Cell15.leafHi ⟨41, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨41, by decide⟩ i)
      (CT755Cell15.leafHi ⟨41, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2596 (main, cell 15 pos 42): `deltaX > 0` on the leaf box. -/
theorem dxp_2596 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨42, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨42, by decide⟩ i)
      (CT755Cell15.leafHi ⟨42, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨42, by decide⟩ i)
      (CT755Cell15.leafHi ⟨42, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2598 (main, cell 15 pos 44): `deltaX > 0` on the leaf box. -/
theorem dxp_2598 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨44, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨44, by decide⟩ i)
      (CT755Cell15.leafHi ⟨44, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨44, by decide⟩ i)
      (CT755Cell15.leafHi ⟨44, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2599 (main, cell 15 pos 45): `deltaX > 0` on the leaf box. -/
theorem dxp_2599 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨45, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨45, by decide⟩ i)
      (CT755Cell15.leafHi ⟨45, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨45, by decide⟩ i)
      (CT755Cell15.leafHi ⟨45, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2602 (main, cell 15 pos 48): `deltaX > 0` on the leaf box. -/
theorem dxp_2602 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨48, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨48, by decide⟩ i)
      (CT755Cell15.leafHi ⟨48, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨48, by decide⟩ i)
      (CT755Cell15.leafHi ⟨48, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2605 (main, cell 15 pos 51): `deltaX > 0` on the leaf box. -/
theorem dxp_2605 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨51, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨51, by decide⟩ i)
      (CT755Cell15.leafHi ⟨51, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨51, by decide⟩ i)
      (CT755Cell15.leafHi ⟨51, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2606 (main, cell 15 pos 52): `deltaX > 0` on the leaf box. -/
theorem dxp_2606 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨52, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨52, by decide⟩ i)
      (CT755Cell15.leafHi ⟨52, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨52, by decide⟩ i)
      (CT755Cell15.leafHi ⟨52, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2607 (main, cell 15 pos 53): `deltaX > 0` on the leaf box. -/
theorem dxp_2607 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨53, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨53, by decide⟩ i)
      (CT755Cell15.leafHi ⟨53, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨53, by decide⟩ i)
      (CT755Cell15.leafHi ⟨53, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2608 (main, cell 15 pos 54): `deltaX > 0` on the leaf box. -/
theorem dxp_2608 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨54, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨54, by decide⟩ i)
      (CT755Cell15.leafHi ⟨54, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨54, by decide⟩ i)
      (CT755Cell15.leafHi ⟨54, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2609 (main, cell 15 pos 55): `deltaX > 0` on the leaf box. -/
theorem dxp_2609 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨55, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨55, by decide⟩ i)
      (CT755Cell15.leafHi ⟨55, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨55, by decide⟩ i)
      (CT755Cell15.leafHi ⟨55, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2610 (main, cell 15 pos 56): `deltaX > 0` on the leaf box. -/
theorem dxp_2610 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨56, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨56, by decide⟩ i)
      (CT755Cell15.leafHi ⟨56, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨56, by decide⟩ i)
      (CT755Cell15.leafHi ⟨56, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2611 (main, cell 15 pos 57): `deltaX > 0` on the leaf box. -/
theorem dxp_2611 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨57, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨57, by decide⟩ i)
      (CT755Cell15.leafHi ⟨57, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨57, by decide⟩ i)
      (CT755Cell15.leafHi ⟨57, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2612 (main, cell 15 pos 58): `deltaX > 0` on the leaf box. -/
theorem dxp_2612 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨58, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨58, by decide⟩ i)
      (CT755Cell15.leafHi ⟨58, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨58, by decide⟩ i)
      (CT755Cell15.leafHi ⟨58, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2613 (main, cell 15 pos 59): `deltaX > 0` on the leaf box. -/
theorem dxp_2613 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨59, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨59, by decide⟩ i)
      (CT755Cell15.leafHi ⟨59, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨59, by decide⟩ i)
      (CT755Cell15.leafHi ⟨59, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2614 (main, cell 15 pos 60): `deltaX > 0` on the leaf box. -/
theorem dxp_2614 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨60, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨60, by decide⟩ i)
      (CT755Cell15.leafHi ⟨60, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨60, by decide⟩ i)
      (CT755Cell15.leafHi ⟨60, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2615 (main, cell 15 pos 61): `deltaX > 0` on the leaf box. -/
theorem dxp_2615 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨61, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨61, by decide⟩ i)
      (CT755Cell15.leafHi ⟨61, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨61, by decide⟩ i)
      (CT755Cell15.leafHi ⟨61, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2616 (main, cell 15 pos 62): `deltaX > 0` on the leaf box. -/
theorem dxp_2616 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨62, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨62, by decide⟩ i)
      (CT755Cell15.leafHi ⟨62, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨62, by decide⟩ i)
      (CT755Cell15.leafHi ⟨62, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2617 (main, cell 15 pos 63): `deltaX > 0` on the leaf box. -/
theorem dxp_2617 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨63, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨63, by decide⟩ i)
      (CT755Cell15.leafHi ⟨63, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨63, by decide⟩ i)
      (CT755Cell15.leafHi ⟨63, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2618 (main, cell 15 pos 64): `deltaX > 0` on the leaf box. -/
theorem dxp_2618 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨64, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨64, by decide⟩ i)
      (CT755Cell15.leafHi ⟨64, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨64, by decide⟩ i)
      (CT755Cell15.leafHi ⟨64, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2619 (main, cell 15 pos 65): `deltaX > 0` on the leaf box. -/
theorem dxp_2619 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨65, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨65, by decide⟩ i)
      (CT755Cell15.leafHi ⟨65, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨65, by decide⟩ i)
      (CT755Cell15.leafHi ⟨65, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2620 (main, cell 15 pos 66): `deltaX > 0` on the leaf box. -/
theorem dxp_2620 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨66, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨66, by decide⟩ i)
      (CT755Cell15.leafHi ⟨66, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨66, by decide⟩ i)
      (CT755Cell15.leafHi ⟨66, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2621 (main, cell 15 pos 67): `deltaX > 0` on the leaf box. -/
theorem dxp_2621 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨67, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨67, by decide⟩ i)
      (CT755Cell15.leafHi ⟨67, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨67, by decide⟩ i)
      (CT755Cell15.leafHi ⟨67, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2622 (main, cell 15 pos 68): `deltaX > 0` on the leaf box. -/
theorem dxp_2622 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨68, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨68, by decide⟩ i)
      (CT755Cell15.leafHi ⟨68, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨68, by decide⟩ i)
      (CT755Cell15.leafHi ⟨68, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2623 (main, cell 15 pos 69): `deltaX > 0` on the leaf box. -/
theorem dxp_2623 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨69, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨69, by decide⟩ i)
      (CT755Cell15.leafHi ⟨69, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨69, by decide⟩ i)
      (CT755Cell15.leafHi ⟨69, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2624 (main, cell 15 pos 70): `deltaX > 0` on the leaf box. -/
theorem dxp_2624 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨70, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨70, by decide⟩ i)
      (CT755Cell15.leafHi ⟨70, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨70, by decide⟩ i)
      (CT755Cell15.leafHi ⟨70, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2625 (main, cell 15 pos 71): `deltaX > 0` on the leaf box. -/
theorem dxp_2625 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨71, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨71, by decide⟩ i)
      (CT755Cell15.leafHi ⟨71, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨71, by decide⟩ i)
      (CT755Cell15.leafHi ⟨71, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2626 (main, cell 15 pos 72): `deltaX > 0` on the leaf box. -/
theorem dxp_2626 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨72, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨72, by decide⟩ i)
      (CT755Cell15.leafHi ⟨72, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨72, by decide⟩ i)
      (CT755Cell15.leafHi ⟨72, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2627 (main, cell 15 pos 73): `deltaX > 0` on the leaf box. -/
theorem dxp_2627 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨73, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨73, by decide⟩ i)
      (CT755Cell15.leafHi ⟨73, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨73, by decide⟩ i)
      (CT755Cell15.leafHi ⟨73, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2628 (main, cell 15 pos 74): `deltaX > 0` on the leaf box. -/
theorem dxp_2628 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨74, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨74, by decide⟩ i)
      (CT755Cell15.leafHi ⟨74, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨74, by decide⟩ i)
      (CT755Cell15.leafHi ⟨74, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2629 (main, cell 15 pos 75): `deltaX > 0` on the leaf box. -/
theorem dxp_2629 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨75, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨75, by decide⟩ i)
      (CT755Cell15.leafHi ⟨75, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨75, by decide⟩ i)
      (CT755Cell15.leafHi ⟨75, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2630 (main, cell 15 pos 76): `deltaX > 0` on the leaf box. -/
theorem dxp_2630 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨76, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨76, by decide⟩ i)
      (CT755Cell15.leafHi ⟨76, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨76, by decide⟩ i)
      (CT755Cell15.leafHi ⟨76, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2631 (main, cell 15 pos 77): `deltaX > 0` on the leaf box. -/
theorem dxp_2631 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨77, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨77, by decide⟩ i)
      (CT755Cell15.leafHi ⟨77, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨77, by decide⟩ i)
      (CT755Cell15.leafHi ⟨77, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2632 (main, cell 15 pos 78): `deltaX > 0` on the leaf box. -/
theorem dxp_2632 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨78, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨78, by decide⟩ i)
      (CT755Cell15.leafHi ⟨78, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨78, by decide⟩ i)
      (CT755Cell15.leafHi ⟨78, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2633 (main, cell 15 pos 79): `deltaX > 0` on the leaf box. -/
theorem dxp_2633 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨79, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨79, by decide⟩ i)
      (CT755Cell15.leafHi ⟨79, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨79, by decide⟩ i)
      (CT755Cell15.leafHi ⟨79, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2634 (main, cell 15 pos 80): `deltaX > 0` on the leaf box. -/
theorem dxp_2634 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨80, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨80, by decide⟩ i)
      (CT755Cell15.leafHi ⟨80, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨80, by decide⟩ i)
      (CT755Cell15.leafHi ⟨80, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2635 (main, cell 15 pos 81): `deltaX > 0` on the leaf box. -/
theorem dxp_2635 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨81, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨81, by decide⟩ i)
      (CT755Cell15.leafHi ⟨81, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨81, by decide⟩ i)
      (CT755Cell15.leafHi ⟨81, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2636 (main, cell 15 pos 82): `deltaX > 0` on the leaf box. -/
theorem dxp_2636 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨82, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨82, by decide⟩ i)
      (CT755Cell15.leafHi ⟨82, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨82, by decide⟩ i)
      (CT755Cell15.leafHi ⟨82, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2637 (main, cell 15 pos 83): `deltaX > 0` on the leaf box. -/
theorem dxp_2637 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨83, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨83, by decide⟩ i)
      (CT755Cell15.leafHi ⟨83, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨83, by decide⟩ i)
      (CT755Cell15.leafHi ⟨83, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2639 (main, cell 15 pos 85): `deltaX > 0` on the leaf box. -/
theorem dxp_2639 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨85, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨85, by decide⟩ i)
      (CT755Cell15.leafHi ⟨85, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨85, by decide⟩ i)
      (CT755Cell15.leafHi ⟨85, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2640 (main, cell 15 pos 86): `deltaX > 0` on the leaf box. -/
theorem dxp_2640 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨86, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨86, by decide⟩ i)
      (CT755Cell15.leafHi ⟨86, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨86, by decide⟩ i)
      (CT755Cell15.leafHi ⟨86, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2642 (main, cell 15 pos 88): `deltaX > 0` on the leaf box. -/
theorem dxp_2642 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨88, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨88, by decide⟩ i)
      (CT755Cell15.leafHi ⟨88, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨88, by decide⟩ i)
      (CT755Cell15.leafHi ⟨88, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2643 (main, cell 15 pos 89): `deltaX > 0` on the leaf box. -/
theorem dxp_2643 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨89, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨89, by decide⟩ i)
      (CT755Cell15.leafHi ⟨89, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨89, by decide⟩ i)
      (CT755Cell15.leafHi ⟨89, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2646 (main, cell 15 pos 92): `deltaX > 0` on the leaf box. -/
theorem dxp_2646 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨92, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨92, by decide⟩ i)
      (CT755Cell15.leafHi ⟨92, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨92, by decide⟩ i)
      (CT755Cell15.leafHi ⟨92, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2649 (main, cell 15 pos 95): `deltaX > 0` on the leaf box. -/
theorem dxp_2649 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨95, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨95, by decide⟩ i)
      (CT755Cell15.leafHi ⟨95, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨95, by decide⟩ i)
      (CT755Cell15.leafHi ⟨95, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2651 (main, cell 15 pos 97): `deltaX > 0` on the leaf box. -/
theorem dxp_2651 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨97, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨97, by decide⟩ i)
      (CT755Cell15.leafHi ⟨97, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨97, by decide⟩ i)
      (CT755Cell15.leafHi ⟨97, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2652 (main, cell 15 pos 98): `deltaX > 0` on the leaf box. -/
theorem dxp_2652 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨98, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨98, by decide⟩ i)
      (CT755Cell15.leafHi ⟨98, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨98, by decide⟩ i)
      (CT755Cell15.leafHi ⟨98, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2654 (main, cell 15 pos 100): `deltaX > 0` on the leaf box. -/
theorem dxp_2654 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨100, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨100, by decide⟩ i)
      (CT755Cell15.leafHi ⟨100, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨100, by decide⟩ i)
      (CT755Cell15.leafHi ⟨100, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2655 (main, cell 15 pos 101): `deltaX > 0` on the leaf box. -/
theorem dxp_2655 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨101, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨101, by decide⟩ i)
      (CT755Cell15.leafHi ⟨101, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨101, by decide⟩ i)
      (CT755Cell15.leafHi ⟨101, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2657 (main, cell 15 pos 103): `deltaX > 0` on the leaf box. -/
theorem dxp_2657 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨103, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨103, by decide⟩ i)
      (CT755Cell15.leafHi ⟨103, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨103, by decide⟩ i)
      (CT755Cell15.leafHi ⟨103, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2659 (main, cell 15 pos 105): `deltaX > 0` on the leaf box. -/
theorem dxp_2659 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨105, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨105, by decide⟩ i)
      (CT755Cell15.leafHi ⟨105, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨105, by decide⟩ i)
      (CT755Cell15.leafHi ⟨105, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2661 (main, cell 15 pos 107): `deltaX > 0` on the leaf box. -/
theorem dxp_2661 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨107, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨107, by decide⟩ i)
      (CT755Cell15.leafHi ⟨107, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨107, by decide⟩ i)
      (CT755Cell15.leafHi ⟨107, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2662 (main, cell 15 pos 108): `deltaX > 0` on the leaf box. -/
theorem dxp_2662 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨108, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨108, by decide⟩ i)
      (CT755Cell15.leafHi ⟨108, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨108, by decide⟩ i)
      (CT755Cell15.leafHi ⟨108, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2664 (main, cell 15 pos 110): `deltaX > 0` on the leaf box. -/
theorem dxp_2664 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨110, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨110, by decide⟩ i)
      (CT755Cell15.leafHi ⟨110, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨110, by decide⟩ i)
      (CT755Cell15.leafHi ⟨110, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2665 (main, cell 15 pos 111): `deltaX > 0` on the leaf box. -/
theorem dxp_2665 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨111, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨111, by decide⟩ i)
      (CT755Cell15.leafHi ⟨111, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨111, by decide⟩ i)
      (CT755Cell15.leafHi ⟨111, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2667 (main, cell 15 pos 113): `deltaX > 0` on the leaf box. -/
theorem dxp_2667 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨113, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨113, by decide⟩ i)
      (CT755Cell15.leafHi ⟨113, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨113, by decide⟩ i)
      (CT755Cell15.leafHi ⟨113, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2669 (main, cell 15 pos 115): `deltaX > 0` on the leaf box. -/
theorem dxp_2669 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨115, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨115, by decide⟩ i)
      (CT755Cell15.leafHi ⟨115, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨115, by decide⟩ i)
      (CT755Cell15.leafHi ⟨115, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2671 (main, cell 15 pos 117): `deltaX > 0` on the leaf box. -/
theorem dxp_2671 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨117, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨117, by decide⟩ i)
      (CT755Cell15.leafHi ⟨117, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨117, by decide⟩ i)
      (CT755Cell15.leafHi ⟨117, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2672 (main, cell 15 pos 118): `deltaX > 0` on the leaf box. -/
theorem dxp_2672 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨118, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨118, by decide⟩ i)
      (CT755Cell15.leafHi ⟨118, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨118, by decide⟩ i)
      (CT755Cell15.leafHi ⟨118, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2673 (main, cell 15 pos 119): `deltaX > 0` on the leaf box. -/
theorem dxp_2673 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨119, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨119, by decide⟩ i)
      (CT755Cell15.leafHi ⟨119, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨119, by decide⟩ i)
      (CT755Cell15.leafHi ⟨119, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2674 (main, cell 15 pos 120): `deltaX > 0` on the leaf box. -/
theorem dxp_2674 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨120, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨120, by decide⟩ i)
      (CT755Cell15.leafHi ⟨120, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨120, by decide⟩ i)
      (CT755Cell15.leafHi ⟨120, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2676 (main, cell 15 pos 122): `deltaX > 0` on the leaf box. -/
theorem dxp_2676 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨122, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨122, by decide⟩ i)
      (CT755Cell15.leafHi ⟨122, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨122, by decide⟩ i)
      (CT755Cell15.leafHi ⟨122, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2678 (main, cell 15 pos 124): `deltaX > 0` on the leaf box. -/
theorem dxp_2678 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨124, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨124, by decide⟩ i)
      (CT755Cell15.leafHi ⟨124, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨124, by decide⟩ i)
      (CT755Cell15.leafHi ⟨124, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2679 (main, cell 15 pos 125): `deltaX > 0` on the leaf box. -/
theorem dxp_2679 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨125, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨125, by decide⟩ i)
      (CT755Cell15.leafHi ⟨125, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨125, by decide⟩ i)
      (CT755Cell15.leafHi ⟨125, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2680 (main, cell 15 pos 126): `deltaX > 0` on the leaf box. -/
theorem dxp_2680 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨126, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨126, by decide⟩ i)
      (CT755Cell15.leafHi ⟨126, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨126, by decide⟩ i)
      (CT755Cell15.leafHi ⟨126, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2681 (main, cell 15 pos 127): `deltaX > 0` on the leaf box. -/
theorem dxp_2681 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨127, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨127, by decide⟩ i)
      (CT755Cell15.leafHi ⟨127, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨127, by decide⟩ i)
      (CT755Cell15.leafHi ⟨127, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2682 (main, cell 15 pos 128): `deltaX > 0` on the leaf box. -/
theorem dxp_2682 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨128, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨128, by decide⟩ i)
      (CT755Cell15.leafHi ⟨128, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨128, by decide⟩ i)
      (CT755Cell15.leafHi ⟨128, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2683 (main, cell 15 pos 129): `deltaX > 0` on the leaf box. -/
theorem dxp_2683 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨129, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨129, by decide⟩ i)
      (CT755Cell15.leafHi ⟨129, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨129, by decide⟩ i)
      (CT755Cell15.leafHi ⟨129, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2684 (main, cell 15 pos 130): `deltaX > 0` on the leaf box. -/
theorem dxp_2684 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨130, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨130, by decide⟩ i)
      (CT755Cell15.leafHi ⟨130, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨130, by decide⟩ i)
      (CT755Cell15.leafHi ⟨130, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2685 (main, cell 15 pos 131): `deltaX > 0` on the leaf box. -/
theorem dxp_2685 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨131, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨131, by decide⟩ i)
      (CT755Cell15.leafHi ⟨131, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨131, by decide⟩ i)
      (CT755Cell15.leafHi ⟨131, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2686 (main, cell 15 pos 132): `deltaX > 0` on the leaf box. -/
theorem dxp_2686 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨132, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨132, by decide⟩ i)
      (CT755Cell15.leafHi ⟨132, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨132, by decide⟩ i)
      (CT755Cell15.leafHi ⟨132, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2687 (main, cell 15 pos 133): `deltaX > 0` on the leaf box. -/
theorem dxp_2687 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨133, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨133, by decide⟩ i)
      (CT755Cell15.leafHi ⟨133, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨133, by decide⟩ i)
      (CT755Cell15.leafHi ⟨133, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2688 (main, cell 15 pos 134): `deltaX > 0` on the leaf box. -/
theorem dxp_2688 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨134, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨134, by decide⟩ i)
      (CT755Cell15.leafHi ⟨134, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨134, by decide⟩ i)
      (CT755Cell15.leafHi ⟨134, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2689 (main, cell 15 pos 135): `deltaX > 0` on the leaf box. -/
theorem dxp_2689 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨135, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨135, by decide⟩ i)
      (CT755Cell15.leafHi ⟨135, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨135, by decide⟩ i)
      (CT755Cell15.leafHi ⟨135, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2690 (main, cell 15 pos 136): `deltaX > 0` on the leaf box. -/
theorem dxp_2690 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨136, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨136, by decide⟩ i)
      (CT755Cell15.leafHi ⟨136, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨136, by decide⟩ i)
      (CT755Cell15.leafHi ⟨136, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2691 (main, cell 15 pos 137): `deltaX > 0` on the leaf box. -/
theorem dxp_2691 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨137, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨137, by decide⟩ i)
      (CT755Cell15.leafHi ⟨137, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨137, by decide⟩ i)
      (CT755Cell15.leafHi ⟨137, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2692 (main, cell 15 pos 138): `deltaX > 0` on the leaf box. -/
theorem dxp_2692 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨138, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨138, by decide⟩ i)
      (CT755Cell15.leafHi ⟨138, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨138, by decide⟩ i)
      (CT755Cell15.leafHi ⟨138, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2693 (main, cell 15 pos 139): `deltaX > 0` on the leaf box. -/
theorem dxp_2693 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨139, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨139, by decide⟩ i)
      (CT755Cell15.leafHi ⟨139, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨139, by decide⟩ i)
      (CT755Cell15.leafHi ⟨139, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2694 (main, cell 15 pos 140): `deltaX > 0` on the leaf box. -/
theorem dxp_2694 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨140, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨140, by decide⟩ i)
      (CT755Cell15.leafHi ⟨140, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨140, by decide⟩ i)
      (CT755Cell15.leafHi ⟨140, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2695 (main, cell 15 pos 141): `deltaX > 0` on the leaf box. -/
theorem dxp_2695 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨141, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨141, by decide⟩ i)
      (CT755Cell15.leafHi ⟨141, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨141, by decide⟩ i)
      (CT755Cell15.leafHi ⟨141, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2696 (main, cell 15 pos 142): `deltaX > 0` on the leaf box. -/
theorem dxp_2696 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨142, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨142, by decide⟩ i)
      (CT755Cell15.leafHi ⟨142, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨142, by decide⟩ i)
      (CT755Cell15.leafHi ⟨142, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2697 (main, cell 15 pos 143): `deltaX > 0` on the leaf box. -/
theorem dxp_2697 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨143, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨143, by decide⟩ i)
      (CT755Cell15.leafHi ⟨143, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨143, by decide⟩ i)
      (CT755Cell15.leafHi ⟨143, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2698 (main, cell 15 pos 144): `deltaX > 0` on the leaf box. -/
theorem dxp_2698 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨144, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨144, by decide⟩ i)
      (CT755Cell15.leafHi ⟨144, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨144, by decide⟩ i)
      (CT755Cell15.leafHi ⟨144, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2699 (main, cell 15 pos 145): `deltaX > 0` on the leaf box. -/
theorem dxp_2699 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨145, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨145, by decide⟩ i)
      (CT755Cell15.leafHi ⟨145, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨145, by decide⟩ i)
      (CT755Cell15.leafHi ⟨145, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2700 (main, cell 15 pos 146): `deltaX > 0` on the leaf box. -/
theorem dxp_2700 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨146, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨146, by decide⟩ i)
      (CT755Cell15.leafHi ⟨146, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨146, by decide⟩ i)
      (CT755Cell15.leafHi ⟨146, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2701 (main, cell 15 pos 147): `deltaX > 0` on the leaf box. -/
theorem dxp_2701 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨147, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨147, by decide⟩ i)
      (CT755Cell15.leafHi ⟨147, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨147, by decide⟩ i)
      (CT755Cell15.leafHi ⟨147, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2702 (main, cell 15 pos 148): `deltaX > 0` on the leaf box. -/
theorem dxp_2702 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨148, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨148, by decide⟩ i)
      (CT755Cell15.leafHi ⟨148, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨148, by decide⟩ i)
      (CT755Cell15.leafHi ⟨148, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2703 (main, cell 15 pos 149): `deltaX > 0` on the leaf box. -/
theorem dxp_2703 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨149, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨149, by decide⟩ i)
      (CT755Cell15.leafHi ⟨149, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨149, by decide⟩ i)
      (CT755Cell15.leafHi ⟨149, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2704 (main, cell 15 pos 150): `deltaX > 0` on the leaf box. -/
theorem dxp_2704 (x : Fin 6 → ℝ)
    (hx : (CT755Cell15.leafB ⟨150, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell15.leafLo ⟨150, by decide⟩ i)
      (CT755Cell15.leafHi ⟨150, by decide⟩ i))
    (fun i => halfQ (CT755Cell15.leafLo ⟨150, by decide⟩ i)
      (CT755Cell15.leafHi ⟨150, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- The cell leaves as one dispatch. -/
theorem all_leaves (j : Fin 151) : ∀ x : Fin 6 → ℝ,
    (CT755Cell15.leafB j).mem x → SB755.P x := by
  intro x hx
  fin_cases j
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨0, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨0, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2554.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨1, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨1, by decide⟩ i)
        (hx i).1)
      (dxp_2555 x hx)
      (P2LmainB43.L2555.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨2, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨2, by decide⟩ i)
        (hx i).1)
      (dxp_2556 x hx)
      (P2LmainB43.L2556.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨3, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨3, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2557.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨4, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨4, by decide⟩ i)
        (hx i).1)
      (dxp_2558 x hx)
      (P2LmainB43.L2558.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨5, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨5, by decide⟩ i)
        (hx i).1)
      (dxp_2559 x hx)
      (P2LmainB43.L2559.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨6, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨6, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2560.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨7, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨7, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2561.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨8, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨8, by decide⟩ i)
        (hx i).1)
      (dxp_2562 x hx)
      (P2LmainB43.L2562.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨9, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨9, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2563.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨10, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨10, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2564.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨11, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨11, by decide⟩ i)
        (hx i).1)
      (dxp_2565 x hx)
      (P2LmainB43.L2565.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨12, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨12, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2566.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨13, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨13, by decide⟩ i)
        (hx i).1)
      (dxp_2567 x hx)
      (P2LmainB43.L2567.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨14, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨14, by decide⟩ i)
        (hx i).1)
      (dxp_2568 x hx)
      (P2LmainB43.L2568.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨15, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨15, by decide⟩ i)
        (hx i).1)
      (dxp_2569 x hx)
      (P2LmainB43.L2569.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨16, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨16, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2570.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨17, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨17, by decide⟩ i)
        (hx i).1)
      (dxp_2571 x hx)
      (P2LmainB43.L2571.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨18, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨18, by decide⟩ i)
        (hx i).1)
      (dxp_2572 x hx)
      (P2LmainB43.L2572.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨19, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨19, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2573.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨20, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨20, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2574.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨21, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨21, by decide⟩ i)
        (hx i).1)
      (dxp_2575 x hx)
      (P2LmainB43.L2575.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨22, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨22, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2576.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨23, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨23, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2577.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨24, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨24, by decide⟩ i)
        (hx i).1)
      (dxp_2578 x hx)
      (P2LmainB43.L2578.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨25, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨25, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2579.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨26, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨26, by decide⟩ i)
        (hx i).1)
      (dxp_2580 x hx)
      (P2LmainB43.L2580.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨27, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨27, by decide⟩ i)
        (hx i).1)
      (dxp_2581 x hx)
      (P2LmainB43.L2581.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨28, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨28, by decide⟩ i)
        (hx i).1)
      (dxp_2582 x hx)
      (P2LmainB44.L2582.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨29, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨29, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2583.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨30, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨30, by decide⟩ i)
        (hx i).1)
      (dxp_2584 x hx)
      (P2LmainB44.L2584.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨31, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨31, by decide⟩ i)
        (hx i).1)
      (dxp_2585 x hx)
      (P2LmainB44.L2585.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨32, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨32, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2586.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨33, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨33, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2587.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨34, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨34, by decide⟩ i)
        (hx i).1)
      (dxp_2588 x hx)
      (P2LmainB44.L2588.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨35, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨35, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2589.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨36, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨36, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2590.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨37, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨37, by decide⟩ i)
        (hx i).1)
      (dxp_2591 x hx)
      (P2LmainB44.L2591.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨38, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨38, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2592.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨39, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨39, by decide⟩ i)
        (hx i).1)
      (dxp_2593 x hx)
      (P2LmainB44.L2593.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨40, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨40, by decide⟩ i)
        (hx i).1)
      (dxp_2594 x hx)
      (P2LmainB44.L2594.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨41, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨41, by decide⟩ i)
        (hx i).1)
      (dxp_2595 x hx)
      (P2LmainB44.L2595.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨42, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨42, by decide⟩ i)
        (hx i).1)
      (dxp_2596 x hx)
      (P2LmainB44.L2596.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨43, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨43, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2597.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨44, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨44, by decide⟩ i)
        (hx i).1)
      (dxp_2598 x hx)
      (P2LmainB44.L2598.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨45, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨45, by decide⟩ i)
        (hx i).1)
      (dxp_2599 x hx)
      (P2LmainB44.L2599.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨46, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨46, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2600.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨47, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨47, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2601.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨48, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨48, by decide⟩ i)
        (hx i).1)
      (dxp_2602 x hx)
      (P2LmainB44.L2602.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨49, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨49, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2603.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨50, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨50, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2604.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨51, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨51, by decide⟩ i)
        (hx i).1)
      (dxp_2605 x hx)
      (P2LmainB44.L2605.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨52, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨52, by decide⟩ i)
        (hx i).1)
      (dxp_2606 x hx)
      (P2LmainB44.L2606.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨53, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨53, by decide⟩ i)
        (hx i).1)
      (dxp_2607 x hx)
      (P2LmainB44.L2607.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨54, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨54, by decide⟩ i)
        (hx i).1)
      (dxp_2608 x hx)
      (P2LmainB44.L2608.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨55, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨55, by decide⟩ i)
        (hx i).1)
      (dxp_2609 x hx)
      (P2LmainB44.L2609.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨56, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨56, by decide⟩ i)
        (hx i).1)
      (dxp_2610 x hx)
      (P2LmainB44.L2610.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨57, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨57, by decide⟩ i)
        (hx i).1)
      (dxp_2611 x hx)
      (P2LmainB44.L2611.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨58, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨58, by decide⟩ i)
        (hx i).1)
      (dxp_2612 x hx)
      (P2LmainB44.L2612.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨59, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨59, by decide⟩ i)
        (hx i).1)
      (dxp_2613 x hx)
      (P2LmainB44.L2613.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨60, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨60, by decide⟩ i)
        (hx i).1)
      (dxp_2614 x hx)
      (P2LmainB44.L2614.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨61, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨61, by decide⟩ i)
        (hx i).1)
      (dxp_2615 x hx)
      (P2LmainB44.L2615.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨62, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨62, by decide⟩ i)
        (hx i).1)
      (dxp_2616 x hx)
      (P2LmainB44.L2616.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨63, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨63, by decide⟩ i)
        (hx i).1)
      (dxp_2617 x hx)
      (P2LmainB44.L2617.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨64, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨64, by decide⟩ i)
        (hx i).1)
      (dxp_2618 x hx)
      (P2LmainB45.L2618.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨65, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨65, by decide⟩ i)
        (hx i).1)
      (dxp_2619 x hx)
      (P2LmainB45.L2619.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨66, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨66, by decide⟩ i)
        (hx i).1)
      (dxp_2620 x hx)
      (P2LmainB45.L2620.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨67, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨67, by decide⟩ i)
        (hx i).1)
      (dxp_2621 x hx)
      (P2LmainB45.L2621.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨68, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨68, by decide⟩ i)
        (hx i).1)
      (dxp_2622 x hx)
      (P2LmainB45.L2622.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨69, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨69, by decide⟩ i)
        (hx i).1)
      (dxp_2623 x hx)
      (P2LmainB45.L2623.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨70, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨70, by decide⟩ i)
        (hx i).1)
      (dxp_2624 x hx)
      (P2LmainB45.L2624.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨71, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨71, by decide⟩ i)
        (hx i).1)
      (dxp_2625 x hx)
      (P2LmainB45.L2625.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨72, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨72, by decide⟩ i)
        (hx i).1)
      (dxp_2626 x hx)
      (P2LmainB45.L2626.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨73, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨73, by decide⟩ i)
        (hx i).1)
      (dxp_2627 x hx)
      (P2LmainB45.L2627.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨74, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨74, by decide⟩ i)
        (hx i).1)
      (dxp_2628 x hx)
      (P2LmainB45.L2628.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨75, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨75, by decide⟩ i)
        (hx i).1)
      (dxp_2629 x hx)
      (P2LmainB45.L2629.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨76, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨76, by decide⟩ i)
        (hx i).1)
      (dxp_2630 x hx)
      (P2LmainB45.L2630.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨77, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨77, by decide⟩ i)
        (hx i).1)
      (dxp_2631 x hx)
      (P2LmainB45.L2631.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨78, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨78, by decide⟩ i)
        (hx i).1)
      (dxp_2632 x hx)
      (P2LmainB45.L2632.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨79, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨79, by decide⟩ i)
        (hx i).1)
      (dxp_2633 x hx)
      (P2LmainB45.L2633.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨80, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨80, by decide⟩ i)
        (hx i).1)
      (dxp_2634 x hx)
      (P2LmainB45.L2634.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨81, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨81, by decide⟩ i)
        (hx i).1)
      (dxp_2635 x hx)
      (P2LmainB45.L2635.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨82, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨82, by decide⟩ i)
        (hx i).1)
      (dxp_2636 x hx)
      (P2LmainB45.L2636.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨83, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨83, by decide⟩ i)
        (hx i).1)
      (dxp_2637 x hx)
      (P2LmainB45.L2637.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨84, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨84, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2638.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨85, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨85, by decide⟩ i)
        (hx i).1)
      (dxp_2639 x hx)
      (P2LmainB45.L2639.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨86, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨86, by decide⟩ i)
        (hx i).1)
      (dxp_2640 x hx)
      (P2LmainB45.L2640.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨87, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨87, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2641.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨88, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨88, by decide⟩ i)
        (hx i).1)
      (dxp_2642 x hx)
      (P2LmainB45.L2642.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨89, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨89, by decide⟩ i)
        (hx i).1)
      (dxp_2643 x hx)
      (P2LmainB45.L2643.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨90, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨90, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2644.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨91, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨91, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2645.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨92, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨92, by decide⟩ i)
        (hx i).1)
      (dxp_2646 x hx)
      (P2LmainB45.L2646.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨93, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨93, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2647.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨94, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨94, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2648.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨95, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨95, by decide⟩ i)
        (hx i).1)
      (dxp_2649 x hx)
      (P2LmainB46.L2649.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨96, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨96, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2650.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨97, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨97, by decide⟩ i)
        (hx i).1)
      (dxp_2651 x hx)
      (P2LmainB46.L2651.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨98, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨98, by decide⟩ i)
        (hx i).1)
      (dxp_2652 x hx)
      (P2LmainB46.L2652.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨99, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨99, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2653.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨100, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨100, by decide⟩ i)
        (hx i).1)
      (dxp_2654 x hx)
      (P2LmainB46.L2654.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨101, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨101, by decide⟩ i)
        (hx i).1)
      (dxp_2655 x hx)
      (P2LmainB46.L2655.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨102, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨102, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2656.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨103, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨103, by decide⟩ i)
        (hx i).1)
      (dxp_2657 x hx)
      (P2LmainB46.L2657.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨104, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨104, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2658.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨105, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨105, by decide⟩ i)
        (hx i).1)
      (dxp_2659 x hx)
      (P2LmainB46.L2659.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨106, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨106, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2660.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨107, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨107, by decide⟩ i)
        (hx i).1)
      (dxp_2661 x hx)
      (P2LmainB46.L2661.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨108, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨108, by decide⟩ i)
        (hx i).1)
      (dxp_2662 x hx)
      (P2LmainB46.L2662.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨109, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨109, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B7.L2663.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨110, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨110, by decide⟩ i)
        (hx i).1)
      (dxp_2664 x hx)
      (P2LmainB46.L2664.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨111, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨111, by decide⟩ i)
        (hx i).1)
      (dxp_2665 x hx)
      (P2LmainB46.L2665.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨112, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨112, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L2666.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨113, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨113, by decide⟩ i)
        (hx i).1)
      (dxp_2667 x hx)
      (P2LmainB46.L2667.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨114, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨114, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L2668.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨115, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨115, by decide⟩ i)
        (hx i).1)
      (dxp_2669 x hx)
      (P2LmainB46.L2669.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨116, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨116, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L2670.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨117, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨117, by decide⟩ i)
        (hx i).1)
      (dxp_2671 x hx)
      (P2LmainB46.L2671.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨118, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨118, by decide⟩ i)
        (hx i).1)
      (dxp_2672 x hx)
      (P2LmainB46.L2672.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨119, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨119, by decide⟩ i)
        (hx i).1)
      (dxp_2673 x hx)
      (P2LmainB46.L2673.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨120, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨120, by decide⟩ i)
        (hx i).1)
      (dxp_2674 x hx)
      (P2LmainB46.L2674.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨121, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨121, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L2675.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨122, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨122, by decide⟩ i)
        (hx i).1)
      (dxp_2676 x hx)
      (P2LmainB46.L2676.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨123, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨123, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L2677.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨124, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨124, by decide⟩ i)
        (hx i).1)
      (dxp_2678 x hx)
      (P2LmainB46.L2678.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨125, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨125, by decide⟩ i)
        (hx i).1)
      (dxp_2679 x hx)
      (P2LmainB46.L2679.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨126, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨126, by decide⟩ i)
        (hx i).1)
      (dxp_2680 x hx)
      (P2LmainB46.L2680.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨127, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨127, by decide⟩ i)
        (hx i).1)
      (dxp_2681 x hx)
      (P2LmainB46.L2681.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨128, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨128, by decide⟩ i)
        (hx i).1)
      (dxp_2682 x hx)
      (P2LmainB46.L2682.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨129, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨129, by decide⟩ i)
        (hx i).1)
      (dxp_2683 x hx)
      (P2LmainB46.L2683.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨130, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨130, by decide⟩ i)
        (hx i).1)
      (dxp_2684 x hx)
      (P2LmainB46.L2684.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨131, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨131, by decide⟩ i)
        (hx i).1)
      (dxp_2685 x hx)
      (P2LmainB47.L2685.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨132, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨132, by decide⟩ i)
        (hx i).1)
      (dxp_2686 x hx)
      (P2LmainB47.L2686.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨133, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨133, by decide⟩ i)
        (hx i).1)
      (dxp_2687 x hx)
      (P2LmainB47.L2687.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨134, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨134, by decide⟩ i)
        (hx i).1)
      (dxp_2688 x hx)
      (P2LmainB47.L2688.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨135, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨135, by decide⟩ i)
        (hx i).1)
      (dxp_2689 x hx)
      (P2LmainB47.L2689.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨136, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨136, by decide⟩ i)
        (hx i).1)
      (dxp_2690 x hx)
      (P2LmainB47.L2690.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨137, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨137, by decide⟩ i)
        (hx i).1)
      (dxp_2691 x hx)
      (P2LmainB47.L2691.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨138, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨138, by decide⟩ i)
        (hx i).1)
      (dxp_2692 x hx)
      (P2LmainB47.L2692.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨139, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨139, by decide⟩ i)
        (hx i).1)
      (dxp_2693 x hx)
      (P2LmainB47.L2693.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨140, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨140, by decide⟩ i)
        (hx i).1)
      (dxp_2694 x hx)
      (P2LmainB47.L2694.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨141, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨141, by decide⟩ i)
        (hx i).1)
      (dxp_2695 x hx)
      (P2LmainB47.L2695.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨142, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨142, by decide⟩ i)
        (hx i).1)
      (dxp_2696 x hx)
      (P2LmainB47.L2696.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨143, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨143, by decide⟩ i)
        (hx i).1)
      (dxp_2697 x hx)
      (P2LmainB47.L2697.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨144, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨144, by decide⟩ i)
        (hx i).1)
      (dxp_2698 x hx)
      (P2LmainB47.L2698.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨145, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨145, by decide⟩ i)
        (hx i).1)
      (dxp_2699 x hx)
      (P2LmainB47.L2699.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨146, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨146, by decide⟩ i)
        (hx i).1)
      (dxp_2700 x hx)
      (P2LmainB47.L2700.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨147, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨147, by decide⟩ i)
        (hx i).1)
      (dxp_2701 x hx)
      (P2LmainB47.L2701.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨148, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨148, by decide⟩ i)
        (hx i).1)
      (dxp_2702 x hx)
      (P2LmainB47.L2702.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨149, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨149, by decide⟩ i)
        (hx i).1)
      (dxp_2703 x hx)
      (P2LmainB47.L2703.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell15.leafLo ⟨150, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨150, by decide⟩ i)
        (hx i).1)
      (dxp_2704 x hx)
      (P2LmainB47.L2704.target_pos x hx)

/-- **Cell cover**: the whole cell box satisfies the cover predicate. -/
theorem cell_cover (x : Fin 6 → ℝ) (hx : (SB755.cellBox 15).mem x) :
    SB755.P x :=
  CT755Cell15.coverTree_covers (fun j => all_leaves j) x hx

end

#print axioms cell_cover

end RT755Cell15
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
