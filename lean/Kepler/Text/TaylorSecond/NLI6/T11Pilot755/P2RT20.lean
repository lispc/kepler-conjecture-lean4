/-
P2RT20 — lane `t11-222-land-w1` (2026-12-06).

Cell 20: 77 leaves (main:73, c135:1, s45:2, s56:1).
Per-leaf disjunct dispatch + the cell cover through `CT755Cell20.coverTree`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.DeltaXTaylor
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Disj
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc135B8
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB64
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB65
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB66
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB67
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Ls45B1
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Ls56B2

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot755
namespace RT755Cell20

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero toQ_lt toQ_dZero)

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section

/-- Every cell leaf box has a strictly positive lower corner. -/
theorem leafLo_pos (j : Fin 77) (i : Fin 6) :
    (0 : ℚ) < ((CT755Cell20.leafLo j i).toQ) := by
  have h : (dZero.lt (CT755Cell20.leafLo j i)) = true := by
    revert j i
    decide +kernel
  have h2 := (toQ_lt dZero (CT755Cell20.leafLo j i)).mp h
  rwa [toQ_dZero] at h2

/-- Leaf 3575 (main, cell 20 pos 0): `deltaX > 0` on the leaf box. -/
theorem dxp_3575 (x : Fin 6 → ℝ)
    (hx : (CT755Cell20.leafB ⟨0, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell20.leafLo ⟨0, by decide⟩ i)
      (CT755Cell20.leafHi ⟨0, by decide⟩ i))
    (fun i => halfQ (CT755Cell20.leafLo ⟨0, by decide⟩ i)
      (CT755Cell20.leafHi ⟨0, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3576 (main, cell 20 pos 1): `deltaX > 0` on the leaf box. -/
theorem dxp_3576 (x : Fin 6 → ℝ)
    (hx : (CT755Cell20.leafB ⟨1, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell20.leafLo ⟨1, by decide⟩ i)
      (CT755Cell20.leafHi ⟨1, by decide⟩ i))
    (fun i => halfQ (CT755Cell20.leafLo ⟨1, by decide⟩ i)
      (CT755Cell20.leafHi ⟨1, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3577 (main, cell 20 pos 2): `deltaX > 0` on the leaf box. -/
theorem dxp_3577 (x : Fin 6 → ℝ)
    (hx : (CT755Cell20.leafB ⟨2, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell20.leafLo ⟨2, by decide⟩ i)
      (CT755Cell20.leafHi ⟨2, by decide⟩ i))
    (fun i => halfQ (CT755Cell20.leafLo ⟨2, by decide⟩ i)
      (CT755Cell20.leafHi ⟨2, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3578 (main, cell 20 pos 3): `deltaX > 0` on the leaf box. -/
theorem dxp_3578 (x : Fin 6 → ℝ)
    (hx : (CT755Cell20.leafB ⟨3, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell20.leafLo ⟨3, by decide⟩ i)
      (CT755Cell20.leafHi ⟨3, by decide⟩ i))
    (fun i => halfQ (CT755Cell20.leafLo ⟨3, by decide⟩ i)
      (CT755Cell20.leafHi ⟨3, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3579 (main, cell 20 pos 4): `deltaX > 0` on the leaf box. -/
theorem dxp_3579 (x : Fin 6 → ℝ)
    (hx : (CT755Cell20.leafB ⟨4, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell20.leafLo ⟨4, by decide⟩ i)
      (CT755Cell20.leafHi ⟨4, by decide⟩ i))
    (fun i => halfQ (CT755Cell20.leafLo ⟨4, by decide⟩ i)
      (CT755Cell20.leafHi ⟨4, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3580 (main, cell 20 pos 5): `deltaX > 0` on the leaf box. -/
theorem dxp_3580 (x : Fin 6 → ℝ)
    (hx : (CT755Cell20.leafB ⟨5, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell20.leafLo ⟨5, by decide⟩ i)
      (CT755Cell20.leafHi ⟨5, by decide⟩ i))
    (fun i => halfQ (CT755Cell20.leafLo ⟨5, by decide⟩ i)
      (CT755Cell20.leafHi ⟨5, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3581 (main, cell 20 pos 6): `deltaX > 0` on the leaf box. -/
theorem dxp_3581 (x : Fin 6 → ℝ)
    (hx : (CT755Cell20.leafB ⟨6, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell20.leafLo ⟨6, by decide⟩ i)
      (CT755Cell20.leafHi ⟨6, by decide⟩ i))
    (fun i => halfQ (CT755Cell20.leafLo ⟨6, by decide⟩ i)
      (CT755Cell20.leafHi ⟨6, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3582 (main, cell 20 pos 7): `deltaX > 0` on the leaf box. -/
theorem dxp_3582 (x : Fin 6 → ℝ)
    (hx : (CT755Cell20.leafB ⟨7, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell20.leafLo ⟨7, by decide⟩ i)
      (CT755Cell20.leafHi ⟨7, by decide⟩ i))
    (fun i => halfQ (CT755Cell20.leafLo ⟨7, by decide⟩ i)
      (CT755Cell20.leafHi ⟨7, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3583 (main, cell 20 pos 8): `deltaX > 0` on the leaf box. -/
theorem dxp_3583 (x : Fin 6 → ℝ)
    (hx : (CT755Cell20.leafB ⟨8, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell20.leafLo ⟨8, by decide⟩ i)
      (CT755Cell20.leafHi ⟨8, by decide⟩ i))
    (fun i => halfQ (CT755Cell20.leafLo ⟨8, by decide⟩ i)
      (CT755Cell20.leafHi ⟨8, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3584 (main, cell 20 pos 9): `deltaX > 0` on the leaf box. -/
theorem dxp_3584 (x : Fin 6 → ℝ)
    (hx : (CT755Cell20.leafB ⟨9, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell20.leafLo ⟨9, by decide⟩ i)
      (CT755Cell20.leafHi ⟨9, by decide⟩ i))
    (fun i => halfQ (CT755Cell20.leafLo ⟨9, by decide⟩ i)
      (CT755Cell20.leafHi ⟨9, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3585 (main, cell 20 pos 10): `deltaX > 0` on the leaf box. -/
theorem dxp_3585 (x : Fin 6 → ℝ)
    (hx : (CT755Cell20.leafB ⟨10, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell20.leafLo ⟨10, by decide⟩ i)
      (CT755Cell20.leafHi ⟨10, by decide⟩ i))
    (fun i => halfQ (CT755Cell20.leafLo ⟨10, by decide⟩ i)
      (CT755Cell20.leafHi ⟨10, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3586 (main, cell 20 pos 11): `deltaX > 0` on the leaf box. -/
theorem dxp_3586 (x : Fin 6 → ℝ)
    (hx : (CT755Cell20.leafB ⟨11, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell20.leafLo ⟨11, by decide⟩ i)
      (CT755Cell20.leafHi ⟨11, by decide⟩ i))
    (fun i => halfQ (CT755Cell20.leafLo ⟨11, by decide⟩ i)
      (CT755Cell20.leafHi ⟨11, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3587 (main, cell 20 pos 12): `deltaX > 0` on the leaf box. -/
theorem dxp_3587 (x : Fin 6 → ℝ)
    (hx : (CT755Cell20.leafB ⟨12, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell20.leafLo ⟨12, by decide⟩ i)
      (CT755Cell20.leafHi ⟨12, by decide⟩ i))
    (fun i => halfQ (CT755Cell20.leafLo ⟨12, by decide⟩ i)
      (CT755Cell20.leafHi ⟨12, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3588 (main, cell 20 pos 13): `deltaX > 0` on the leaf box. -/
theorem dxp_3588 (x : Fin 6 → ℝ)
    (hx : (CT755Cell20.leafB ⟨13, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell20.leafLo ⟨13, by decide⟩ i)
      (CT755Cell20.leafHi ⟨13, by decide⟩ i))
    (fun i => halfQ (CT755Cell20.leafLo ⟨13, by decide⟩ i)
      (CT755Cell20.leafHi ⟨13, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3589 (main, cell 20 pos 14): `deltaX > 0` on the leaf box. -/
theorem dxp_3589 (x : Fin 6 → ℝ)
    (hx : (CT755Cell20.leafB ⟨14, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell20.leafLo ⟨14, by decide⟩ i)
      (CT755Cell20.leafHi ⟨14, by decide⟩ i))
    (fun i => halfQ (CT755Cell20.leafLo ⟨14, by decide⟩ i)
      (CT755Cell20.leafHi ⟨14, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3590 (main, cell 20 pos 15): `deltaX > 0` on the leaf box. -/
theorem dxp_3590 (x : Fin 6 → ℝ)
    (hx : (CT755Cell20.leafB ⟨15, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell20.leafLo ⟨15, by decide⟩ i)
      (CT755Cell20.leafHi ⟨15, by decide⟩ i))
    (fun i => halfQ (CT755Cell20.leafLo ⟨15, by decide⟩ i)
      (CT755Cell20.leafHi ⟨15, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3591 (main, cell 20 pos 16): `deltaX > 0` on the leaf box. -/
theorem dxp_3591 (x : Fin 6 → ℝ)
    (hx : (CT755Cell20.leafB ⟨16, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell20.leafLo ⟨16, by decide⟩ i)
      (CT755Cell20.leafHi ⟨16, by decide⟩ i))
    (fun i => halfQ (CT755Cell20.leafLo ⟨16, by decide⟩ i)
      (CT755Cell20.leafHi ⟨16, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3592 (main, cell 20 pos 17): `deltaX > 0` on the leaf box. -/
theorem dxp_3592 (x : Fin 6 → ℝ)
    (hx : (CT755Cell20.leafB ⟨17, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell20.leafLo ⟨17, by decide⟩ i)
      (CT755Cell20.leafHi ⟨17, by decide⟩ i))
    (fun i => halfQ (CT755Cell20.leafLo ⟨17, by decide⟩ i)
      (CT755Cell20.leafHi ⟨17, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3593 (main, cell 20 pos 18): `deltaX > 0` on the leaf box. -/
theorem dxp_3593 (x : Fin 6 → ℝ)
    (hx : (CT755Cell20.leafB ⟨18, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell20.leafLo ⟨18, by decide⟩ i)
      (CT755Cell20.leafHi ⟨18, by decide⟩ i))
    (fun i => halfQ (CT755Cell20.leafLo ⟨18, by decide⟩ i)
      (CT755Cell20.leafHi ⟨18, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3594 (main, cell 20 pos 19): `deltaX > 0` on the leaf box. -/
theorem dxp_3594 (x : Fin 6 → ℝ)
    (hx : (CT755Cell20.leafB ⟨19, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell20.leafLo ⟨19, by decide⟩ i)
      (CT755Cell20.leafHi ⟨19, by decide⟩ i))
    (fun i => halfQ (CT755Cell20.leafLo ⟨19, by decide⟩ i)
      (CT755Cell20.leafHi ⟨19, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3595 (main, cell 20 pos 20): `deltaX > 0` on the leaf box. -/
theorem dxp_3595 (x : Fin 6 → ℝ)
    (hx : (CT755Cell20.leafB ⟨20, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell20.leafLo ⟨20, by decide⟩ i)
      (CT755Cell20.leafHi ⟨20, by decide⟩ i))
    (fun i => halfQ (CT755Cell20.leafLo ⟨20, by decide⟩ i)
      (CT755Cell20.leafHi ⟨20, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3596 (main, cell 20 pos 21): `deltaX > 0` on the leaf box. -/
theorem dxp_3596 (x : Fin 6 → ℝ)
    (hx : (CT755Cell20.leafB ⟨21, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell20.leafLo ⟨21, by decide⟩ i)
      (CT755Cell20.leafHi ⟨21, by decide⟩ i))
    (fun i => halfQ (CT755Cell20.leafLo ⟨21, by decide⟩ i)
      (CT755Cell20.leafHi ⟨21, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3597 (main, cell 20 pos 22): `deltaX > 0` on the leaf box. -/
theorem dxp_3597 (x : Fin 6 → ℝ)
    (hx : (CT755Cell20.leafB ⟨22, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell20.leafLo ⟨22, by decide⟩ i)
      (CT755Cell20.leafHi ⟨22, by decide⟩ i))
    (fun i => halfQ (CT755Cell20.leafLo ⟨22, by decide⟩ i)
      (CT755Cell20.leafHi ⟨22, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3598 (main, cell 20 pos 23): `deltaX > 0` on the leaf box. -/
theorem dxp_3598 (x : Fin 6 → ℝ)
    (hx : (CT755Cell20.leafB ⟨23, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell20.leafLo ⟨23, by decide⟩ i)
      (CT755Cell20.leafHi ⟨23, by decide⟩ i))
    (fun i => halfQ (CT755Cell20.leafLo ⟨23, by decide⟩ i)
      (CT755Cell20.leafHi ⟨23, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3599 (main, cell 20 pos 24): `deltaX > 0` on the leaf box. -/
theorem dxp_3599 (x : Fin 6 → ℝ)
    (hx : (CT755Cell20.leafB ⟨24, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell20.leafLo ⟨24, by decide⟩ i)
      (CT755Cell20.leafHi ⟨24, by decide⟩ i))
    (fun i => halfQ (CT755Cell20.leafLo ⟨24, by decide⟩ i)
      (CT755Cell20.leafHi ⟨24, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3600 (main, cell 20 pos 25): `deltaX > 0` on the leaf box. -/
theorem dxp_3600 (x : Fin 6 → ℝ)
    (hx : (CT755Cell20.leafB ⟨25, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell20.leafLo ⟨25, by decide⟩ i)
      (CT755Cell20.leafHi ⟨25, by decide⟩ i))
    (fun i => halfQ (CT755Cell20.leafLo ⟨25, by decide⟩ i)
      (CT755Cell20.leafHi ⟨25, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3601 (main, cell 20 pos 26): `deltaX > 0` on the leaf box. -/
theorem dxp_3601 (x : Fin 6 → ℝ)
    (hx : (CT755Cell20.leafB ⟨26, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell20.leafLo ⟨26, by decide⟩ i)
      (CT755Cell20.leafHi ⟨26, by decide⟩ i))
    (fun i => halfQ (CT755Cell20.leafLo ⟨26, by decide⟩ i)
      (CT755Cell20.leafHi ⟨26, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3602 (main, cell 20 pos 27): `deltaX > 0` on the leaf box. -/
theorem dxp_3602 (x : Fin 6 → ℝ)
    (hx : (CT755Cell20.leafB ⟨27, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell20.leafLo ⟨27, by decide⟩ i)
      (CT755Cell20.leafHi ⟨27, by decide⟩ i))
    (fun i => halfQ (CT755Cell20.leafLo ⟨27, by decide⟩ i)
      (CT755Cell20.leafHi ⟨27, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3603 (main, cell 20 pos 28): `deltaX > 0` on the leaf box. -/
theorem dxp_3603 (x : Fin 6 → ℝ)
    (hx : (CT755Cell20.leafB ⟨28, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell20.leafLo ⟨28, by decide⟩ i)
      (CT755Cell20.leafHi ⟨28, by decide⟩ i))
    (fun i => halfQ (CT755Cell20.leafLo ⟨28, by decide⟩ i)
      (CT755Cell20.leafHi ⟨28, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3604 (main, cell 20 pos 29): `deltaX > 0` on the leaf box. -/
theorem dxp_3604 (x : Fin 6 → ℝ)
    (hx : (CT755Cell20.leafB ⟨29, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell20.leafLo ⟨29, by decide⟩ i)
      (CT755Cell20.leafHi ⟨29, by decide⟩ i))
    (fun i => halfQ (CT755Cell20.leafLo ⟨29, by decide⟩ i)
      (CT755Cell20.leafHi ⟨29, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3605 (main, cell 20 pos 30): `deltaX > 0` on the leaf box. -/
theorem dxp_3605 (x : Fin 6 → ℝ)
    (hx : (CT755Cell20.leafB ⟨30, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell20.leafLo ⟨30, by decide⟩ i)
      (CT755Cell20.leafHi ⟨30, by decide⟩ i))
    (fun i => halfQ (CT755Cell20.leafLo ⟨30, by decide⟩ i)
      (CT755Cell20.leafHi ⟨30, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3606 (main, cell 20 pos 31): `deltaX > 0` on the leaf box. -/
theorem dxp_3606 (x : Fin 6 → ℝ)
    (hx : (CT755Cell20.leafB ⟨31, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell20.leafLo ⟨31, by decide⟩ i)
      (CT755Cell20.leafHi ⟨31, by decide⟩ i))
    (fun i => halfQ (CT755Cell20.leafLo ⟨31, by decide⟩ i)
      (CT755Cell20.leafHi ⟨31, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3607 (main, cell 20 pos 32): `deltaX > 0` on the leaf box. -/
theorem dxp_3607 (x : Fin 6 → ℝ)
    (hx : (CT755Cell20.leafB ⟨32, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell20.leafLo ⟨32, by decide⟩ i)
      (CT755Cell20.leafHi ⟨32, by decide⟩ i))
    (fun i => halfQ (CT755Cell20.leafLo ⟨32, by decide⟩ i)
      (CT755Cell20.leafHi ⟨32, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3608 (main, cell 20 pos 33): `deltaX > 0` on the leaf box. -/
theorem dxp_3608 (x : Fin 6 → ℝ)
    (hx : (CT755Cell20.leafB ⟨33, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell20.leafLo ⟨33, by decide⟩ i)
      (CT755Cell20.leafHi ⟨33, by decide⟩ i))
    (fun i => halfQ (CT755Cell20.leafLo ⟨33, by decide⟩ i)
      (CT755Cell20.leafHi ⟨33, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3610 (main, cell 20 pos 35): `deltaX > 0` on the leaf box. -/
theorem dxp_3610 (x : Fin 6 → ℝ)
    (hx : (CT755Cell20.leafB ⟨35, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell20.leafLo ⟨35, by decide⟩ i)
      (CT755Cell20.leafHi ⟨35, by decide⟩ i))
    (fun i => halfQ (CT755Cell20.leafLo ⟨35, by decide⟩ i)
      (CT755Cell20.leafHi ⟨35, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3611 (main, cell 20 pos 36): `deltaX > 0` on the leaf box. -/
theorem dxp_3611 (x : Fin 6 → ℝ)
    (hx : (CT755Cell20.leafB ⟨36, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell20.leafLo ⟨36, by decide⟩ i)
      (CT755Cell20.leafHi ⟨36, by decide⟩ i))
    (fun i => halfQ (CT755Cell20.leafLo ⟨36, by decide⟩ i)
      (CT755Cell20.leafHi ⟨36, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3612 (main, cell 20 pos 37): `deltaX > 0` on the leaf box. -/
theorem dxp_3612 (x : Fin 6 → ℝ)
    (hx : (CT755Cell20.leafB ⟨37, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell20.leafLo ⟨37, by decide⟩ i)
      (CT755Cell20.leafHi ⟨37, by decide⟩ i))
    (fun i => halfQ (CT755Cell20.leafLo ⟨37, by decide⟩ i)
      (CT755Cell20.leafHi ⟨37, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3613 (main, cell 20 pos 38): `deltaX > 0` on the leaf box. -/
theorem dxp_3613 (x : Fin 6 → ℝ)
    (hx : (CT755Cell20.leafB ⟨38, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell20.leafLo ⟨38, by decide⟩ i)
      (CT755Cell20.leafHi ⟨38, by decide⟩ i))
    (fun i => halfQ (CT755Cell20.leafLo ⟨38, by decide⟩ i)
      (CT755Cell20.leafHi ⟨38, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3614 (main, cell 20 pos 39): `deltaX > 0` on the leaf box. -/
theorem dxp_3614 (x : Fin 6 → ℝ)
    (hx : (CT755Cell20.leafB ⟨39, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell20.leafLo ⟨39, by decide⟩ i)
      (CT755Cell20.leafHi ⟨39, by decide⟩ i))
    (fun i => halfQ (CT755Cell20.leafLo ⟨39, by decide⟩ i)
      (CT755Cell20.leafHi ⟨39, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3615 (main, cell 20 pos 40): `deltaX > 0` on the leaf box. -/
theorem dxp_3615 (x : Fin 6 → ℝ)
    (hx : (CT755Cell20.leafB ⟨40, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell20.leafLo ⟨40, by decide⟩ i)
      (CT755Cell20.leafHi ⟨40, by decide⟩ i))
    (fun i => halfQ (CT755Cell20.leafLo ⟨40, by decide⟩ i)
      (CT755Cell20.leafHi ⟨40, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3616 (main, cell 20 pos 41): `deltaX > 0` on the leaf box. -/
theorem dxp_3616 (x : Fin 6 → ℝ)
    (hx : (CT755Cell20.leafB ⟨41, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell20.leafLo ⟨41, by decide⟩ i)
      (CT755Cell20.leafHi ⟨41, by decide⟩ i))
    (fun i => halfQ (CT755Cell20.leafLo ⟨41, by decide⟩ i)
      (CT755Cell20.leafHi ⟨41, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3617 (main, cell 20 pos 42): `deltaX > 0` on the leaf box. -/
theorem dxp_3617 (x : Fin 6 → ℝ)
    (hx : (CT755Cell20.leafB ⟨42, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell20.leafLo ⟨42, by decide⟩ i)
      (CT755Cell20.leafHi ⟨42, by decide⟩ i))
    (fun i => halfQ (CT755Cell20.leafLo ⟨42, by decide⟩ i)
      (CT755Cell20.leafHi ⟨42, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3619 (main, cell 20 pos 44): `deltaX > 0` on the leaf box. -/
theorem dxp_3619 (x : Fin 6 → ℝ)
    (hx : (CT755Cell20.leafB ⟨44, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell20.leafLo ⟨44, by decide⟩ i)
      (CT755Cell20.leafHi ⟨44, by decide⟩ i))
    (fun i => halfQ (CT755Cell20.leafLo ⟨44, by decide⟩ i)
      (CT755Cell20.leafHi ⟨44, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3620 (main, cell 20 pos 45): `deltaX > 0` on the leaf box. -/
theorem dxp_3620 (x : Fin 6 → ℝ)
    (hx : (CT755Cell20.leafB ⟨45, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell20.leafLo ⟨45, by decide⟩ i)
      (CT755Cell20.leafHi ⟨45, by decide⟩ i))
    (fun i => halfQ (CT755Cell20.leafLo ⟨45, by decide⟩ i)
      (CT755Cell20.leafHi ⟨45, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3621 (main, cell 20 pos 46): `deltaX > 0` on the leaf box. -/
theorem dxp_3621 (x : Fin 6 → ℝ)
    (hx : (CT755Cell20.leafB ⟨46, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell20.leafLo ⟨46, by decide⟩ i)
      (CT755Cell20.leafHi ⟨46, by decide⟩ i))
    (fun i => halfQ (CT755Cell20.leafLo ⟨46, by decide⟩ i)
      (CT755Cell20.leafHi ⟨46, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3622 (main, cell 20 pos 47): `deltaX > 0` on the leaf box. -/
theorem dxp_3622 (x : Fin 6 → ℝ)
    (hx : (CT755Cell20.leafB ⟨47, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell20.leafLo ⟨47, by decide⟩ i)
      (CT755Cell20.leafHi ⟨47, by decide⟩ i))
    (fun i => halfQ (CT755Cell20.leafLo ⟨47, by decide⟩ i)
      (CT755Cell20.leafHi ⟨47, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3623 (main, cell 20 pos 48): `deltaX > 0` on the leaf box. -/
theorem dxp_3623 (x : Fin 6 → ℝ)
    (hx : (CT755Cell20.leafB ⟨48, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell20.leafLo ⟨48, by decide⟩ i)
      (CT755Cell20.leafHi ⟨48, by decide⟩ i))
    (fun i => halfQ (CT755Cell20.leafLo ⟨48, by decide⟩ i)
      (CT755Cell20.leafHi ⟨48, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3624 (main, cell 20 pos 49): `deltaX > 0` on the leaf box. -/
theorem dxp_3624 (x : Fin 6 → ℝ)
    (hx : (CT755Cell20.leafB ⟨49, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell20.leafLo ⟨49, by decide⟩ i)
      (CT755Cell20.leafHi ⟨49, by decide⟩ i))
    (fun i => halfQ (CT755Cell20.leafLo ⟨49, by decide⟩ i)
      (CT755Cell20.leafHi ⟨49, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3625 (main, cell 20 pos 50): `deltaX > 0` on the leaf box. -/
theorem dxp_3625 (x : Fin 6 → ℝ)
    (hx : (CT755Cell20.leafB ⟨50, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell20.leafLo ⟨50, by decide⟩ i)
      (CT755Cell20.leafHi ⟨50, by decide⟩ i))
    (fun i => halfQ (CT755Cell20.leafLo ⟨50, by decide⟩ i)
      (CT755Cell20.leafHi ⟨50, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3626 (main, cell 20 pos 51): `deltaX > 0` on the leaf box. -/
theorem dxp_3626 (x : Fin 6 → ℝ)
    (hx : (CT755Cell20.leafB ⟨51, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell20.leafLo ⟨51, by decide⟩ i)
      (CT755Cell20.leafHi ⟨51, by decide⟩ i))
    (fun i => halfQ (CT755Cell20.leafLo ⟨51, by decide⟩ i)
      (CT755Cell20.leafHi ⟨51, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3627 (main, cell 20 pos 52): `deltaX > 0` on the leaf box. -/
theorem dxp_3627 (x : Fin 6 → ℝ)
    (hx : (CT755Cell20.leafB ⟨52, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell20.leafLo ⟨52, by decide⟩ i)
      (CT755Cell20.leafHi ⟨52, by decide⟩ i))
    (fun i => halfQ (CT755Cell20.leafLo ⟨52, by decide⟩ i)
      (CT755Cell20.leafHi ⟨52, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3628 (main, cell 20 pos 53): `deltaX > 0` on the leaf box. -/
theorem dxp_3628 (x : Fin 6 → ℝ)
    (hx : (CT755Cell20.leafB ⟨53, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell20.leafLo ⟨53, by decide⟩ i)
      (CT755Cell20.leafHi ⟨53, by decide⟩ i))
    (fun i => halfQ (CT755Cell20.leafLo ⟨53, by decide⟩ i)
      (CT755Cell20.leafHi ⟨53, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3630 (main, cell 20 pos 55): `deltaX > 0` on the leaf box. -/
theorem dxp_3630 (x : Fin 6 → ℝ)
    (hx : (CT755Cell20.leafB ⟨55, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell20.leafLo ⟨55, by decide⟩ i)
      (CT755Cell20.leafHi ⟨55, by decide⟩ i))
    (fun i => halfQ (CT755Cell20.leafLo ⟨55, by decide⟩ i)
      (CT755Cell20.leafHi ⟨55, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3631 (main, cell 20 pos 56): `deltaX > 0` on the leaf box. -/
theorem dxp_3631 (x : Fin 6 → ℝ)
    (hx : (CT755Cell20.leafB ⟨56, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell20.leafLo ⟨56, by decide⟩ i)
      (CT755Cell20.leafHi ⟨56, by decide⟩ i))
    (fun i => halfQ (CT755Cell20.leafLo ⟨56, by decide⟩ i)
      (CT755Cell20.leafHi ⟨56, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3632 (main, cell 20 pos 57): `deltaX > 0` on the leaf box. -/
theorem dxp_3632 (x : Fin 6 → ℝ)
    (hx : (CT755Cell20.leafB ⟨57, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell20.leafLo ⟨57, by decide⟩ i)
      (CT755Cell20.leafHi ⟨57, by decide⟩ i))
    (fun i => halfQ (CT755Cell20.leafLo ⟨57, by decide⟩ i)
      (CT755Cell20.leafHi ⟨57, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3633 (main, cell 20 pos 58): `deltaX > 0` on the leaf box. -/
theorem dxp_3633 (x : Fin 6 → ℝ)
    (hx : (CT755Cell20.leafB ⟨58, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell20.leafLo ⟨58, by decide⟩ i)
      (CT755Cell20.leafHi ⟨58, by decide⟩ i))
    (fun i => halfQ (CT755Cell20.leafLo ⟨58, by decide⟩ i)
      (CT755Cell20.leafHi ⟨58, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3634 (main, cell 20 pos 59): `deltaX > 0` on the leaf box. -/
theorem dxp_3634 (x : Fin 6 → ℝ)
    (hx : (CT755Cell20.leafB ⟨59, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell20.leafLo ⟨59, by decide⟩ i)
      (CT755Cell20.leafHi ⟨59, by decide⟩ i))
    (fun i => halfQ (CT755Cell20.leafLo ⟨59, by decide⟩ i)
      (CT755Cell20.leafHi ⟨59, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3635 (main, cell 20 pos 60): `deltaX > 0` on the leaf box. -/
theorem dxp_3635 (x : Fin 6 → ℝ)
    (hx : (CT755Cell20.leafB ⟨60, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell20.leafLo ⟨60, by decide⟩ i)
      (CT755Cell20.leafHi ⟨60, by decide⟩ i))
    (fun i => halfQ (CT755Cell20.leafLo ⟨60, by decide⟩ i)
      (CT755Cell20.leafHi ⟨60, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3636 (main, cell 20 pos 61): `deltaX > 0` on the leaf box. -/
theorem dxp_3636 (x : Fin 6 → ℝ)
    (hx : (CT755Cell20.leafB ⟨61, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell20.leafLo ⟨61, by decide⟩ i)
      (CT755Cell20.leafHi ⟨61, by decide⟩ i))
    (fun i => halfQ (CT755Cell20.leafLo ⟨61, by decide⟩ i)
      (CT755Cell20.leafHi ⟨61, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3637 (main, cell 20 pos 62): `deltaX > 0` on the leaf box. -/
theorem dxp_3637 (x : Fin 6 → ℝ)
    (hx : (CT755Cell20.leafB ⟨62, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell20.leafLo ⟨62, by decide⟩ i)
      (CT755Cell20.leafHi ⟨62, by decide⟩ i))
    (fun i => halfQ (CT755Cell20.leafLo ⟨62, by decide⟩ i)
      (CT755Cell20.leafHi ⟨62, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3638 (main, cell 20 pos 63): `deltaX > 0` on the leaf box. -/
theorem dxp_3638 (x : Fin 6 → ℝ)
    (hx : (CT755Cell20.leafB ⟨63, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell20.leafLo ⟨63, by decide⟩ i)
      (CT755Cell20.leafHi ⟨63, by decide⟩ i))
    (fun i => halfQ (CT755Cell20.leafLo ⟨63, by decide⟩ i)
      (CT755Cell20.leafHi ⟨63, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3639 (main, cell 20 pos 64): `deltaX > 0` on the leaf box. -/
theorem dxp_3639 (x : Fin 6 → ℝ)
    (hx : (CT755Cell20.leafB ⟨64, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell20.leafLo ⟨64, by decide⟩ i)
      (CT755Cell20.leafHi ⟨64, by decide⟩ i))
    (fun i => halfQ (CT755Cell20.leafLo ⟨64, by decide⟩ i)
      (CT755Cell20.leafHi ⟨64, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3640 (main, cell 20 pos 65): `deltaX > 0` on the leaf box. -/
theorem dxp_3640 (x : Fin 6 → ℝ)
    (hx : (CT755Cell20.leafB ⟨65, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell20.leafLo ⟨65, by decide⟩ i)
      (CT755Cell20.leafHi ⟨65, by decide⟩ i))
    (fun i => halfQ (CT755Cell20.leafLo ⟨65, by decide⟩ i)
      (CT755Cell20.leafHi ⟨65, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3641 (main, cell 20 pos 66): `deltaX > 0` on the leaf box. -/
theorem dxp_3641 (x : Fin 6 → ℝ)
    (hx : (CT755Cell20.leafB ⟨66, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell20.leafLo ⟨66, by decide⟩ i)
      (CT755Cell20.leafHi ⟨66, by decide⟩ i))
    (fun i => halfQ (CT755Cell20.leafLo ⟨66, by decide⟩ i)
      (CT755Cell20.leafHi ⟨66, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3642 (main, cell 20 pos 67): `deltaX > 0` on the leaf box. -/
theorem dxp_3642 (x : Fin 6 → ℝ)
    (hx : (CT755Cell20.leafB ⟨67, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell20.leafLo ⟨67, by decide⟩ i)
      (CT755Cell20.leafHi ⟨67, by decide⟩ i))
    (fun i => halfQ (CT755Cell20.leafLo ⟨67, by decide⟩ i)
      (CT755Cell20.leafHi ⟨67, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3644 (main, cell 20 pos 69): `deltaX > 0` on the leaf box. -/
theorem dxp_3644 (x : Fin 6 → ℝ)
    (hx : (CT755Cell20.leafB ⟨69, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell20.leafLo ⟨69, by decide⟩ i)
      (CT755Cell20.leafHi ⟨69, by decide⟩ i))
    (fun i => halfQ (CT755Cell20.leafLo ⟨69, by decide⟩ i)
      (CT755Cell20.leafHi ⟨69, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3645 (main, cell 20 pos 70): `deltaX > 0` on the leaf box. -/
theorem dxp_3645 (x : Fin 6 → ℝ)
    (hx : (CT755Cell20.leafB ⟨70, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell20.leafLo ⟨70, by decide⟩ i)
      (CT755Cell20.leafHi ⟨70, by decide⟩ i))
    (fun i => halfQ (CT755Cell20.leafLo ⟨70, by decide⟩ i)
      (CT755Cell20.leafHi ⟨70, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3646 (main, cell 20 pos 71): `deltaX > 0` on the leaf box. -/
theorem dxp_3646 (x : Fin 6 → ℝ)
    (hx : (CT755Cell20.leafB ⟨71, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell20.leafLo ⟨71, by decide⟩ i)
      (CT755Cell20.leafHi ⟨71, by decide⟩ i))
    (fun i => halfQ (CT755Cell20.leafLo ⟨71, by decide⟩ i)
      (CT755Cell20.leafHi ⟨71, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3647 (main, cell 20 pos 72): `deltaX > 0` on the leaf box. -/
theorem dxp_3647 (x : Fin 6 → ℝ)
    (hx : (CT755Cell20.leafB ⟨72, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell20.leafLo ⟨72, by decide⟩ i)
      (CT755Cell20.leafHi ⟨72, by decide⟩ i))
    (fun i => halfQ (CT755Cell20.leafLo ⟨72, by decide⟩ i)
      (CT755Cell20.leafHi ⟨72, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3648 (main, cell 20 pos 73): `deltaX > 0` on the leaf box. -/
theorem dxp_3648 (x : Fin 6 → ℝ)
    (hx : (CT755Cell20.leafB ⟨73, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell20.leafLo ⟨73, by decide⟩ i)
      (CT755Cell20.leafHi ⟨73, by decide⟩ i))
    (fun i => halfQ (CT755Cell20.leafLo ⟨73, by decide⟩ i)
      (CT755Cell20.leafHi ⟨73, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3649 (main, cell 20 pos 74): `deltaX > 0` on the leaf box. -/
theorem dxp_3649 (x : Fin 6 → ℝ)
    (hx : (CT755Cell20.leafB ⟨74, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell20.leafLo ⟨74, by decide⟩ i)
      (CT755Cell20.leafHi ⟨74, by decide⟩ i))
    (fun i => halfQ (CT755Cell20.leafLo ⟨74, by decide⟩ i)
      (CT755Cell20.leafHi ⟨74, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3650 (main, cell 20 pos 75): `deltaX > 0` on the leaf box. -/
theorem dxp_3650 (x : Fin 6 → ℝ)
    (hx : (CT755Cell20.leafB ⟨75, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell20.leafLo ⟨75, by decide⟩ i)
      (CT755Cell20.leafHi ⟨75, by decide⟩ i))
    (fun i => halfQ (CT755Cell20.leafLo ⟨75, by decide⟩ i)
      (CT755Cell20.leafHi ⟨75, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3651 (main, cell 20 pos 76): `deltaX > 0` on the leaf box. -/
theorem dxp_3651 (x : Fin 6 → ℝ)
    (hx : (CT755Cell20.leafB ⟨76, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell20.leafLo ⟨76, by decide⟩ i)
      (CT755Cell20.leafHi ⟨76, by decide⟩ i))
    (fun i => halfQ (CT755Cell20.leafLo ⟨76, by decide⟩ i)
      (CT755Cell20.leafHi ⟨76, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- The cell leaves as one dispatch. -/
theorem all_leaves (j : Fin 77) : ∀ x : Fin 6 → ℝ,
    (CT755Cell20.leafB j).mem x → SB755.P x := by
  intro x hx
  fin_cases j
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell20.leafLo ⟨0, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨0, by decide⟩ i)
        (hx i).1)
      (dxp_3575 x hx)
      (P2LmainB64.L3575.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell20.leafLo ⟨1, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨1, by decide⟩ i)
        (hx i).1)
      (dxp_3576 x hx)
      (P2LmainB64.L3576.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell20.leafLo ⟨2, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨2, by decide⟩ i)
        (hx i).1)
      (dxp_3577 x hx)
      (P2LmainB64.L3577.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell20.leafLo ⟨3, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨3, by decide⟩ i)
        (hx i).1)
      (dxp_3578 x hx)
      (P2LmainB64.L3578.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell20.leafLo ⟨4, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨4, by decide⟩ i)
        (hx i).1)
      (dxp_3579 x hx)
      (P2LmainB64.L3579.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell20.leafLo ⟨5, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨5, by decide⟩ i)
        (hx i).1)
      (dxp_3580 x hx)
      (P2LmainB64.L3580.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell20.leafLo ⟨6, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨6, by decide⟩ i)
        (hx i).1)
      (dxp_3581 x hx)
      (P2LmainB64.L3581.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell20.leafLo ⟨7, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨7, by decide⟩ i)
        (hx i).1)
      (dxp_3582 x hx)
      (P2LmainB64.L3582.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell20.leafLo ⟨8, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨8, by decide⟩ i)
        (hx i).1)
      (dxp_3583 x hx)
      (P2LmainB64.L3583.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell20.leafLo ⟨9, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨9, by decide⟩ i)
        (hx i).1)
      (dxp_3584 x hx)
      (P2LmainB64.L3584.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell20.leafLo ⟨10, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨10, by decide⟩ i)
        (hx i).1)
      (dxp_3585 x hx)
      (P2LmainB64.L3585.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell20.leafLo ⟨11, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨11, by decide⟩ i)
        (hx i).1)
      (dxp_3586 x hx)
      (P2LmainB64.L3586.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell20.leafLo ⟨12, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨12, by decide⟩ i)
        (hx i).1)
      (dxp_3587 x hx)
      (P2LmainB64.L3587.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell20.leafLo ⟨13, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨13, by decide⟩ i)
        (hx i).1)
      (dxp_3588 x hx)
      (P2LmainB64.L3588.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell20.leafLo ⟨14, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨14, by decide⟩ i)
        (hx i).1)
      (dxp_3589 x hx)
      (P2LmainB64.L3589.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell20.leafLo ⟨15, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨15, by decide⟩ i)
        (hx i).1)
      (dxp_3590 x hx)
      (P2LmainB64.L3590.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell20.leafLo ⟨16, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨16, by decide⟩ i)
        (hx i).1)
      (dxp_3591 x hx)
      (P2LmainB64.L3591.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell20.leafLo ⟨17, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨17, by decide⟩ i)
        (hx i).1)
      (dxp_3592 x hx)
      (P2LmainB64.L3592.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell20.leafLo ⟨18, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨18, by decide⟩ i)
        (hx i).1)
      (dxp_3593 x hx)
      (P2LmainB64.L3593.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell20.leafLo ⟨19, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨19, by decide⟩ i)
        (hx i).1)
      (dxp_3594 x hx)
      (P2LmainB64.L3594.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell20.leafLo ⟨20, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨20, by decide⟩ i)
        (hx i).1)
      (dxp_3595 x hx)
      (P2LmainB65.L3595.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell20.leafLo ⟨21, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨21, by decide⟩ i)
        (hx i).1)
      (dxp_3596 x hx)
      (P2LmainB65.L3596.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell20.leafLo ⟨22, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨22, by decide⟩ i)
        (hx i).1)
      (dxp_3597 x hx)
      (P2LmainB65.L3597.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell20.leafLo ⟨23, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨23, by decide⟩ i)
        (hx i).1)
      (dxp_3598 x hx)
      (P2LmainB65.L3598.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell20.leafLo ⟨24, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨24, by decide⟩ i)
        (hx i).1)
      (dxp_3599 x hx)
      (P2LmainB65.L3599.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell20.leafLo ⟨25, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨25, by decide⟩ i)
        (hx i).1)
      (dxp_3600 x hx)
      (P2LmainB65.L3600.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell20.leafLo ⟨26, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨26, by decide⟩ i)
        (hx i).1)
      (dxp_3601 x hx)
      (P2LmainB65.L3601.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell20.leafLo ⟨27, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨27, by decide⟩ i)
        (hx i).1)
      (dxp_3602 x hx)
      (P2LmainB65.L3602.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell20.leafLo ⟨28, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨28, by decide⟩ i)
        (hx i).1)
      (dxp_3603 x hx)
      (P2LmainB65.L3603.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell20.leafLo ⟨29, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨29, by decide⟩ i)
        (hx i).1)
      (dxp_3604 x hx)
      (P2LmainB65.L3604.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell20.leafLo ⟨30, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨30, by decide⟩ i)
        (hx i).1)
      (dxp_3605 x hx)
      (P2LmainB65.L3605.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell20.leafLo ⟨31, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨31, by decide⟩ i)
        (hx i).1)
      (dxp_3606 x hx)
      (P2LmainB65.L3606.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell20.leafLo ⟨32, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨32, by decide⟩ i)
        (hx i).1)
      (dxp_3607 x hx)
      (P2LmainB65.L3607.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell20.leafLo ⟨33, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨33, by decide⟩ i)
        (hx i).1)
      (dxp_3608 x hx)
      (P2LmainB65.L3608.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3609.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell20.leafLo ⟨35, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨35, by decide⟩ i)
        (hx i).1)
      (dxp_3610 x hx)
      (P2LmainB65.L3610.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell20.leafLo ⟨36, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨36, by decide⟩ i)
        (hx i).1)
      (dxp_3611 x hx)
      (P2LmainB65.L3611.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell20.leafLo ⟨37, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨37, by decide⟩ i)
        (hx i).1)
      (dxp_3612 x hx)
      (P2LmainB65.L3612.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell20.leafLo ⟨38, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨38, by decide⟩ i)
        (hx i).1)
      (dxp_3613 x hx)
      (P2LmainB65.L3613.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell20.leafLo ⟨39, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨39, by decide⟩ i)
        (hx i).1)
      (dxp_3614 x hx)
      (P2LmainB65.L3614.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell20.leafLo ⟨40, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨40, by decide⟩ i)
        (hx i).1)
      (dxp_3615 x hx)
      (P2LmainB65.L3615.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell20.leafLo ⟨41, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨41, by decide⟩ i)
        (hx i).1)
      (dxp_3616 x hx)
      (P2LmainB65.L3616.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell20.leafLo ⟨42, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨42, by decide⟩ i)
        (hx i).1)
      (dxp_3617 x hx)
      (P2LmainB65.L3617.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3618.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell20.leafLo ⟨44, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨44, by decide⟩ i)
        (hx i).1)
      (dxp_3619 x hx)
      (P2LmainB65.L3619.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell20.leafLo ⟨45, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨45, by decide⟩ i)
        (hx i).1)
      (dxp_3620 x hx)
      (P2LmainB65.L3620.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell20.leafLo ⟨46, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨46, by decide⟩ i)
        (hx i).1)
      (dxp_3621 x hx)
      (P2LmainB65.L3621.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell20.leafLo ⟨47, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨47, by decide⟩ i)
        (hx i).1)
      (dxp_3622 x hx)
      (P2LmainB66.L3622.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell20.leafLo ⟨48, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨48, by decide⟩ i)
        (hx i).1)
      (dxp_3623 x hx)
      (P2LmainB66.L3623.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell20.leafLo ⟨49, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨49, by decide⟩ i)
        (hx i).1)
      (dxp_3624 x hx)
      (P2LmainB66.L3624.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell20.leafLo ⟨50, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨50, by decide⟩ i)
        (hx i).1)
      (dxp_3625 x hx)
      (P2LmainB66.L3625.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell20.leafLo ⟨51, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨51, by decide⟩ i)
        (hx i).1)
      (dxp_3626 x hx)
      (P2LmainB66.L3626.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell20.leafLo ⟨52, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨52, by decide⟩ i)
        (hx i).1)
      (dxp_3627 x hx)
      (P2LmainB66.L3627.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell20.leafLo ⟨53, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨53, by decide⟩ i)
        (hx i).1)
      (dxp_3628 x hx)
      (P2LmainB66.L3628.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3629.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell20.leafLo ⟨55, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨55, by decide⟩ i)
        (hx i).1)
      (dxp_3630 x hx)
      (P2LmainB66.L3630.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell20.leafLo ⟨56, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨56, by decide⟩ i)
        (hx i).1)
      (dxp_3631 x hx)
      (P2LmainB66.L3631.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell20.leafLo ⟨57, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨57, by decide⟩ i)
        (hx i).1)
      (dxp_3632 x hx)
      (P2LmainB66.L3632.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell20.leafLo ⟨58, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨58, by decide⟩ i)
        (hx i).1)
      (dxp_3633 x hx)
      (P2LmainB66.L3633.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell20.leafLo ⟨59, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨59, by decide⟩ i)
        (hx i).1)
      (dxp_3634 x hx)
      (P2LmainB66.L3634.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell20.leafLo ⟨60, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨60, by decide⟩ i)
        (hx i).1)
      (dxp_3635 x hx)
      (P2LmainB66.L3635.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell20.leafLo ⟨61, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨61, by decide⟩ i)
        (hx i).1)
      (dxp_3636 x hx)
      (P2LmainB66.L3636.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell20.leafLo ⟨62, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨62, by decide⟩ i)
        (hx i).1)
      (dxp_3637 x hx)
      (P2LmainB66.L3637.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell20.leafLo ⟨63, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨63, by decide⟩ i)
        (hx i).1)
      (dxp_3638 x hx)
      (P2LmainB66.L3638.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell20.leafLo ⟨64, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨64, by decide⟩ i)
        (hx i).1)
      (dxp_3639 x hx)
      (P2LmainB66.L3639.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell20.leafLo ⟨65, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨65, by decide⟩ i)
        (hx i).1)
      (dxp_3640 x hx)
      (P2LmainB66.L3640.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell20.leafLo ⟨66, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨66, by decide⟩ i)
        (hx i).1)
      (dxp_3641 x hx)
      (P2LmainB66.L3641.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell20.leafLo ⟨67, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨67, by decide⟩ i)
        (hx i).1)
      (dxp_3642 x hx)
      (P2LmainB66.L3642.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell20.leafLo ⟨68, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨68, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L3643.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell20.leafLo ⟨69, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨69, by decide⟩ i)
        (hx i).1)
      (dxp_3644 x hx)
      (P2LmainB66.L3644.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell20.leafLo ⟨70, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨70, by decide⟩ i)
        (hx i).1)
      (dxp_3645 x hx)
      (P2LmainB66.L3645.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell20.leafLo ⟨71, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨71, by decide⟩ i)
        (hx i).1)
      (dxp_3646 x hx)
      (P2LmainB66.L3646.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell20.leafLo ⟨72, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨72, by decide⟩ i)
        (hx i).1)
      (dxp_3647 x hx)
      (P2LmainB66.L3647.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell20.leafLo ⟨73, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨73, by decide⟩ i)
        (hx i).1)
      (dxp_3648 x hx)
      (P2LmainB66.L3648.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell20.leafLo ⟨74, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨74, by decide⟩ i)
        (hx i).1)
      (dxp_3649 x hx)
      (P2LmainB67.L3649.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell20.leafLo ⟨75, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨75, by decide⟩ i)
        (hx i).1)
      (dxp_3650 x hx)
      (P2LmainB67.L3650.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell20.leafLo ⟨76, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨76, by decide⟩ i)
        (hx i).1)
      (dxp_3651 x hx)
      (P2LmainB67.L3651.target_pos x hx)

/-- **Cell cover**: the whole cell box satisfies the cover predicate. -/
theorem cell_cover (x : Fin 6 → ℝ) (hx : (SB755.cellBox 20).mem x) :
    SB755.P x :=
  CT755Cell20.coverTree_covers (fun j => all_leaves j) x hx

end

#print axioms cell_cover

end RT755Cell20
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
