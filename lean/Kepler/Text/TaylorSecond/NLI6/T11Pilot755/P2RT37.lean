/-
P2RT37 — lane `t11-222-land-w1` (2026-12-06).

Cell 37: 92 leaves (main:92).
Per-leaf disjunct dispatch + the cell cover through `CT755Cell37.coverTree`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.DeltaXTaylor
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Disj
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB140
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB141
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB142
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB143

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot755
namespace RT755Cell37

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero toQ_lt toQ_dZero)

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section

/-- Every cell leaf box has a strictly positive lower corner. -/
theorem leafLo_pos (j : Fin 92) (i : Fin 6) :
    (0 : ℚ) < ((CT755Cell37.leafLo j i).toQ) := by
  have h : (dZero.lt (CT755Cell37.leafLo j i)) = true := by
    revert j i
    decide +kernel
  have h2 := (toQ_lt dZero (CT755Cell37.leafLo j i)).mp h
  rwa [toQ_dZero] at h2

/-- Leaf 6773 (main, cell 37 pos 0): `deltaX > 0` on the leaf box. -/
theorem dxp_6773 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨0, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨0, by decide⟩ i)
      (CT755Cell37.leafHi ⟨0, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨0, by decide⟩ i)
      (CT755Cell37.leafHi ⟨0, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6774 (main, cell 37 pos 1): `deltaX > 0` on the leaf box. -/
theorem dxp_6774 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨1, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨1, by decide⟩ i)
      (CT755Cell37.leafHi ⟨1, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨1, by decide⟩ i)
      (CT755Cell37.leafHi ⟨1, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6775 (main, cell 37 pos 2): `deltaX > 0` on the leaf box. -/
theorem dxp_6775 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨2, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨2, by decide⟩ i)
      (CT755Cell37.leafHi ⟨2, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨2, by decide⟩ i)
      (CT755Cell37.leafHi ⟨2, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6776 (main, cell 37 pos 3): `deltaX > 0` on the leaf box. -/
theorem dxp_6776 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨3, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨3, by decide⟩ i)
      (CT755Cell37.leafHi ⟨3, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨3, by decide⟩ i)
      (CT755Cell37.leafHi ⟨3, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6777 (main, cell 37 pos 4): `deltaX > 0` on the leaf box. -/
theorem dxp_6777 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨4, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨4, by decide⟩ i)
      (CT755Cell37.leafHi ⟨4, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨4, by decide⟩ i)
      (CT755Cell37.leafHi ⟨4, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6778 (main, cell 37 pos 5): `deltaX > 0` on the leaf box. -/
theorem dxp_6778 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨5, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨5, by decide⟩ i)
      (CT755Cell37.leafHi ⟨5, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨5, by decide⟩ i)
      (CT755Cell37.leafHi ⟨5, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6779 (main, cell 37 pos 6): `deltaX > 0` on the leaf box. -/
theorem dxp_6779 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨6, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨6, by decide⟩ i)
      (CT755Cell37.leafHi ⟨6, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨6, by decide⟩ i)
      (CT755Cell37.leafHi ⟨6, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6780 (main, cell 37 pos 7): `deltaX > 0` on the leaf box. -/
theorem dxp_6780 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨7, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨7, by decide⟩ i)
      (CT755Cell37.leafHi ⟨7, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨7, by decide⟩ i)
      (CT755Cell37.leafHi ⟨7, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6781 (main, cell 37 pos 8): `deltaX > 0` on the leaf box. -/
theorem dxp_6781 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨8, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨8, by decide⟩ i)
      (CT755Cell37.leafHi ⟨8, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨8, by decide⟩ i)
      (CT755Cell37.leafHi ⟨8, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6782 (main, cell 37 pos 9): `deltaX > 0` on the leaf box. -/
theorem dxp_6782 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨9, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨9, by decide⟩ i)
      (CT755Cell37.leafHi ⟨9, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨9, by decide⟩ i)
      (CT755Cell37.leafHi ⟨9, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6783 (main, cell 37 pos 10): `deltaX > 0` on the leaf box. -/
theorem dxp_6783 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨10, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨10, by decide⟩ i)
      (CT755Cell37.leafHi ⟨10, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨10, by decide⟩ i)
      (CT755Cell37.leafHi ⟨10, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6784 (main, cell 37 pos 11): `deltaX > 0` on the leaf box. -/
theorem dxp_6784 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨11, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨11, by decide⟩ i)
      (CT755Cell37.leafHi ⟨11, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨11, by decide⟩ i)
      (CT755Cell37.leafHi ⟨11, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6785 (main, cell 37 pos 12): `deltaX > 0` on the leaf box. -/
theorem dxp_6785 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨12, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨12, by decide⟩ i)
      (CT755Cell37.leafHi ⟨12, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨12, by decide⟩ i)
      (CT755Cell37.leafHi ⟨12, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6786 (main, cell 37 pos 13): `deltaX > 0` on the leaf box. -/
theorem dxp_6786 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨13, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨13, by decide⟩ i)
      (CT755Cell37.leafHi ⟨13, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨13, by decide⟩ i)
      (CT755Cell37.leafHi ⟨13, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6787 (main, cell 37 pos 14): `deltaX > 0` on the leaf box. -/
theorem dxp_6787 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨14, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨14, by decide⟩ i)
      (CT755Cell37.leafHi ⟨14, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨14, by decide⟩ i)
      (CT755Cell37.leafHi ⟨14, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6788 (main, cell 37 pos 15): `deltaX > 0` on the leaf box. -/
theorem dxp_6788 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨15, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨15, by decide⟩ i)
      (CT755Cell37.leafHi ⟨15, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨15, by decide⟩ i)
      (CT755Cell37.leafHi ⟨15, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6789 (main, cell 37 pos 16): `deltaX > 0` on the leaf box. -/
theorem dxp_6789 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨16, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨16, by decide⟩ i)
      (CT755Cell37.leafHi ⟨16, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨16, by decide⟩ i)
      (CT755Cell37.leafHi ⟨16, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6790 (main, cell 37 pos 17): `deltaX > 0` on the leaf box. -/
theorem dxp_6790 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨17, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨17, by decide⟩ i)
      (CT755Cell37.leafHi ⟨17, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨17, by decide⟩ i)
      (CT755Cell37.leafHi ⟨17, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6791 (main, cell 37 pos 18): `deltaX > 0` on the leaf box. -/
theorem dxp_6791 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨18, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨18, by decide⟩ i)
      (CT755Cell37.leafHi ⟨18, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨18, by decide⟩ i)
      (CT755Cell37.leafHi ⟨18, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6792 (main, cell 37 pos 19): `deltaX > 0` on the leaf box. -/
theorem dxp_6792 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨19, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨19, by decide⟩ i)
      (CT755Cell37.leafHi ⟨19, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨19, by decide⟩ i)
      (CT755Cell37.leafHi ⟨19, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6793 (main, cell 37 pos 20): `deltaX > 0` on the leaf box. -/
theorem dxp_6793 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨20, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨20, by decide⟩ i)
      (CT755Cell37.leafHi ⟨20, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨20, by decide⟩ i)
      (CT755Cell37.leafHi ⟨20, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6794 (main, cell 37 pos 21): `deltaX > 0` on the leaf box. -/
theorem dxp_6794 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨21, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨21, by decide⟩ i)
      (CT755Cell37.leafHi ⟨21, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨21, by decide⟩ i)
      (CT755Cell37.leafHi ⟨21, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6795 (main, cell 37 pos 22): `deltaX > 0` on the leaf box. -/
theorem dxp_6795 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨22, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨22, by decide⟩ i)
      (CT755Cell37.leafHi ⟨22, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨22, by decide⟩ i)
      (CT755Cell37.leafHi ⟨22, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6796 (main, cell 37 pos 23): `deltaX > 0` on the leaf box. -/
theorem dxp_6796 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨23, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨23, by decide⟩ i)
      (CT755Cell37.leafHi ⟨23, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨23, by decide⟩ i)
      (CT755Cell37.leafHi ⟨23, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6797 (main, cell 37 pos 24): `deltaX > 0` on the leaf box. -/
theorem dxp_6797 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨24, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨24, by decide⟩ i)
      (CT755Cell37.leafHi ⟨24, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨24, by decide⟩ i)
      (CT755Cell37.leafHi ⟨24, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6798 (main, cell 37 pos 25): `deltaX > 0` on the leaf box. -/
theorem dxp_6798 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨25, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨25, by decide⟩ i)
      (CT755Cell37.leafHi ⟨25, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨25, by decide⟩ i)
      (CT755Cell37.leafHi ⟨25, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6799 (main, cell 37 pos 26): `deltaX > 0` on the leaf box. -/
theorem dxp_6799 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨26, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨26, by decide⟩ i)
      (CT755Cell37.leafHi ⟨26, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨26, by decide⟩ i)
      (CT755Cell37.leafHi ⟨26, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6800 (main, cell 37 pos 27): `deltaX > 0` on the leaf box. -/
theorem dxp_6800 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨27, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨27, by decide⟩ i)
      (CT755Cell37.leafHi ⟨27, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨27, by decide⟩ i)
      (CT755Cell37.leafHi ⟨27, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6801 (main, cell 37 pos 28): `deltaX > 0` on the leaf box. -/
theorem dxp_6801 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨28, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨28, by decide⟩ i)
      (CT755Cell37.leafHi ⟨28, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨28, by decide⟩ i)
      (CT755Cell37.leafHi ⟨28, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6802 (main, cell 37 pos 29): `deltaX > 0` on the leaf box. -/
theorem dxp_6802 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨29, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨29, by decide⟩ i)
      (CT755Cell37.leafHi ⟨29, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨29, by decide⟩ i)
      (CT755Cell37.leafHi ⟨29, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6803 (main, cell 37 pos 30): `deltaX > 0` on the leaf box. -/
theorem dxp_6803 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨30, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨30, by decide⟩ i)
      (CT755Cell37.leafHi ⟨30, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨30, by decide⟩ i)
      (CT755Cell37.leafHi ⟨30, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6804 (main, cell 37 pos 31): `deltaX > 0` on the leaf box. -/
theorem dxp_6804 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨31, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨31, by decide⟩ i)
      (CT755Cell37.leafHi ⟨31, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨31, by decide⟩ i)
      (CT755Cell37.leafHi ⟨31, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6805 (main, cell 37 pos 32): `deltaX > 0` on the leaf box. -/
theorem dxp_6805 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨32, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨32, by decide⟩ i)
      (CT755Cell37.leafHi ⟨32, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨32, by decide⟩ i)
      (CT755Cell37.leafHi ⟨32, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6806 (main, cell 37 pos 33): `deltaX > 0` on the leaf box. -/
theorem dxp_6806 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨33, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨33, by decide⟩ i)
      (CT755Cell37.leafHi ⟨33, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨33, by decide⟩ i)
      (CT755Cell37.leafHi ⟨33, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6807 (main, cell 37 pos 34): `deltaX > 0` on the leaf box. -/
theorem dxp_6807 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨34, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨34, by decide⟩ i)
      (CT755Cell37.leafHi ⟨34, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨34, by decide⟩ i)
      (CT755Cell37.leafHi ⟨34, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6808 (main, cell 37 pos 35): `deltaX > 0` on the leaf box. -/
theorem dxp_6808 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨35, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨35, by decide⟩ i)
      (CT755Cell37.leafHi ⟨35, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨35, by decide⟩ i)
      (CT755Cell37.leafHi ⟨35, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6809 (main, cell 37 pos 36): `deltaX > 0` on the leaf box. -/
theorem dxp_6809 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨36, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨36, by decide⟩ i)
      (CT755Cell37.leafHi ⟨36, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨36, by decide⟩ i)
      (CT755Cell37.leafHi ⟨36, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6810 (main, cell 37 pos 37): `deltaX > 0` on the leaf box. -/
theorem dxp_6810 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨37, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨37, by decide⟩ i)
      (CT755Cell37.leafHi ⟨37, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨37, by decide⟩ i)
      (CT755Cell37.leafHi ⟨37, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6811 (main, cell 37 pos 38): `deltaX > 0` on the leaf box. -/
theorem dxp_6811 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨38, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨38, by decide⟩ i)
      (CT755Cell37.leafHi ⟨38, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨38, by decide⟩ i)
      (CT755Cell37.leafHi ⟨38, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6812 (main, cell 37 pos 39): `deltaX > 0` on the leaf box. -/
theorem dxp_6812 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨39, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨39, by decide⟩ i)
      (CT755Cell37.leafHi ⟨39, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨39, by decide⟩ i)
      (CT755Cell37.leafHi ⟨39, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6813 (main, cell 37 pos 40): `deltaX > 0` on the leaf box. -/
theorem dxp_6813 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨40, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨40, by decide⟩ i)
      (CT755Cell37.leafHi ⟨40, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨40, by decide⟩ i)
      (CT755Cell37.leafHi ⟨40, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6814 (main, cell 37 pos 41): `deltaX > 0` on the leaf box. -/
theorem dxp_6814 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨41, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨41, by decide⟩ i)
      (CT755Cell37.leafHi ⟨41, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨41, by decide⟩ i)
      (CT755Cell37.leafHi ⟨41, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6815 (main, cell 37 pos 42): `deltaX > 0` on the leaf box. -/
theorem dxp_6815 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨42, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨42, by decide⟩ i)
      (CT755Cell37.leafHi ⟨42, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨42, by decide⟩ i)
      (CT755Cell37.leafHi ⟨42, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6816 (main, cell 37 pos 43): `deltaX > 0` on the leaf box. -/
theorem dxp_6816 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨43, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨43, by decide⟩ i)
      (CT755Cell37.leafHi ⟨43, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨43, by decide⟩ i)
      (CT755Cell37.leafHi ⟨43, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6817 (main, cell 37 pos 44): `deltaX > 0` on the leaf box. -/
theorem dxp_6817 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨44, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨44, by decide⟩ i)
      (CT755Cell37.leafHi ⟨44, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨44, by decide⟩ i)
      (CT755Cell37.leafHi ⟨44, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6818 (main, cell 37 pos 45): `deltaX > 0` on the leaf box. -/
theorem dxp_6818 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨45, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨45, by decide⟩ i)
      (CT755Cell37.leafHi ⟨45, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨45, by decide⟩ i)
      (CT755Cell37.leafHi ⟨45, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6819 (main, cell 37 pos 46): `deltaX > 0` on the leaf box. -/
theorem dxp_6819 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨46, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨46, by decide⟩ i)
      (CT755Cell37.leafHi ⟨46, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨46, by decide⟩ i)
      (CT755Cell37.leafHi ⟨46, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6820 (main, cell 37 pos 47): `deltaX > 0` on the leaf box. -/
theorem dxp_6820 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨47, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨47, by decide⟩ i)
      (CT755Cell37.leafHi ⟨47, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨47, by decide⟩ i)
      (CT755Cell37.leafHi ⟨47, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6821 (main, cell 37 pos 48): `deltaX > 0` on the leaf box. -/
theorem dxp_6821 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨48, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨48, by decide⟩ i)
      (CT755Cell37.leafHi ⟨48, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨48, by decide⟩ i)
      (CT755Cell37.leafHi ⟨48, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6822 (main, cell 37 pos 49): `deltaX > 0` on the leaf box. -/
theorem dxp_6822 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨49, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨49, by decide⟩ i)
      (CT755Cell37.leafHi ⟨49, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨49, by decide⟩ i)
      (CT755Cell37.leafHi ⟨49, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6823 (main, cell 37 pos 50): `deltaX > 0` on the leaf box. -/
theorem dxp_6823 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨50, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨50, by decide⟩ i)
      (CT755Cell37.leafHi ⟨50, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨50, by decide⟩ i)
      (CT755Cell37.leafHi ⟨50, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6824 (main, cell 37 pos 51): `deltaX > 0` on the leaf box. -/
theorem dxp_6824 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨51, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨51, by decide⟩ i)
      (CT755Cell37.leafHi ⟨51, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨51, by decide⟩ i)
      (CT755Cell37.leafHi ⟨51, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6825 (main, cell 37 pos 52): `deltaX > 0` on the leaf box. -/
theorem dxp_6825 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨52, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨52, by decide⟩ i)
      (CT755Cell37.leafHi ⟨52, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨52, by decide⟩ i)
      (CT755Cell37.leafHi ⟨52, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6826 (main, cell 37 pos 53): `deltaX > 0` on the leaf box. -/
theorem dxp_6826 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨53, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨53, by decide⟩ i)
      (CT755Cell37.leafHi ⟨53, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨53, by decide⟩ i)
      (CT755Cell37.leafHi ⟨53, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6827 (main, cell 37 pos 54): `deltaX > 0` on the leaf box. -/
theorem dxp_6827 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨54, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨54, by decide⟩ i)
      (CT755Cell37.leafHi ⟨54, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨54, by decide⟩ i)
      (CT755Cell37.leafHi ⟨54, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6828 (main, cell 37 pos 55): `deltaX > 0` on the leaf box. -/
theorem dxp_6828 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨55, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨55, by decide⟩ i)
      (CT755Cell37.leafHi ⟨55, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨55, by decide⟩ i)
      (CT755Cell37.leafHi ⟨55, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6829 (main, cell 37 pos 56): `deltaX > 0` on the leaf box. -/
theorem dxp_6829 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨56, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨56, by decide⟩ i)
      (CT755Cell37.leafHi ⟨56, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨56, by decide⟩ i)
      (CT755Cell37.leafHi ⟨56, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6830 (main, cell 37 pos 57): `deltaX > 0` on the leaf box. -/
theorem dxp_6830 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨57, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨57, by decide⟩ i)
      (CT755Cell37.leafHi ⟨57, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨57, by decide⟩ i)
      (CT755Cell37.leafHi ⟨57, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6831 (main, cell 37 pos 58): `deltaX > 0` on the leaf box. -/
theorem dxp_6831 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨58, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨58, by decide⟩ i)
      (CT755Cell37.leafHi ⟨58, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨58, by decide⟩ i)
      (CT755Cell37.leafHi ⟨58, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6832 (main, cell 37 pos 59): `deltaX > 0` on the leaf box. -/
theorem dxp_6832 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨59, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨59, by decide⟩ i)
      (CT755Cell37.leafHi ⟨59, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨59, by decide⟩ i)
      (CT755Cell37.leafHi ⟨59, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6833 (main, cell 37 pos 60): `deltaX > 0` on the leaf box. -/
theorem dxp_6833 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨60, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨60, by decide⟩ i)
      (CT755Cell37.leafHi ⟨60, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨60, by decide⟩ i)
      (CT755Cell37.leafHi ⟨60, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6834 (main, cell 37 pos 61): `deltaX > 0` on the leaf box. -/
theorem dxp_6834 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨61, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨61, by decide⟩ i)
      (CT755Cell37.leafHi ⟨61, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨61, by decide⟩ i)
      (CT755Cell37.leafHi ⟨61, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6835 (main, cell 37 pos 62): `deltaX > 0` on the leaf box. -/
theorem dxp_6835 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨62, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨62, by decide⟩ i)
      (CT755Cell37.leafHi ⟨62, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨62, by decide⟩ i)
      (CT755Cell37.leafHi ⟨62, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6836 (main, cell 37 pos 63): `deltaX > 0` on the leaf box. -/
theorem dxp_6836 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨63, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨63, by decide⟩ i)
      (CT755Cell37.leafHi ⟨63, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨63, by decide⟩ i)
      (CT755Cell37.leafHi ⟨63, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6837 (main, cell 37 pos 64): `deltaX > 0` on the leaf box. -/
theorem dxp_6837 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨64, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨64, by decide⟩ i)
      (CT755Cell37.leafHi ⟨64, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨64, by decide⟩ i)
      (CT755Cell37.leafHi ⟨64, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6838 (main, cell 37 pos 65): `deltaX > 0` on the leaf box. -/
theorem dxp_6838 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨65, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨65, by decide⟩ i)
      (CT755Cell37.leafHi ⟨65, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨65, by decide⟩ i)
      (CT755Cell37.leafHi ⟨65, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6839 (main, cell 37 pos 66): `deltaX > 0` on the leaf box. -/
theorem dxp_6839 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨66, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨66, by decide⟩ i)
      (CT755Cell37.leafHi ⟨66, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨66, by decide⟩ i)
      (CT755Cell37.leafHi ⟨66, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6840 (main, cell 37 pos 67): `deltaX > 0` on the leaf box. -/
theorem dxp_6840 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨67, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨67, by decide⟩ i)
      (CT755Cell37.leafHi ⟨67, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨67, by decide⟩ i)
      (CT755Cell37.leafHi ⟨67, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6841 (main, cell 37 pos 68): `deltaX > 0` on the leaf box. -/
theorem dxp_6841 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨68, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨68, by decide⟩ i)
      (CT755Cell37.leafHi ⟨68, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨68, by decide⟩ i)
      (CT755Cell37.leafHi ⟨68, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6842 (main, cell 37 pos 69): `deltaX > 0` on the leaf box. -/
theorem dxp_6842 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨69, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨69, by decide⟩ i)
      (CT755Cell37.leafHi ⟨69, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨69, by decide⟩ i)
      (CT755Cell37.leafHi ⟨69, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6843 (main, cell 37 pos 70): `deltaX > 0` on the leaf box. -/
theorem dxp_6843 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨70, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨70, by decide⟩ i)
      (CT755Cell37.leafHi ⟨70, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨70, by decide⟩ i)
      (CT755Cell37.leafHi ⟨70, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6844 (main, cell 37 pos 71): `deltaX > 0` on the leaf box. -/
theorem dxp_6844 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨71, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨71, by decide⟩ i)
      (CT755Cell37.leafHi ⟨71, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨71, by decide⟩ i)
      (CT755Cell37.leafHi ⟨71, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6845 (main, cell 37 pos 72): `deltaX > 0` on the leaf box. -/
theorem dxp_6845 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨72, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨72, by decide⟩ i)
      (CT755Cell37.leafHi ⟨72, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨72, by decide⟩ i)
      (CT755Cell37.leafHi ⟨72, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6846 (main, cell 37 pos 73): `deltaX > 0` on the leaf box. -/
theorem dxp_6846 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨73, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨73, by decide⟩ i)
      (CT755Cell37.leafHi ⟨73, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨73, by decide⟩ i)
      (CT755Cell37.leafHi ⟨73, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6847 (main, cell 37 pos 74): `deltaX > 0` on the leaf box. -/
theorem dxp_6847 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨74, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨74, by decide⟩ i)
      (CT755Cell37.leafHi ⟨74, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨74, by decide⟩ i)
      (CT755Cell37.leafHi ⟨74, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6848 (main, cell 37 pos 75): `deltaX > 0` on the leaf box. -/
theorem dxp_6848 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨75, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨75, by decide⟩ i)
      (CT755Cell37.leafHi ⟨75, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨75, by decide⟩ i)
      (CT755Cell37.leafHi ⟨75, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6849 (main, cell 37 pos 76): `deltaX > 0` on the leaf box. -/
theorem dxp_6849 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨76, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨76, by decide⟩ i)
      (CT755Cell37.leafHi ⟨76, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨76, by decide⟩ i)
      (CT755Cell37.leafHi ⟨76, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6850 (main, cell 37 pos 77): `deltaX > 0` on the leaf box. -/
theorem dxp_6850 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨77, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨77, by decide⟩ i)
      (CT755Cell37.leafHi ⟨77, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨77, by decide⟩ i)
      (CT755Cell37.leafHi ⟨77, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6851 (main, cell 37 pos 78): `deltaX > 0` on the leaf box. -/
theorem dxp_6851 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨78, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨78, by decide⟩ i)
      (CT755Cell37.leafHi ⟨78, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨78, by decide⟩ i)
      (CT755Cell37.leafHi ⟨78, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6852 (main, cell 37 pos 79): `deltaX > 0` on the leaf box. -/
theorem dxp_6852 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨79, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨79, by decide⟩ i)
      (CT755Cell37.leafHi ⟨79, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨79, by decide⟩ i)
      (CT755Cell37.leafHi ⟨79, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6853 (main, cell 37 pos 80): `deltaX > 0` on the leaf box. -/
theorem dxp_6853 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨80, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨80, by decide⟩ i)
      (CT755Cell37.leafHi ⟨80, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨80, by decide⟩ i)
      (CT755Cell37.leafHi ⟨80, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6854 (main, cell 37 pos 81): `deltaX > 0` on the leaf box. -/
theorem dxp_6854 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨81, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨81, by decide⟩ i)
      (CT755Cell37.leafHi ⟨81, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨81, by decide⟩ i)
      (CT755Cell37.leafHi ⟨81, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6855 (main, cell 37 pos 82): `deltaX > 0` on the leaf box. -/
theorem dxp_6855 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨82, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨82, by decide⟩ i)
      (CT755Cell37.leafHi ⟨82, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨82, by decide⟩ i)
      (CT755Cell37.leafHi ⟨82, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6856 (main, cell 37 pos 83): `deltaX > 0` on the leaf box. -/
theorem dxp_6856 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨83, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨83, by decide⟩ i)
      (CT755Cell37.leafHi ⟨83, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨83, by decide⟩ i)
      (CT755Cell37.leafHi ⟨83, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6857 (main, cell 37 pos 84): `deltaX > 0` on the leaf box. -/
theorem dxp_6857 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨84, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨84, by decide⟩ i)
      (CT755Cell37.leafHi ⟨84, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨84, by decide⟩ i)
      (CT755Cell37.leafHi ⟨84, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6858 (main, cell 37 pos 85): `deltaX > 0` on the leaf box. -/
theorem dxp_6858 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨85, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨85, by decide⟩ i)
      (CT755Cell37.leafHi ⟨85, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨85, by decide⟩ i)
      (CT755Cell37.leafHi ⟨85, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6859 (main, cell 37 pos 86): `deltaX > 0` on the leaf box. -/
theorem dxp_6859 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨86, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨86, by decide⟩ i)
      (CT755Cell37.leafHi ⟨86, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨86, by decide⟩ i)
      (CT755Cell37.leafHi ⟨86, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6860 (main, cell 37 pos 87): `deltaX > 0` on the leaf box. -/
theorem dxp_6860 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨87, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨87, by decide⟩ i)
      (CT755Cell37.leafHi ⟨87, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨87, by decide⟩ i)
      (CT755Cell37.leafHi ⟨87, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6861 (main, cell 37 pos 88): `deltaX > 0` on the leaf box. -/
theorem dxp_6861 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨88, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨88, by decide⟩ i)
      (CT755Cell37.leafHi ⟨88, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨88, by decide⟩ i)
      (CT755Cell37.leafHi ⟨88, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6862 (main, cell 37 pos 89): `deltaX > 0` on the leaf box. -/
theorem dxp_6862 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨89, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨89, by decide⟩ i)
      (CT755Cell37.leafHi ⟨89, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨89, by decide⟩ i)
      (CT755Cell37.leafHi ⟨89, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6863 (main, cell 37 pos 90): `deltaX > 0` on the leaf box. -/
theorem dxp_6863 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨90, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨90, by decide⟩ i)
      (CT755Cell37.leafHi ⟨90, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨90, by decide⟩ i)
      (CT755Cell37.leafHi ⟨90, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6864 (main, cell 37 pos 91): `deltaX > 0` on the leaf box. -/
theorem dxp_6864 (x : Fin 6 → ℝ)
    (hx : (CT755Cell37.leafB ⟨91, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell37.leafLo ⟨91, by decide⟩ i)
      (CT755Cell37.leafHi ⟨91, by decide⟩ i))
    (fun i => halfQ (CT755Cell37.leafLo ⟨91, by decide⟩ i)
      (CT755Cell37.leafHi ⟨91, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- The cell leaves as one dispatch. -/
theorem all_leaves (j : Fin 92) : ∀ x : Fin 6 → ℝ,
    (CT755Cell37.leafB j).mem x → SB755.P x := by
  intro x hx
  fin_cases j
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨0, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨0, by decide⟩ i)
        (hx i).1)
      (dxp_6773 x hx)
      (P2LmainB140.L6773.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨1, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨1, by decide⟩ i)
        (hx i).1)
      (dxp_6774 x hx)
      (P2LmainB140.L6774.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨2, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨2, by decide⟩ i)
        (hx i).1)
      (dxp_6775 x hx)
      (P2LmainB140.L6775.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨3, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨3, by decide⟩ i)
        (hx i).1)
      (dxp_6776 x hx)
      (P2LmainB140.L6776.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨4, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨4, by decide⟩ i)
        (hx i).1)
      (dxp_6777 x hx)
      (P2LmainB140.L6777.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨5, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨5, by decide⟩ i)
        (hx i).1)
      (dxp_6778 x hx)
      (P2LmainB140.L6778.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨6, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨6, by decide⟩ i)
        (hx i).1)
      (dxp_6779 x hx)
      (P2LmainB140.L6779.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨7, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨7, by decide⟩ i)
        (hx i).1)
      (dxp_6780 x hx)
      (P2LmainB140.L6780.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨8, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨8, by decide⟩ i)
        (hx i).1)
      (dxp_6781 x hx)
      (P2LmainB140.L6781.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨9, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨9, by decide⟩ i)
        (hx i).1)
      (dxp_6782 x hx)
      (P2LmainB140.L6782.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨10, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨10, by decide⟩ i)
        (hx i).1)
      (dxp_6783 x hx)
      (P2LmainB140.L6783.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨11, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨11, by decide⟩ i)
        (hx i).1)
      (dxp_6784 x hx)
      (P2LmainB140.L6784.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨12, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨12, by decide⟩ i)
        (hx i).1)
      (dxp_6785 x hx)
      (P2LmainB140.L6785.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨13, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨13, by decide⟩ i)
        (hx i).1)
      (dxp_6786 x hx)
      (P2LmainB140.L6786.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨14, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨14, by decide⟩ i)
        (hx i).1)
      (dxp_6787 x hx)
      (P2LmainB140.L6787.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨15, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨15, by decide⟩ i)
        (hx i).1)
      (dxp_6788 x hx)
      (P2LmainB140.L6788.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨16, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨16, by decide⟩ i)
        (hx i).1)
      (dxp_6789 x hx)
      (P2LmainB140.L6789.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨17, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨17, by decide⟩ i)
        (hx i).1)
      (dxp_6790 x hx)
      (P2LmainB140.L6790.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨18, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨18, by decide⟩ i)
        (hx i).1)
      (dxp_6791 x hx)
      (P2LmainB140.L6791.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨19, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨19, by decide⟩ i)
        (hx i).1)
      (dxp_6792 x hx)
      (P2LmainB140.L6792.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨20, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨20, by decide⟩ i)
        (hx i).1)
      (dxp_6793 x hx)
      (P2LmainB140.L6793.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨21, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨21, by decide⟩ i)
        (hx i).1)
      (dxp_6794 x hx)
      (P2LmainB141.L6794.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨22, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨22, by decide⟩ i)
        (hx i).1)
      (dxp_6795 x hx)
      (P2LmainB141.L6795.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨23, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨23, by decide⟩ i)
        (hx i).1)
      (dxp_6796 x hx)
      (P2LmainB141.L6796.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨24, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨24, by decide⟩ i)
        (hx i).1)
      (dxp_6797 x hx)
      (P2LmainB141.L6797.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨25, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨25, by decide⟩ i)
        (hx i).1)
      (dxp_6798 x hx)
      (P2LmainB141.L6798.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨26, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨26, by decide⟩ i)
        (hx i).1)
      (dxp_6799 x hx)
      (P2LmainB141.L6799.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨27, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨27, by decide⟩ i)
        (hx i).1)
      (dxp_6800 x hx)
      (P2LmainB141.L6800.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨28, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨28, by decide⟩ i)
        (hx i).1)
      (dxp_6801 x hx)
      (P2LmainB141.L6801.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨29, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨29, by decide⟩ i)
        (hx i).1)
      (dxp_6802 x hx)
      (P2LmainB141.L6802.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨30, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨30, by decide⟩ i)
        (hx i).1)
      (dxp_6803 x hx)
      (P2LmainB141.L6803.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨31, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨31, by decide⟩ i)
        (hx i).1)
      (dxp_6804 x hx)
      (P2LmainB141.L6804.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨32, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨32, by decide⟩ i)
        (hx i).1)
      (dxp_6805 x hx)
      (P2LmainB141.L6805.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨33, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨33, by decide⟩ i)
        (hx i).1)
      (dxp_6806 x hx)
      (P2LmainB141.L6806.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨34, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨34, by decide⟩ i)
        (hx i).1)
      (dxp_6807 x hx)
      (P2LmainB141.L6807.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨35, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨35, by decide⟩ i)
        (hx i).1)
      (dxp_6808 x hx)
      (P2LmainB141.L6808.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨36, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨36, by decide⟩ i)
        (hx i).1)
      (dxp_6809 x hx)
      (P2LmainB141.L6809.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨37, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨37, by decide⟩ i)
        (hx i).1)
      (dxp_6810 x hx)
      (P2LmainB141.L6810.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨38, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨38, by decide⟩ i)
        (hx i).1)
      (dxp_6811 x hx)
      (P2LmainB141.L6811.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨39, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨39, by decide⟩ i)
        (hx i).1)
      (dxp_6812 x hx)
      (P2LmainB141.L6812.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨40, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨40, by decide⟩ i)
        (hx i).1)
      (dxp_6813 x hx)
      (P2LmainB141.L6813.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨41, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨41, by decide⟩ i)
        (hx i).1)
      (dxp_6814 x hx)
      (P2LmainB141.L6814.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨42, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨42, by decide⟩ i)
        (hx i).1)
      (dxp_6815 x hx)
      (P2LmainB141.L6815.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨43, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨43, by decide⟩ i)
        (hx i).1)
      (dxp_6816 x hx)
      (P2LmainB141.L6816.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨44, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨44, by decide⟩ i)
        (hx i).1)
      (dxp_6817 x hx)
      (P2LmainB141.L6817.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨45, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨45, by decide⟩ i)
        (hx i).1)
      (dxp_6818 x hx)
      (P2LmainB141.L6818.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨46, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨46, by decide⟩ i)
        (hx i).1)
      (dxp_6819 x hx)
      (P2LmainB142.L6819.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨47, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨47, by decide⟩ i)
        (hx i).1)
      (dxp_6820 x hx)
      (P2LmainB142.L6820.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨48, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨48, by decide⟩ i)
        (hx i).1)
      (dxp_6821 x hx)
      (P2LmainB142.L6821.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨49, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨49, by decide⟩ i)
        (hx i).1)
      (dxp_6822 x hx)
      (P2LmainB142.L6822.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨50, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨50, by decide⟩ i)
        (hx i).1)
      (dxp_6823 x hx)
      (P2LmainB142.L6823.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨51, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨51, by decide⟩ i)
        (hx i).1)
      (dxp_6824 x hx)
      (P2LmainB142.L6824.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨52, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨52, by decide⟩ i)
        (hx i).1)
      (dxp_6825 x hx)
      (P2LmainB142.L6825.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨53, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨53, by decide⟩ i)
        (hx i).1)
      (dxp_6826 x hx)
      (P2LmainB142.L6826.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨54, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨54, by decide⟩ i)
        (hx i).1)
      (dxp_6827 x hx)
      (P2LmainB142.L6827.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨55, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨55, by decide⟩ i)
        (hx i).1)
      (dxp_6828 x hx)
      (P2LmainB142.L6828.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨56, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨56, by decide⟩ i)
        (hx i).1)
      (dxp_6829 x hx)
      (P2LmainB142.L6829.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨57, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨57, by decide⟩ i)
        (hx i).1)
      (dxp_6830 x hx)
      (P2LmainB142.L6830.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨58, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨58, by decide⟩ i)
        (hx i).1)
      (dxp_6831 x hx)
      (P2LmainB142.L6831.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨59, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨59, by decide⟩ i)
        (hx i).1)
      (dxp_6832 x hx)
      (P2LmainB142.L6832.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨60, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨60, by decide⟩ i)
        (hx i).1)
      (dxp_6833 x hx)
      (P2LmainB142.L6833.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨61, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨61, by decide⟩ i)
        (hx i).1)
      (dxp_6834 x hx)
      (P2LmainB142.L6834.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨62, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨62, by decide⟩ i)
        (hx i).1)
      (dxp_6835 x hx)
      (P2LmainB142.L6835.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨63, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨63, by decide⟩ i)
        (hx i).1)
      (dxp_6836 x hx)
      (P2LmainB142.L6836.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨64, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨64, by decide⟩ i)
        (hx i).1)
      (dxp_6837 x hx)
      (P2LmainB142.L6837.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨65, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨65, by decide⟩ i)
        (hx i).1)
      (dxp_6838 x hx)
      (P2LmainB142.L6838.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨66, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨66, by decide⟩ i)
        (hx i).1)
      (dxp_6839 x hx)
      (P2LmainB142.L6839.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨67, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨67, by decide⟩ i)
        (hx i).1)
      (dxp_6840 x hx)
      (P2LmainB142.L6840.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨68, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨68, by decide⟩ i)
        (hx i).1)
      (dxp_6841 x hx)
      (P2LmainB142.L6841.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨69, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨69, by decide⟩ i)
        (hx i).1)
      (dxp_6842 x hx)
      (P2LmainB142.L6842.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨70, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨70, by decide⟩ i)
        (hx i).1)
      (dxp_6843 x hx)
      (P2LmainB142.L6843.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨71, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨71, by decide⟩ i)
        (hx i).1)
      (dxp_6844 x hx)
      (P2LmainB143.L6844.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨72, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨72, by decide⟩ i)
        (hx i).1)
      (dxp_6845 x hx)
      (P2LmainB143.L6845.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨73, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨73, by decide⟩ i)
        (hx i).1)
      (dxp_6846 x hx)
      (P2LmainB143.L6846.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨74, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨74, by decide⟩ i)
        (hx i).1)
      (dxp_6847 x hx)
      (P2LmainB143.L6847.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨75, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨75, by decide⟩ i)
        (hx i).1)
      (dxp_6848 x hx)
      (P2LmainB143.L6848.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨76, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨76, by decide⟩ i)
        (hx i).1)
      (dxp_6849 x hx)
      (P2LmainB143.L6849.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨77, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨77, by decide⟩ i)
        (hx i).1)
      (dxp_6850 x hx)
      (P2LmainB143.L6850.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨78, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨78, by decide⟩ i)
        (hx i).1)
      (dxp_6851 x hx)
      (P2LmainB143.L6851.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨79, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨79, by decide⟩ i)
        (hx i).1)
      (dxp_6852 x hx)
      (P2LmainB143.L6852.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨80, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨80, by decide⟩ i)
        (hx i).1)
      (dxp_6853 x hx)
      (P2LmainB143.L6853.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨81, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨81, by decide⟩ i)
        (hx i).1)
      (dxp_6854 x hx)
      (P2LmainB143.L6854.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨82, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨82, by decide⟩ i)
        (hx i).1)
      (dxp_6855 x hx)
      (P2LmainB143.L6855.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨83, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨83, by decide⟩ i)
        (hx i).1)
      (dxp_6856 x hx)
      (P2LmainB143.L6856.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨84, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨84, by decide⟩ i)
        (hx i).1)
      (dxp_6857 x hx)
      (P2LmainB143.L6857.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨85, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨85, by decide⟩ i)
        (hx i).1)
      (dxp_6858 x hx)
      (P2LmainB143.L6858.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨86, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨86, by decide⟩ i)
        (hx i).1)
      (dxp_6859 x hx)
      (P2LmainB143.L6859.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨87, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨87, by decide⟩ i)
        (hx i).1)
      (dxp_6860 x hx)
      (P2LmainB143.L6860.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨88, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨88, by decide⟩ i)
        (hx i).1)
      (dxp_6861 x hx)
      (P2LmainB143.L6861.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨89, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨89, by decide⟩ i)
        (hx i).1)
      (dxp_6862 x hx)
      (P2LmainB143.L6862.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨90, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨90, by decide⟩ i)
        (hx i).1)
      (dxp_6863 x hx)
      (P2LmainB143.L6863.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell37.leafLo ⟨91, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨91, by decide⟩ i)
        (hx i).1)
      (dxp_6864 x hx)
      (P2LmainB143.L6864.target_pos x hx)

/-- **Cell cover**: the whole cell box satisfies the cover predicate. -/
theorem cell_cover (x : Fin 6 → ℝ) (hx : (SB755.cellBox 37).mem x) :
    SB755.P x :=
  CT755Cell37.coverTree_covers (fun j => all_leaves j) x hx

end

#print axioms cell_cover

end RT755Cell37
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
