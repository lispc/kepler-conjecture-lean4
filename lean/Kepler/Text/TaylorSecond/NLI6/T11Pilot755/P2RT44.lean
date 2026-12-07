/-
P2RT44 — lane `t11-222-land-w1` (2026-12-06).

Cell 44: 65 leaves (main:44, s56:21).
Per-leaf disjunct dispatch + the cell cover through `CT755Cell44.coverTree`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.DeltaXTaylor
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Disj
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB167
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB168
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB169
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Ls56B4

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot755
namespace RT755Cell44

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero toQ_lt toQ_dZero)

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section

/-- Every cell leaf box has a strictly positive lower corner. -/
theorem leafLo_pos (j : Fin 65) (i : Fin 6) :
    (0 : ℚ) < ((CT755Cell44.leafLo j i).toQ) := by
  have h : (dZero.lt (CT755Cell44.leafLo j i)) = true := by
    revert j i
    decide +kernel
  have h2 := (toQ_lt dZero (CT755Cell44.leafLo j i)).mp h
  rwa [toQ_dZero] at h2

/-- Leaf 7658 (main, cell 44 pos 1): `deltaX > 0` on the leaf box. -/
theorem dxp_7658 (x : Fin 6 → ℝ)
    (hx : (CT755Cell44.leafB ⟨1, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell44.leafLo ⟨1, by decide⟩ i)
      (CT755Cell44.leafHi ⟨1, by decide⟩ i))
    (fun i => halfQ (CT755Cell44.leafLo ⟨1, by decide⟩ i)
      (CT755Cell44.leafHi ⟨1, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7660 (main, cell 44 pos 3): `deltaX > 0` on the leaf box. -/
theorem dxp_7660 (x : Fin 6 → ℝ)
    (hx : (CT755Cell44.leafB ⟨3, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell44.leafLo ⟨3, by decide⟩ i)
      (CT755Cell44.leafHi ⟨3, by decide⟩ i))
    (fun i => halfQ (CT755Cell44.leafLo ⟨3, by decide⟩ i)
      (CT755Cell44.leafHi ⟨3, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7661 (main, cell 44 pos 4): `deltaX > 0` on the leaf box. -/
theorem dxp_7661 (x : Fin 6 → ℝ)
    (hx : (CT755Cell44.leafB ⟨4, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell44.leafLo ⟨4, by decide⟩ i)
      (CT755Cell44.leafHi ⟨4, by decide⟩ i))
    (fun i => halfQ (CT755Cell44.leafLo ⟨4, by decide⟩ i)
      (CT755Cell44.leafHi ⟨4, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7662 (main, cell 44 pos 5): `deltaX > 0` on the leaf box. -/
theorem dxp_7662 (x : Fin 6 → ℝ)
    (hx : (CT755Cell44.leafB ⟨5, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell44.leafLo ⟨5, by decide⟩ i)
      (CT755Cell44.leafHi ⟨5, by decide⟩ i))
    (fun i => halfQ (CT755Cell44.leafLo ⟨5, by decide⟩ i)
      (CT755Cell44.leafHi ⟨5, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7663 (main, cell 44 pos 6): `deltaX > 0` on the leaf box. -/
theorem dxp_7663 (x : Fin 6 → ℝ)
    (hx : (CT755Cell44.leafB ⟨6, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell44.leafLo ⟨6, by decide⟩ i)
      (CT755Cell44.leafHi ⟨6, by decide⟩ i))
    (fun i => halfQ (CT755Cell44.leafLo ⟨6, by decide⟩ i)
      (CT755Cell44.leafHi ⟨6, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7664 (main, cell 44 pos 7): `deltaX > 0` on the leaf box. -/
theorem dxp_7664 (x : Fin 6 → ℝ)
    (hx : (CT755Cell44.leafB ⟨7, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell44.leafLo ⟨7, by decide⟩ i)
      (CT755Cell44.leafHi ⟨7, by decide⟩ i))
    (fun i => halfQ (CT755Cell44.leafLo ⟨7, by decide⟩ i)
      (CT755Cell44.leafHi ⟨7, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7665 (main, cell 44 pos 8): `deltaX > 0` on the leaf box. -/
theorem dxp_7665 (x : Fin 6 → ℝ)
    (hx : (CT755Cell44.leafB ⟨8, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell44.leafLo ⟨8, by decide⟩ i)
      (CT755Cell44.leafHi ⟨8, by decide⟩ i))
    (fun i => halfQ (CT755Cell44.leafLo ⟨8, by decide⟩ i)
      (CT755Cell44.leafHi ⟨8, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7666 (main, cell 44 pos 9): `deltaX > 0` on the leaf box. -/
theorem dxp_7666 (x : Fin 6 → ℝ)
    (hx : (CT755Cell44.leafB ⟨9, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell44.leafLo ⟨9, by decide⟩ i)
      (CT755Cell44.leafHi ⟨9, by decide⟩ i))
    (fun i => halfQ (CT755Cell44.leafLo ⟨9, by decide⟩ i)
      (CT755Cell44.leafHi ⟨9, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7667 (main, cell 44 pos 10): `deltaX > 0` on the leaf box. -/
theorem dxp_7667 (x : Fin 6 → ℝ)
    (hx : (CT755Cell44.leafB ⟨10, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell44.leafLo ⟨10, by decide⟩ i)
      (CT755Cell44.leafHi ⟨10, by decide⟩ i))
    (fun i => halfQ (CT755Cell44.leafLo ⟨10, by decide⟩ i)
      (CT755Cell44.leafHi ⟨10, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7671 (main, cell 44 pos 14): `deltaX > 0` on the leaf box. -/
theorem dxp_7671 (x : Fin 6 → ℝ)
    (hx : (CT755Cell44.leafB ⟨14, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell44.leafLo ⟨14, by decide⟩ i)
      (CT755Cell44.leafHi ⟨14, by decide⟩ i))
    (fun i => halfQ (CT755Cell44.leafLo ⟨14, by decide⟩ i)
      (CT755Cell44.leafHi ⟨14, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7674 (main, cell 44 pos 17): `deltaX > 0` on the leaf box. -/
theorem dxp_7674 (x : Fin 6 → ℝ)
    (hx : (CT755Cell44.leafB ⟨17, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell44.leafLo ⟨17, by decide⟩ i)
      (CT755Cell44.leafHi ⟨17, by decide⟩ i))
    (fun i => halfQ (CT755Cell44.leafLo ⟨17, by decide⟩ i)
      (CT755Cell44.leafHi ⟨17, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7676 (main, cell 44 pos 19): `deltaX > 0` on the leaf box. -/
theorem dxp_7676 (x : Fin 6 → ℝ)
    (hx : (CT755Cell44.leafB ⟨19, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell44.leafLo ⟨19, by decide⟩ i)
      (CT755Cell44.leafHi ⟨19, by decide⟩ i))
    (fun i => halfQ (CT755Cell44.leafLo ⟨19, by decide⟩ i)
      (CT755Cell44.leafHi ⟨19, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7677 (main, cell 44 pos 20): `deltaX > 0` on the leaf box. -/
theorem dxp_7677 (x : Fin 6 → ℝ)
    (hx : (CT755Cell44.leafB ⟨20, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell44.leafLo ⟨20, by decide⟩ i)
      (CT755Cell44.leafHi ⟨20, by decide⟩ i))
    (fun i => halfQ (CT755Cell44.leafLo ⟨20, by decide⟩ i)
      (CT755Cell44.leafHi ⟨20, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7678 (main, cell 44 pos 21): `deltaX > 0` on the leaf box. -/
theorem dxp_7678 (x : Fin 6 → ℝ)
    (hx : (CT755Cell44.leafB ⟨21, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell44.leafLo ⟨21, by decide⟩ i)
      (CT755Cell44.leafHi ⟨21, by decide⟩ i))
    (fun i => halfQ (CT755Cell44.leafLo ⟨21, by decide⟩ i)
      (CT755Cell44.leafHi ⟨21, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7679 (main, cell 44 pos 22): `deltaX > 0` on the leaf box. -/
theorem dxp_7679 (x : Fin 6 → ℝ)
    (hx : (CT755Cell44.leafB ⟨22, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell44.leafLo ⟨22, by decide⟩ i)
      (CT755Cell44.leafHi ⟨22, by decide⟩ i))
    (fun i => halfQ (CT755Cell44.leafLo ⟨22, by decide⟩ i)
      (CT755Cell44.leafHi ⟨22, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7680 (main, cell 44 pos 23): `deltaX > 0` on the leaf box. -/
theorem dxp_7680 (x : Fin 6 → ℝ)
    (hx : (CT755Cell44.leafB ⟨23, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell44.leafLo ⟨23, by decide⟩ i)
      (CT755Cell44.leafHi ⟨23, by decide⟩ i))
    (fun i => halfQ (CT755Cell44.leafLo ⟨23, by decide⟩ i)
      (CT755Cell44.leafHi ⟨23, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7681 (main, cell 44 pos 24): `deltaX > 0` on the leaf box. -/
theorem dxp_7681 (x : Fin 6 → ℝ)
    (hx : (CT755Cell44.leafB ⟨24, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell44.leafLo ⟨24, by decide⟩ i)
      (CT755Cell44.leafHi ⟨24, by decide⟩ i))
    (fun i => halfQ (CT755Cell44.leafLo ⟨24, by decide⟩ i)
      (CT755Cell44.leafHi ⟨24, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7682 (main, cell 44 pos 25): `deltaX > 0` on the leaf box. -/
theorem dxp_7682 (x : Fin 6 → ℝ)
    (hx : (CT755Cell44.leafB ⟨25, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell44.leafLo ⟨25, by decide⟩ i)
      (CT755Cell44.leafHi ⟨25, by decide⟩ i))
    (fun i => halfQ (CT755Cell44.leafLo ⟨25, by decide⟩ i)
      (CT755Cell44.leafHi ⟨25, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7685 (main, cell 44 pos 28): `deltaX > 0` on the leaf box. -/
theorem dxp_7685 (x : Fin 6 → ℝ)
    (hx : (CT755Cell44.leafB ⟨28, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell44.leafLo ⟨28, by decide⟩ i)
      (CT755Cell44.leafHi ⟨28, by decide⟩ i))
    (fun i => halfQ (CT755Cell44.leafLo ⟨28, by decide⟩ i)
      (CT755Cell44.leafHi ⟨28, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7686 (main, cell 44 pos 29): `deltaX > 0` on the leaf box. -/
theorem dxp_7686 (x : Fin 6 → ℝ)
    (hx : (CT755Cell44.leafB ⟨29, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell44.leafLo ⟨29, by decide⟩ i)
      (CT755Cell44.leafHi ⟨29, by decide⟩ i))
    (fun i => halfQ (CT755Cell44.leafLo ⟨29, by decide⟩ i)
      (CT755Cell44.leafHi ⟨29, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7687 (main, cell 44 pos 30): `deltaX > 0` on the leaf box. -/
theorem dxp_7687 (x : Fin 6 → ℝ)
    (hx : (CT755Cell44.leafB ⟨30, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell44.leafLo ⟨30, by decide⟩ i)
      (CT755Cell44.leafHi ⟨30, by decide⟩ i))
    (fun i => halfQ (CT755Cell44.leafLo ⟨30, by decide⟩ i)
      (CT755Cell44.leafHi ⟨30, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7688 (main, cell 44 pos 31): `deltaX > 0` on the leaf box. -/
theorem dxp_7688 (x : Fin 6 → ℝ)
    (hx : (CT755Cell44.leafB ⟨31, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell44.leafLo ⟨31, by decide⟩ i)
      (CT755Cell44.leafHi ⟨31, by decide⟩ i))
    (fun i => halfQ (CT755Cell44.leafLo ⟨31, by decide⟩ i)
      (CT755Cell44.leafHi ⟨31, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7689 (main, cell 44 pos 32): `deltaX > 0` on the leaf box. -/
theorem dxp_7689 (x : Fin 6 → ℝ)
    (hx : (CT755Cell44.leafB ⟨32, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell44.leafLo ⟨32, by decide⟩ i)
      (CT755Cell44.leafHi ⟨32, by decide⟩ i))
    (fun i => halfQ (CT755Cell44.leafLo ⟨32, by decide⟩ i)
      (CT755Cell44.leafHi ⟨32, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7692 (main, cell 44 pos 35): `deltaX > 0` on the leaf box. -/
theorem dxp_7692 (x : Fin 6 → ℝ)
    (hx : (CT755Cell44.leafB ⟨35, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell44.leafLo ⟨35, by decide⟩ i)
      (CT755Cell44.leafHi ⟨35, by decide⟩ i))
    (fun i => halfQ (CT755Cell44.leafLo ⟨35, by decide⟩ i)
      (CT755Cell44.leafHi ⟨35, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7693 (main, cell 44 pos 36): `deltaX > 0` on the leaf box. -/
theorem dxp_7693 (x : Fin 6 → ℝ)
    (hx : (CT755Cell44.leafB ⟨36, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell44.leafLo ⟨36, by decide⟩ i)
      (CT755Cell44.leafHi ⟨36, by decide⟩ i))
    (fun i => halfQ (CT755Cell44.leafLo ⟨36, by decide⟩ i)
      (CT755Cell44.leafHi ⟨36, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7694 (main, cell 44 pos 37): `deltaX > 0` on the leaf box. -/
theorem dxp_7694 (x : Fin 6 → ℝ)
    (hx : (CT755Cell44.leafB ⟨37, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell44.leafLo ⟨37, by decide⟩ i)
      (CT755Cell44.leafHi ⟨37, by decide⟩ i))
    (fun i => halfQ (CT755Cell44.leafLo ⟨37, by decide⟩ i)
      (CT755Cell44.leafHi ⟨37, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7695 (main, cell 44 pos 38): `deltaX > 0` on the leaf box. -/
theorem dxp_7695 (x : Fin 6 → ℝ)
    (hx : (CT755Cell44.leafB ⟨38, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell44.leafLo ⟨38, by decide⟩ i)
      (CT755Cell44.leafHi ⟨38, by decide⟩ i))
    (fun i => halfQ (CT755Cell44.leafLo ⟨38, by decide⟩ i)
      (CT755Cell44.leafHi ⟨38, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7696 (main, cell 44 pos 39): `deltaX > 0` on the leaf box. -/
theorem dxp_7696 (x : Fin 6 → ℝ)
    (hx : (CT755Cell44.leafB ⟨39, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell44.leafLo ⟨39, by decide⟩ i)
      (CT755Cell44.leafHi ⟨39, by decide⟩ i))
    (fun i => halfQ (CT755Cell44.leafLo ⟨39, by decide⟩ i)
      (CT755Cell44.leafHi ⟨39, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7699 (main, cell 44 pos 42): `deltaX > 0` on the leaf box. -/
theorem dxp_7699 (x : Fin 6 → ℝ)
    (hx : (CT755Cell44.leafB ⟨42, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell44.leafLo ⟨42, by decide⟩ i)
      (CT755Cell44.leafHi ⟨42, by decide⟩ i))
    (fun i => halfQ (CT755Cell44.leafLo ⟨42, by decide⟩ i)
      (CT755Cell44.leafHi ⟨42, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7700 (main, cell 44 pos 43): `deltaX > 0` on the leaf box. -/
theorem dxp_7700 (x : Fin 6 → ℝ)
    (hx : (CT755Cell44.leafB ⟨43, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell44.leafLo ⟨43, by decide⟩ i)
      (CT755Cell44.leafHi ⟨43, by decide⟩ i))
    (fun i => halfQ (CT755Cell44.leafLo ⟨43, by decide⟩ i)
      (CT755Cell44.leafHi ⟨43, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7701 (main, cell 44 pos 44): `deltaX > 0` on the leaf box. -/
theorem dxp_7701 (x : Fin 6 → ℝ)
    (hx : (CT755Cell44.leafB ⟨44, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell44.leafLo ⟨44, by decide⟩ i)
      (CT755Cell44.leafHi ⟨44, by decide⟩ i))
    (fun i => halfQ (CT755Cell44.leafLo ⟨44, by decide⟩ i)
      (CT755Cell44.leafHi ⟨44, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7702 (main, cell 44 pos 45): `deltaX > 0` on the leaf box. -/
theorem dxp_7702 (x : Fin 6 → ℝ)
    (hx : (CT755Cell44.leafB ⟨45, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell44.leafLo ⟨45, by decide⟩ i)
      (CT755Cell44.leafHi ⟨45, by decide⟩ i))
    (fun i => halfQ (CT755Cell44.leafLo ⟨45, by decide⟩ i)
      (CT755Cell44.leafHi ⟨45, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7703 (main, cell 44 pos 46): `deltaX > 0` on the leaf box. -/
theorem dxp_7703 (x : Fin 6 → ℝ)
    (hx : (CT755Cell44.leafB ⟨46, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell44.leafLo ⟨46, by decide⟩ i)
      (CT755Cell44.leafHi ⟨46, by decide⟩ i))
    (fun i => halfQ (CT755Cell44.leafLo ⟨46, by decide⟩ i)
      (CT755Cell44.leafHi ⟨46, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7706 (main, cell 44 pos 49): `deltaX > 0` on the leaf box. -/
theorem dxp_7706 (x : Fin 6 → ℝ)
    (hx : (CT755Cell44.leafB ⟨49, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell44.leafLo ⟨49, by decide⟩ i)
      (CT755Cell44.leafHi ⟨49, by decide⟩ i))
    (fun i => halfQ (CT755Cell44.leafLo ⟨49, by decide⟩ i)
      (CT755Cell44.leafHi ⟨49, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7707 (main, cell 44 pos 50): `deltaX > 0` on the leaf box. -/
theorem dxp_7707 (x : Fin 6 → ℝ)
    (hx : (CT755Cell44.leafB ⟨50, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell44.leafLo ⟨50, by decide⟩ i)
      (CT755Cell44.leafHi ⟨50, by decide⟩ i))
    (fun i => halfQ (CT755Cell44.leafLo ⟨50, by decide⟩ i)
      (CT755Cell44.leafHi ⟨50, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7708 (main, cell 44 pos 51): `deltaX > 0` on the leaf box. -/
theorem dxp_7708 (x : Fin 6 → ℝ)
    (hx : (CT755Cell44.leafB ⟨51, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell44.leafLo ⟨51, by decide⟩ i)
      (CT755Cell44.leafHi ⟨51, by decide⟩ i))
    (fun i => halfQ (CT755Cell44.leafLo ⟨51, by decide⟩ i)
      (CT755Cell44.leafHi ⟨51, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7709 (main, cell 44 pos 52): `deltaX > 0` on the leaf box. -/
theorem dxp_7709 (x : Fin 6 → ℝ)
    (hx : (CT755Cell44.leafB ⟨52, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell44.leafLo ⟨52, by decide⟩ i)
      (CT755Cell44.leafHi ⟨52, by decide⟩ i))
    (fun i => halfQ (CT755Cell44.leafLo ⟨52, by decide⟩ i)
      (CT755Cell44.leafHi ⟨52, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7710 (main, cell 44 pos 53): `deltaX > 0` on the leaf box. -/
theorem dxp_7710 (x : Fin 6 → ℝ)
    (hx : (CT755Cell44.leafB ⟨53, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell44.leafLo ⟨53, by decide⟩ i)
      (CT755Cell44.leafHi ⟨53, by decide⟩ i))
    (fun i => halfQ (CT755Cell44.leafLo ⟨53, by decide⟩ i)
      (CT755Cell44.leafHi ⟨53, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7713 (main, cell 44 pos 56): `deltaX > 0` on the leaf box. -/
theorem dxp_7713 (x : Fin 6 → ℝ)
    (hx : (CT755Cell44.leafB ⟨56, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell44.leafLo ⟨56, by decide⟩ i)
      (CT755Cell44.leafHi ⟨56, by decide⟩ i))
    (fun i => halfQ (CT755Cell44.leafLo ⟨56, by decide⟩ i)
      (CT755Cell44.leafHi ⟨56, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7714 (main, cell 44 pos 57): `deltaX > 0` on the leaf box. -/
theorem dxp_7714 (x : Fin 6 → ℝ)
    (hx : (CT755Cell44.leafB ⟨57, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell44.leafLo ⟨57, by decide⟩ i)
      (CT755Cell44.leafHi ⟨57, by decide⟩ i))
    (fun i => halfQ (CT755Cell44.leafLo ⟨57, by decide⟩ i)
      (CT755Cell44.leafHi ⟨57, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7715 (main, cell 44 pos 58): `deltaX > 0` on the leaf box. -/
theorem dxp_7715 (x : Fin 6 → ℝ)
    (hx : (CT755Cell44.leafB ⟨58, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell44.leafLo ⟨58, by decide⟩ i)
      (CT755Cell44.leafHi ⟨58, by decide⟩ i))
    (fun i => halfQ (CT755Cell44.leafLo ⟨58, by decide⟩ i)
      (CT755Cell44.leafHi ⟨58, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7718 (main, cell 44 pos 61): `deltaX > 0` on the leaf box. -/
theorem dxp_7718 (x : Fin 6 → ℝ)
    (hx : (CT755Cell44.leafB ⟨61, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell44.leafLo ⟨61, by decide⟩ i)
      (CT755Cell44.leafHi ⟨61, by decide⟩ i))
    (fun i => halfQ (CT755Cell44.leafLo ⟨61, by decide⟩ i)
      (CT755Cell44.leafHi ⟨61, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7719 (main, cell 44 pos 62): `deltaX > 0` on the leaf box. -/
theorem dxp_7719 (x : Fin 6 → ℝ)
    (hx : (CT755Cell44.leafB ⟨62, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell44.leafLo ⟨62, by decide⟩ i)
      (CT755Cell44.leafHi ⟨62, by decide⟩ i))
    (fun i => halfQ (CT755Cell44.leafLo ⟨62, by decide⟩ i)
      (CT755Cell44.leafHi ⟨62, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7720 (main, cell 44 pos 63): `deltaX > 0` on the leaf box. -/
theorem dxp_7720 (x : Fin 6 → ℝ)
    (hx : (CT755Cell44.leafB ⟨63, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell44.leafLo ⟨63, by decide⟩ i)
      (CT755Cell44.leafHi ⟨63, by decide⟩ i))
    (fun i => halfQ (CT755Cell44.leafLo ⟨63, by decide⟩ i)
      (CT755Cell44.leafHi ⟨63, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- The cell leaves as one dispatch. -/
theorem all_leaves (j : Fin 65) : ∀ x : Fin 6 → ℝ,
    (CT755Cell44.leafB j).mem x → SB755.P x := by
  intro x hx
  fin_cases j
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L7657.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell44.leafLo ⟨1, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨1, by decide⟩ i)
        (hx i).1)
      (dxp_7658 x hx)
      (P2LmainB167.L7658.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L7659.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell44.leafLo ⟨3, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨3, by decide⟩ i)
        (hx i).1)
      (dxp_7660 x hx)
      (P2LmainB167.L7660.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell44.leafLo ⟨4, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨4, by decide⟩ i)
        (hx i).1)
      (dxp_7661 x hx)
      (P2LmainB167.L7661.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell44.leafLo ⟨5, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨5, by decide⟩ i)
        (hx i).1)
      (dxp_7662 x hx)
      (P2LmainB167.L7662.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell44.leafLo ⟨6, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨6, by decide⟩ i)
        (hx i).1)
      (dxp_7663 x hx)
      (P2LmainB167.L7663.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell44.leafLo ⟨7, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨7, by decide⟩ i)
        (hx i).1)
      (dxp_7664 x hx)
      (P2LmainB167.L7664.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell44.leafLo ⟨8, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨8, by decide⟩ i)
        (hx i).1)
      (dxp_7665 x hx)
      (P2LmainB167.L7665.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell44.leafLo ⟨9, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨9, by decide⟩ i)
        (hx i).1)
      (dxp_7666 x hx)
      (P2LmainB167.L7666.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell44.leafLo ⟨10, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨10, by decide⟩ i)
        (hx i).1)
      (dxp_7667 x hx)
      (P2LmainB167.L7667.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L7668.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L7669.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L7670.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell44.leafLo ⟨14, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨14, by decide⟩ i)
        (hx i).1)
      (dxp_7671 x hx)
      (P2LmainB167.L7671.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L7672.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L7673.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell44.leafLo ⟨17, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨17, by decide⟩ i)
        (hx i).1)
      (dxp_7674 x hx)
      (P2LmainB167.L7674.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L7675.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell44.leafLo ⟨19, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨19, by decide⟩ i)
        (hx i).1)
      (dxp_7676 x hx)
      (P2LmainB168.L7676.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell44.leafLo ⟨20, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨20, by decide⟩ i)
        (hx i).1)
      (dxp_7677 x hx)
      (P2LmainB168.L7677.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell44.leafLo ⟨21, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨21, by decide⟩ i)
        (hx i).1)
      (dxp_7678 x hx)
      (P2LmainB168.L7678.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell44.leafLo ⟨22, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨22, by decide⟩ i)
        (hx i).1)
      (dxp_7679 x hx)
      (P2LmainB168.L7679.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell44.leafLo ⟨23, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨23, by decide⟩ i)
        (hx i).1)
      (dxp_7680 x hx)
      (P2LmainB168.L7680.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell44.leafLo ⟨24, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨24, by decide⟩ i)
        (hx i).1)
      (dxp_7681 x hx)
      (P2LmainB168.L7681.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell44.leafLo ⟨25, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨25, by decide⟩ i)
        (hx i).1)
      (dxp_7682 x hx)
      (P2LmainB168.L7682.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L7683.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L7684.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell44.leafLo ⟨28, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨28, by decide⟩ i)
        (hx i).1)
      (dxp_7685 x hx)
      (P2LmainB168.L7685.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell44.leafLo ⟨29, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨29, by decide⟩ i)
        (hx i).1)
      (dxp_7686 x hx)
      (P2LmainB168.L7686.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell44.leafLo ⟨30, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨30, by decide⟩ i)
        (hx i).1)
      (dxp_7687 x hx)
      (P2LmainB168.L7687.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell44.leafLo ⟨31, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨31, by decide⟩ i)
        (hx i).1)
      (dxp_7688 x hx)
      (P2LmainB168.L7688.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell44.leafLo ⟨32, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨32, by decide⟩ i)
        (hx i).1)
      (dxp_7689 x hx)
      (P2LmainB168.L7689.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L7690.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L7691.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell44.leafLo ⟨35, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨35, by decide⟩ i)
        (hx i).1)
      (dxp_7692 x hx)
      (P2LmainB168.L7692.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell44.leafLo ⟨36, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨36, by decide⟩ i)
        (hx i).1)
      (dxp_7693 x hx)
      (P2LmainB168.L7693.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell44.leafLo ⟨37, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨37, by decide⟩ i)
        (hx i).1)
      (dxp_7694 x hx)
      (P2LmainB168.L7694.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell44.leafLo ⟨38, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨38, by decide⟩ i)
        (hx i).1)
      (dxp_7695 x hx)
      (P2LmainB168.L7695.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell44.leafLo ⟨39, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨39, by decide⟩ i)
        (hx i).1)
      (dxp_7696 x hx)
      (P2LmainB168.L7696.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L7697.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L7698.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell44.leafLo ⟨42, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨42, by decide⟩ i)
        (hx i).1)
      (dxp_7699 x hx)
      (P2LmainB168.L7699.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell44.leafLo ⟨43, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨43, by decide⟩ i)
        (hx i).1)
      (dxp_7700 x hx)
      (P2LmainB168.L7700.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell44.leafLo ⟨44, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨44, by decide⟩ i)
        (hx i).1)
      (dxp_7701 x hx)
      (P2LmainB168.L7701.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell44.leafLo ⟨45, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨45, by decide⟩ i)
        (hx i).1)
      (dxp_7702 x hx)
      (P2LmainB168.L7702.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell44.leafLo ⟨46, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨46, by decide⟩ i)
        (hx i).1)
      (dxp_7703 x hx)
      (P2LmainB168.L7703.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L7704.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L7705.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell44.leafLo ⟨49, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨49, by decide⟩ i)
        (hx i).1)
      (dxp_7706 x hx)
      (P2LmainB168.L7706.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell44.leafLo ⟨50, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨50, by decide⟩ i)
        (hx i).1)
      (dxp_7707 x hx)
      (P2LmainB168.L7707.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell44.leafLo ⟨51, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨51, by decide⟩ i)
        (hx i).1)
      (dxp_7708 x hx)
      (P2LmainB168.L7708.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell44.leafLo ⟨52, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨52, by decide⟩ i)
        (hx i).1)
      (dxp_7709 x hx)
      (P2LmainB169.L7709.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell44.leafLo ⟨53, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨53, by decide⟩ i)
        (hx i).1)
      (dxp_7710 x hx)
      (P2LmainB169.L7710.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L7711.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L7712.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell44.leafLo ⟨56, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨56, by decide⟩ i)
        (hx i).1)
      (dxp_7713 x hx)
      (P2LmainB169.L7713.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell44.leafLo ⟨57, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨57, by decide⟩ i)
        (hx i).1)
      (dxp_7714 x hx)
      (P2LmainB169.L7714.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell44.leafLo ⟨58, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨58, by decide⟩ i)
        (hx i).1)
      (dxp_7715 x hx)
      (P2LmainB169.L7715.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L7716.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L7717.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell44.leafLo ⟨61, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨61, by decide⟩ i)
        (hx i).1)
      (dxp_7718 x hx)
      (P2LmainB169.L7718.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell44.leafLo ⟨62, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨62, by decide⟩ i)
        (hx i).1)
      (dxp_7719 x hx)
      (P2LmainB169.L7719.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell44.leafLo ⟨63, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨63, by decide⟩ i)
        (hx i).1)
      (dxp_7720 x hx)
      (P2LmainB169.L7720.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L7721.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)

/-- **Cell cover**: the whole cell box satisfies the cover predicate. -/
theorem cell_cover (x : Fin 6 → ℝ) (hx : (SB755.cellBox 44).mem x) :
    SB755.P x :=
  CT755Cell44.coverTree_covers (fun j => all_leaves j) x hx

end

#print axioms cell_cover

end RT755Cell44
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
