/-
P2RT22 — lane `t11-222-land-w1` (2026-12-06).

Cell 22: 282 leaves (main:188, c234:37, c126:8, c135:13, s45:17, s56:19).
Per-leaf disjunct dispatch + the cell cover through `CT755Cell22.coverTree`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.DeltaXTaylor
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Disj
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc126B3
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc135B8
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc234B1
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB69
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB70
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB71
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB72
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB73
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB74
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB75
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB76
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB77
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Ls45B1
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Ls56B2

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot755
namespace RT755Cell22

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero toQ_lt toQ_dZero)

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section

/-- Every cell leaf box has a strictly positive lower corner. -/
theorem leafLo_pos (j : Fin 282) (i : Fin 6) :
    (0 : ℚ) < ((CT755Cell22.leafLo j i).toQ) := by
  have h : (dZero.lt (CT755Cell22.leafLo j i)) = true := by
    revert j i
    decide +kernel
  have h2 := (toQ_lt dZero (CT755Cell22.leafLo j i)).mp h
  rwa [toQ_dZero] at h2

/-- Leaf 3723 (main, cell 22 pos 0): `deltaX > 0` on the leaf box. -/
theorem dxp_3723 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨0, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨0, by decide⟩ i)
      (CT755Cell22.leafHi ⟨0, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨0, by decide⟩ i)
      (CT755Cell22.leafHi ⟨0, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3724 (main, cell 22 pos 1): `deltaX > 0` on the leaf box. -/
theorem dxp_3724 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨1, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨1, by decide⟩ i)
      (CT755Cell22.leafHi ⟨1, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨1, by decide⟩ i)
      (CT755Cell22.leafHi ⟨1, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3725 (main, cell 22 pos 2): `deltaX > 0` on the leaf box. -/
theorem dxp_3725 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨2, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨2, by decide⟩ i)
      (CT755Cell22.leafHi ⟨2, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨2, by decide⟩ i)
      (CT755Cell22.leafHi ⟨2, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3726 (main, cell 22 pos 3): `deltaX > 0` on the leaf box. -/
theorem dxp_3726 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨3, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨3, by decide⟩ i)
      (CT755Cell22.leafHi ⟨3, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨3, by decide⟩ i)
      (CT755Cell22.leafHi ⟨3, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3727 (main, cell 22 pos 4): `deltaX > 0` on the leaf box. -/
theorem dxp_3727 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨4, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨4, by decide⟩ i)
      (CT755Cell22.leafHi ⟨4, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨4, by decide⟩ i)
      (CT755Cell22.leafHi ⟨4, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3728 (main, cell 22 pos 5): `deltaX > 0` on the leaf box. -/
theorem dxp_3728 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨5, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨5, by decide⟩ i)
      (CT755Cell22.leafHi ⟨5, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨5, by decide⟩ i)
      (CT755Cell22.leafHi ⟨5, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3730 (main, cell 22 pos 7): `deltaX > 0` on the leaf box. -/
theorem dxp_3730 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨7, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨7, by decide⟩ i)
      (CT755Cell22.leafHi ⟨7, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨7, by decide⟩ i)
      (CT755Cell22.leafHi ⟨7, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3731 (main, cell 22 pos 8): `deltaX > 0` on the leaf box. -/
theorem dxp_3731 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨8, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨8, by decide⟩ i)
      (CT755Cell22.leafHi ⟨8, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨8, by decide⟩ i)
      (CT755Cell22.leafHi ⟨8, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3733 (main, cell 22 pos 10): `deltaX > 0` on the leaf box. -/
theorem dxp_3733 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨10, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨10, by decide⟩ i)
      (CT755Cell22.leafHi ⟨10, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨10, by decide⟩ i)
      (CT755Cell22.leafHi ⟨10, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3734 (main, cell 22 pos 11): `deltaX > 0` on the leaf box. -/
theorem dxp_3734 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨11, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨11, by decide⟩ i)
      (CT755Cell22.leafHi ⟨11, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨11, by decide⟩ i)
      (CT755Cell22.leafHi ⟨11, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3735 (main, cell 22 pos 12): `deltaX > 0` on the leaf box. -/
theorem dxp_3735 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨12, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨12, by decide⟩ i)
      (CT755Cell22.leafHi ⟨12, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨12, by decide⟩ i)
      (CT755Cell22.leafHi ⟨12, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3736 (main, cell 22 pos 13): `deltaX > 0` on the leaf box. -/
theorem dxp_3736 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨13, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨13, by decide⟩ i)
      (CT755Cell22.leafHi ⟨13, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨13, by decide⟩ i)
      (CT755Cell22.leafHi ⟨13, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3737 (main, cell 22 pos 14): `deltaX > 0` on the leaf box. -/
theorem dxp_3737 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨14, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨14, by decide⟩ i)
      (CT755Cell22.leafHi ⟨14, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨14, by decide⟩ i)
      (CT755Cell22.leafHi ⟨14, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3738 (main, cell 22 pos 15): `deltaX > 0` on the leaf box. -/
theorem dxp_3738 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨15, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨15, by decide⟩ i)
      (CT755Cell22.leafHi ⟨15, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨15, by decide⟩ i)
      (CT755Cell22.leafHi ⟨15, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3739 (main, cell 22 pos 16): `deltaX > 0` on the leaf box. -/
theorem dxp_3739 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨16, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨16, by decide⟩ i)
      (CT755Cell22.leafHi ⟨16, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨16, by decide⟩ i)
      (CT755Cell22.leafHi ⟨16, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3740 (main, cell 22 pos 17): `deltaX > 0` on the leaf box. -/
theorem dxp_3740 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨17, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨17, by decide⟩ i)
      (CT755Cell22.leafHi ⟨17, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨17, by decide⟩ i)
      (CT755Cell22.leafHi ⟨17, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3741 (main, cell 22 pos 18): `deltaX > 0` on the leaf box. -/
theorem dxp_3741 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨18, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨18, by decide⟩ i)
      (CT755Cell22.leafHi ⟨18, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨18, by decide⟩ i)
      (CT755Cell22.leafHi ⟨18, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3742 (main, cell 22 pos 19): `deltaX > 0` on the leaf box. -/
theorem dxp_3742 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨19, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨19, by decide⟩ i)
      (CT755Cell22.leafHi ⟨19, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨19, by decide⟩ i)
      (CT755Cell22.leafHi ⟨19, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3743 (main, cell 22 pos 20): `deltaX > 0` on the leaf box. -/
theorem dxp_3743 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨20, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨20, by decide⟩ i)
      (CT755Cell22.leafHi ⟨20, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨20, by decide⟩ i)
      (CT755Cell22.leafHi ⟨20, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3744 (main, cell 22 pos 21): `deltaX > 0` on the leaf box. -/
theorem dxp_3744 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨21, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨21, by decide⟩ i)
      (CT755Cell22.leafHi ⟨21, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨21, by decide⟩ i)
      (CT755Cell22.leafHi ⟨21, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3745 (main, cell 22 pos 22): `deltaX > 0` on the leaf box. -/
theorem dxp_3745 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨22, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨22, by decide⟩ i)
      (CT755Cell22.leafHi ⟨22, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨22, by decide⟩ i)
      (CT755Cell22.leafHi ⟨22, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3746 (main, cell 22 pos 23): `deltaX > 0` on the leaf box. -/
theorem dxp_3746 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨23, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨23, by decide⟩ i)
      (CT755Cell22.leafHi ⟨23, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨23, by decide⟩ i)
      (CT755Cell22.leafHi ⟨23, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3748 (main, cell 22 pos 25): `deltaX > 0` on the leaf box. -/
theorem dxp_3748 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨25, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨25, by decide⟩ i)
      (CT755Cell22.leafHi ⟨25, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨25, by decide⟩ i)
      (CT755Cell22.leafHi ⟨25, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3749 (main, cell 22 pos 26): `deltaX > 0` on the leaf box. -/
theorem dxp_3749 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨26, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨26, by decide⟩ i)
      (CT755Cell22.leafHi ⟨26, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨26, by decide⟩ i)
      (CT755Cell22.leafHi ⟨26, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3750 (main, cell 22 pos 27): `deltaX > 0` on the leaf box. -/
theorem dxp_3750 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨27, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨27, by decide⟩ i)
      (CT755Cell22.leafHi ⟨27, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨27, by decide⟩ i)
      (CT755Cell22.leafHi ⟨27, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3753 (main, cell 22 pos 30): `deltaX > 0` on the leaf box. -/
theorem dxp_3753 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨30, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨30, by decide⟩ i)
      (CT755Cell22.leafHi ⟨30, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨30, by decide⟩ i)
      (CT755Cell22.leafHi ⟨30, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3754 (main, cell 22 pos 31): `deltaX > 0` on the leaf box. -/
theorem dxp_3754 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨31, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨31, by decide⟩ i)
      (CT755Cell22.leafHi ⟨31, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨31, by decide⟩ i)
      (CT755Cell22.leafHi ⟨31, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3758 (main, cell 22 pos 35): `deltaX > 0` on the leaf box. -/
theorem dxp_3758 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨35, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨35, by decide⟩ i)
      (CT755Cell22.leafHi ⟨35, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨35, by decide⟩ i)
      (CT755Cell22.leafHi ⟨35, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3761 (main, cell 22 pos 38): `deltaX > 0` on the leaf box. -/
theorem dxp_3761 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨38, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨38, by decide⟩ i)
      (CT755Cell22.leafHi ⟨38, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨38, by decide⟩ i)
      (CT755Cell22.leafHi ⟨38, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3762 (main, cell 22 pos 39): `deltaX > 0` on the leaf box. -/
theorem dxp_3762 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨39, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨39, by decide⟩ i)
      (CT755Cell22.leafHi ⟨39, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨39, by decide⟩ i)
      (CT755Cell22.leafHi ⟨39, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3765 (main, cell 22 pos 42): `deltaX > 0` on the leaf box. -/
theorem dxp_3765 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨42, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨42, by decide⟩ i)
      (CT755Cell22.leafHi ⟨42, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨42, by decide⟩ i)
      (CT755Cell22.leafHi ⟨42, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3768 (main, cell 22 pos 45): `deltaX > 0` on the leaf box. -/
theorem dxp_3768 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨45, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨45, by decide⟩ i)
      (CT755Cell22.leafHi ⟨45, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨45, by decide⟩ i)
      (CT755Cell22.leafHi ⟨45, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3769 (main, cell 22 pos 46): `deltaX > 0` on the leaf box. -/
theorem dxp_3769 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨46, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨46, by decide⟩ i)
      (CT755Cell22.leafHi ⟨46, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨46, by decide⟩ i)
      (CT755Cell22.leafHi ⟨46, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3771 (main, cell 22 pos 48): `deltaX > 0` on the leaf box. -/
theorem dxp_3771 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨48, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨48, by decide⟩ i)
      (CT755Cell22.leafHi ⟨48, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨48, by decide⟩ i)
      (CT755Cell22.leafHi ⟨48, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3773 (main, cell 22 pos 50): `deltaX > 0` on the leaf box. -/
theorem dxp_3773 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨50, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨50, by decide⟩ i)
      (CT755Cell22.leafHi ⟨50, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨50, by decide⟩ i)
      (CT755Cell22.leafHi ⟨50, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3774 (main, cell 22 pos 51): `deltaX > 0` on the leaf box. -/
theorem dxp_3774 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨51, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨51, by decide⟩ i)
      (CT755Cell22.leafHi ⟨51, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨51, by decide⟩ i)
      (CT755Cell22.leafHi ⟨51, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3777 (main, cell 22 pos 54): `deltaX > 0` on the leaf box. -/
theorem dxp_3777 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨54, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨54, by decide⟩ i)
      (CT755Cell22.leafHi ⟨54, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨54, by decide⟩ i)
      (CT755Cell22.leafHi ⟨54, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3778 (main, cell 22 pos 55): `deltaX > 0` on the leaf box. -/
theorem dxp_3778 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨55, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨55, by decide⟩ i)
      (CT755Cell22.leafHi ⟨55, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨55, by decide⟩ i)
      (CT755Cell22.leafHi ⟨55, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3779 (main, cell 22 pos 56): `deltaX > 0` on the leaf box. -/
theorem dxp_3779 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨56, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨56, by decide⟩ i)
      (CT755Cell22.leafHi ⟨56, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨56, by decide⟩ i)
      (CT755Cell22.leafHi ⟨56, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3780 (main, cell 22 pos 57): `deltaX > 0` on the leaf box. -/
theorem dxp_3780 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨57, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨57, by decide⟩ i)
      (CT755Cell22.leafHi ⟨57, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨57, by decide⟩ i)
      (CT755Cell22.leafHi ⟨57, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3781 (main, cell 22 pos 58): `deltaX > 0` on the leaf box. -/
theorem dxp_3781 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨58, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨58, by decide⟩ i)
      (CT755Cell22.leafHi ⟨58, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨58, by decide⟩ i)
      (CT755Cell22.leafHi ⟨58, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3783 (main, cell 22 pos 60): `deltaX > 0` on the leaf box. -/
theorem dxp_3783 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨60, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨60, by decide⟩ i)
      (CT755Cell22.leafHi ⟨60, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨60, by decide⟩ i)
      (CT755Cell22.leafHi ⟨60, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3784 (main, cell 22 pos 61): `deltaX > 0` on the leaf box. -/
theorem dxp_3784 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨61, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨61, by decide⟩ i)
      (CT755Cell22.leafHi ⟨61, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨61, by decide⟩ i)
      (CT755Cell22.leafHi ⟨61, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3786 (main, cell 22 pos 63): `deltaX > 0` on the leaf box. -/
theorem dxp_3786 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨63, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨63, by decide⟩ i)
      (CT755Cell22.leafHi ⟨63, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨63, by decide⟩ i)
      (CT755Cell22.leafHi ⟨63, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3787 (main, cell 22 pos 64): `deltaX > 0` on the leaf box. -/
theorem dxp_3787 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨64, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨64, by decide⟩ i)
      (CT755Cell22.leafHi ⟨64, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨64, by decide⟩ i)
      (CT755Cell22.leafHi ⟨64, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3789 (main, cell 22 pos 66): `deltaX > 0` on the leaf box. -/
theorem dxp_3789 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨66, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨66, by decide⟩ i)
      (CT755Cell22.leafHi ⟨66, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨66, by decide⟩ i)
      (CT755Cell22.leafHi ⟨66, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3792 (main, cell 22 pos 69): `deltaX > 0` on the leaf box. -/
theorem dxp_3792 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨69, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨69, by decide⟩ i)
      (CT755Cell22.leafHi ⟨69, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨69, by decide⟩ i)
      (CT755Cell22.leafHi ⟨69, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3794 (main, cell 22 pos 71): `deltaX > 0` on the leaf box. -/
theorem dxp_3794 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨71, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨71, by decide⟩ i)
      (CT755Cell22.leafHi ⟨71, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨71, by decide⟩ i)
      (CT755Cell22.leafHi ⟨71, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3795 (main, cell 22 pos 72): `deltaX > 0` on the leaf box. -/
theorem dxp_3795 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨72, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨72, by decide⟩ i)
      (CT755Cell22.leafHi ⟨72, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨72, by decide⟩ i)
      (CT755Cell22.leafHi ⟨72, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3796 (main, cell 22 pos 73): `deltaX > 0` on the leaf box. -/
theorem dxp_3796 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨73, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨73, by decide⟩ i)
      (CT755Cell22.leafHi ⟨73, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨73, by decide⟩ i)
      (CT755Cell22.leafHi ⟨73, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3797 (main, cell 22 pos 74): `deltaX > 0` on the leaf box. -/
theorem dxp_3797 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨74, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨74, by decide⟩ i)
      (CT755Cell22.leafHi ⟨74, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨74, by decide⟩ i)
      (CT755Cell22.leafHi ⟨74, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3798 (main, cell 22 pos 75): `deltaX > 0` on the leaf box. -/
theorem dxp_3798 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨75, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨75, by decide⟩ i)
      (CT755Cell22.leafHi ⟨75, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨75, by decide⟩ i)
      (CT755Cell22.leafHi ⟨75, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3799 (main, cell 22 pos 76): `deltaX > 0` on the leaf box. -/
theorem dxp_3799 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨76, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨76, by decide⟩ i)
      (CT755Cell22.leafHi ⟨76, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨76, by decide⟩ i)
      (CT755Cell22.leafHi ⟨76, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3800 (main, cell 22 pos 77): `deltaX > 0` on the leaf box. -/
theorem dxp_3800 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨77, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨77, by decide⟩ i)
      (CT755Cell22.leafHi ⟨77, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨77, by decide⟩ i)
      (CT755Cell22.leafHi ⟨77, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3801 (main, cell 22 pos 78): `deltaX > 0` on the leaf box. -/
theorem dxp_3801 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨78, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨78, by decide⟩ i)
      (CT755Cell22.leafHi ⟨78, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨78, by decide⟩ i)
      (CT755Cell22.leafHi ⟨78, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3802 (main, cell 22 pos 79): `deltaX > 0` on the leaf box. -/
theorem dxp_3802 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨79, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨79, by decide⟩ i)
      (CT755Cell22.leafHi ⟨79, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨79, by decide⟩ i)
      (CT755Cell22.leafHi ⟨79, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3803 (main, cell 22 pos 80): `deltaX > 0` on the leaf box. -/
theorem dxp_3803 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨80, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨80, by decide⟩ i)
      (CT755Cell22.leafHi ⟨80, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨80, by decide⟩ i)
      (CT755Cell22.leafHi ⟨80, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3804 (main, cell 22 pos 81): `deltaX > 0` on the leaf box. -/
theorem dxp_3804 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨81, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨81, by decide⟩ i)
      (CT755Cell22.leafHi ⟨81, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨81, by decide⟩ i)
      (CT755Cell22.leafHi ⟨81, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3805 (main, cell 22 pos 82): `deltaX > 0` on the leaf box. -/
theorem dxp_3805 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨82, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨82, by decide⟩ i)
      (CT755Cell22.leafHi ⟨82, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨82, by decide⟩ i)
      (CT755Cell22.leafHi ⟨82, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3806 (main, cell 22 pos 83): `deltaX > 0` on the leaf box. -/
theorem dxp_3806 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨83, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨83, by decide⟩ i)
      (CT755Cell22.leafHi ⟨83, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨83, by decide⟩ i)
      (CT755Cell22.leafHi ⟨83, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3807 (main, cell 22 pos 84): `deltaX > 0` on the leaf box. -/
theorem dxp_3807 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨84, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨84, by decide⟩ i)
      (CT755Cell22.leafHi ⟨84, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨84, by decide⟩ i)
      (CT755Cell22.leafHi ⟨84, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3809 (main, cell 22 pos 86): `deltaX > 0` on the leaf box. -/
theorem dxp_3809 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨86, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨86, by decide⟩ i)
      (CT755Cell22.leafHi ⟨86, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨86, by decide⟩ i)
      (CT755Cell22.leafHi ⟨86, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3810 (main, cell 22 pos 87): `deltaX > 0` on the leaf box. -/
theorem dxp_3810 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨87, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨87, by decide⟩ i)
      (CT755Cell22.leafHi ⟨87, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨87, by decide⟩ i)
      (CT755Cell22.leafHi ⟨87, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3811 (main, cell 22 pos 88): `deltaX > 0` on the leaf box. -/
theorem dxp_3811 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨88, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨88, by decide⟩ i)
      (CT755Cell22.leafHi ⟨88, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨88, by decide⟩ i)
      (CT755Cell22.leafHi ⟨88, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3812 (main, cell 22 pos 89): `deltaX > 0` on the leaf box. -/
theorem dxp_3812 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨89, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨89, by decide⟩ i)
      (CT755Cell22.leafHi ⟨89, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨89, by decide⟩ i)
      (CT755Cell22.leafHi ⟨89, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3814 (main, cell 22 pos 91): `deltaX > 0` on the leaf box. -/
theorem dxp_3814 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨91, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨91, by decide⟩ i)
      (CT755Cell22.leafHi ⟨91, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨91, by decide⟩ i)
      (CT755Cell22.leafHi ⟨91, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3816 (main, cell 22 pos 93): `deltaX > 0` on the leaf box. -/
theorem dxp_3816 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨93, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨93, by decide⟩ i)
      (CT755Cell22.leafHi ⟨93, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨93, by decide⟩ i)
      (CT755Cell22.leafHi ⟨93, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3817 (main, cell 22 pos 94): `deltaX > 0` on the leaf box. -/
theorem dxp_3817 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨94, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨94, by decide⟩ i)
      (CT755Cell22.leafHi ⟨94, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨94, by decide⟩ i)
      (CT755Cell22.leafHi ⟨94, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3818 (main, cell 22 pos 95): `deltaX > 0` on the leaf box. -/
theorem dxp_3818 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨95, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨95, by decide⟩ i)
      (CT755Cell22.leafHi ⟨95, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨95, by decide⟩ i)
      (CT755Cell22.leafHi ⟨95, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3819 (main, cell 22 pos 96): `deltaX > 0` on the leaf box. -/
theorem dxp_3819 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨96, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨96, by decide⟩ i)
      (CT755Cell22.leafHi ⟨96, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨96, by decide⟩ i)
      (CT755Cell22.leafHi ⟨96, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3820 (main, cell 22 pos 97): `deltaX > 0` on the leaf box. -/
theorem dxp_3820 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨97, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨97, by decide⟩ i)
      (CT755Cell22.leafHi ⟨97, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨97, by decide⟩ i)
      (CT755Cell22.leafHi ⟨97, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3821 (main, cell 22 pos 98): `deltaX > 0` on the leaf box. -/
theorem dxp_3821 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨98, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨98, by decide⟩ i)
      (CT755Cell22.leafHi ⟨98, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨98, by decide⟩ i)
      (CT755Cell22.leafHi ⟨98, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3822 (main, cell 22 pos 99): `deltaX > 0` on the leaf box. -/
theorem dxp_3822 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨99, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨99, by decide⟩ i)
      (CT755Cell22.leafHi ⟨99, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨99, by decide⟩ i)
      (CT755Cell22.leafHi ⟨99, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3823 (main, cell 22 pos 100): `deltaX > 0` on the leaf box. -/
theorem dxp_3823 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨100, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨100, by decide⟩ i)
      (CT755Cell22.leafHi ⟨100, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨100, by decide⟩ i)
      (CT755Cell22.leafHi ⟨100, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3824 (main, cell 22 pos 101): `deltaX > 0` on the leaf box. -/
theorem dxp_3824 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨101, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨101, by decide⟩ i)
      (CT755Cell22.leafHi ⟨101, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨101, by decide⟩ i)
      (CT755Cell22.leafHi ⟨101, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3826 (main, cell 22 pos 103): `deltaX > 0` on the leaf box. -/
theorem dxp_3826 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨103, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨103, by decide⟩ i)
      (CT755Cell22.leafHi ⟨103, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨103, by decide⟩ i)
      (CT755Cell22.leafHi ⟨103, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3827 (main, cell 22 pos 104): `deltaX > 0` on the leaf box. -/
theorem dxp_3827 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨104, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨104, by decide⟩ i)
      (CT755Cell22.leafHi ⟨104, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨104, by decide⟩ i)
      (CT755Cell22.leafHi ⟨104, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3828 (main, cell 22 pos 105): `deltaX > 0` on the leaf box. -/
theorem dxp_3828 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨105, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨105, by decide⟩ i)
      (CT755Cell22.leafHi ⟨105, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨105, by decide⟩ i)
      (CT755Cell22.leafHi ⟨105, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3829 (main, cell 22 pos 106): `deltaX > 0` on the leaf box. -/
theorem dxp_3829 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨106, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨106, by decide⟩ i)
      (CT755Cell22.leafHi ⟨106, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨106, by decide⟩ i)
      (CT755Cell22.leafHi ⟨106, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3830 (main, cell 22 pos 107): `deltaX > 0` on the leaf box. -/
theorem dxp_3830 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨107, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨107, by decide⟩ i)
      (CT755Cell22.leafHi ⟨107, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨107, by decide⟩ i)
      (CT755Cell22.leafHi ⟨107, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3832 (main, cell 22 pos 109): `deltaX > 0` on the leaf box. -/
theorem dxp_3832 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨109, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨109, by decide⟩ i)
      (CT755Cell22.leafHi ⟨109, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨109, by decide⟩ i)
      (CT755Cell22.leafHi ⟨109, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3834 (main, cell 22 pos 111): `deltaX > 0` on the leaf box. -/
theorem dxp_3834 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨111, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨111, by decide⟩ i)
      (CT755Cell22.leafHi ⟨111, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨111, by decide⟩ i)
      (CT755Cell22.leafHi ⟨111, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3837 (main, cell 22 pos 114): `deltaX > 0` on the leaf box. -/
theorem dxp_3837 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨114, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨114, by decide⟩ i)
      (CT755Cell22.leafHi ⟨114, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨114, by decide⟩ i)
      (CT755Cell22.leafHi ⟨114, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3840 (main, cell 22 pos 117): `deltaX > 0` on the leaf box. -/
theorem dxp_3840 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨117, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨117, by decide⟩ i)
      (CT755Cell22.leafHi ⟨117, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨117, by decide⟩ i)
      (CT755Cell22.leafHi ⟨117, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3843 (main, cell 22 pos 120): `deltaX > 0` on the leaf box. -/
theorem dxp_3843 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨120, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨120, by decide⟩ i)
      (CT755Cell22.leafHi ⟨120, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨120, by decide⟩ i)
      (CT755Cell22.leafHi ⟨120, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3845 (main, cell 22 pos 122): `deltaX > 0` on the leaf box. -/
theorem dxp_3845 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨122, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨122, by decide⟩ i)
      (CT755Cell22.leafHi ⟨122, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨122, by decide⟩ i)
      (CT755Cell22.leafHi ⟨122, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3846 (main, cell 22 pos 123): `deltaX > 0` on the leaf box. -/
theorem dxp_3846 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨123, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨123, by decide⟩ i)
      (CT755Cell22.leafHi ⟨123, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨123, by decide⟩ i)
      (CT755Cell22.leafHi ⟨123, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3848 (main, cell 22 pos 125): `deltaX > 0` on the leaf box. -/
theorem dxp_3848 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨125, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨125, by decide⟩ i)
      (CT755Cell22.leafHi ⟨125, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨125, by decide⟩ i)
      (CT755Cell22.leafHi ⟨125, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3849 (main, cell 22 pos 126): `deltaX > 0` on the leaf box. -/
theorem dxp_3849 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨126, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨126, by decide⟩ i)
      (CT755Cell22.leafHi ⟨126, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨126, by decide⟩ i)
      (CT755Cell22.leafHi ⟨126, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3850 (main, cell 22 pos 127): `deltaX > 0` on the leaf box. -/
theorem dxp_3850 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨127, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨127, by decide⟩ i)
      (CT755Cell22.leafHi ⟨127, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨127, by decide⟩ i)
      (CT755Cell22.leafHi ⟨127, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3852 (main, cell 22 pos 129): `deltaX > 0` on the leaf box. -/
theorem dxp_3852 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨129, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨129, by decide⟩ i)
      (CT755Cell22.leafHi ⟨129, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨129, by decide⟩ i)
      (CT755Cell22.leafHi ⟨129, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3853 (main, cell 22 pos 130): `deltaX > 0` on the leaf box. -/
theorem dxp_3853 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨130, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨130, by decide⟩ i)
      (CT755Cell22.leafHi ⟨130, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨130, by decide⟩ i)
      (CT755Cell22.leafHi ⟨130, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3854 (main, cell 22 pos 131): `deltaX > 0` on the leaf box. -/
theorem dxp_3854 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨131, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨131, by decide⟩ i)
      (CT755Cell22.leafHi ⟨131, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨131, by decide⟩ i)
      (CT755Cell22.leafHi ⟨131, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3856 (main, cell 22 pos 133): `deltaX > 0` on the leaf box. -/
theorem dxp_3856 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨133, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨133, by decide⟩ i)
      (CT755Cell22.leafHi ⟨133, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨133, by decide⟩ i)
      (CT755Cell22.leafHi ⟨133, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3857 (main, cell 22 pos 134): `deltaX > 0` on the leaf box. -/
theorem dxp_3857 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨134, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨134, by decide⟩ i)
      (CT755Cell22.leafHi ⟨134, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨134, by decide⟩ i)
      (CT755Cell22.leafHi ⟨134, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3858 (main, cell 22 pos 135): `deltaX > 0` on the leaf box. -/
theorem dxp_3858 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨135, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨135, by decide⟩ i)
      (CT755Cell22.leafHi ⟨135, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨135, by decide⟩ i)
      (CT755Cell22.leafHi ⟨135, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3860 (main, cell 22 pos 137): `deltaX > 0` on the leaf box. -/
theorem dxp_3860 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨137, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨137, by decide⟩ i)
      (CT755Cell22.leafHi ⟨137, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨137, by decide⟩ i)
      (CT755Cell22.leafHi ⟨137, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3861 (main, cell 22 pos 138): `deltaX > 0` on the leaf box. -/
theorem dxp_3861 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨138, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨138, by decide⟩ i)
      (CT755Cell22.leafHi ⟨138, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨138, by decide⟩ i)
      (CT755Cell22.leafHi ⟨138, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3862 (main, cell 22 pos 139): `deltaX > 0` on the leaf box. -/
theorem dxp_3862 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨139, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨139, by decide⟩ i)
      (CT755Cell22.leafHi ⟨139, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨139, by decide⟩ i)
      (CT755Cell22.leafHi ⟨139, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3863 (main, cell 22 pos 140): `deltaX > 0` on the leaf box. -/
theorem dxp_3863 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨140, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨140, by decide⟩ i)
      (CT755Cell22.leafHi ⟨140, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨140, by decide⟩ i)
      (CT755Cell22.leafHi ⟨140, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3864 (main, cell 22 pos 141): `deltaX > 0` on the leaf box. -/
theorem dxp_3864 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨141, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨141, by decide⟩ i)
      (CT755Cell22.leafHi ⟨141, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨141, by decide⟩ i)
      (CT755Cell22.leafHi ⟨141, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3866 (main, cell 22 pos 143): `deltaX > 0` on the leaf box. -/
theorem dxp_3866 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨143, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨143, by decide⟩ i)
      (CT755Cell22.leafHi ⟨143, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨143, by decide⟩ i)
      (CT755Cell22.leafHi ⟨143, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3868 (main, cell 22 pos 145): `deltaX > 0` on the leaf box. -/
theorem dxp_3868 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨145, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨145, by decide⟩ i)
      (CT755Cell22.leafHi ⟨145, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨145, by decide⟩ i)
      (CT755Cell22.leafHi ⟨145, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3869 (main, cell 22 pos 146): `deltaX > 0` on the leaf box. -/
theorem dxp_3869 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨146, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨146, by decide⟩ i)
      (CT755Cell22.leafHi ⟨146, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨146, by decide⟩ i)
      (CT755Cell22.leafHi ⟨146, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3870 (main, cell 22 pos 147): `deltaX > 0` on the leaf box. -/
theorem dxp_3870 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨147, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨147, by decide⟩ i)
      (CT755Cell22.leafHi ⟨147, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨147, by decide⟩ i)
      (CT755Cell22.leafHi ⟨147, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3871 (main, cell 22 pos 148): `deltaX > 0` on the leaf box. -/
theorem dxp_3871 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨148, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨148, by decide⟩ i)
      (CT755Cell22.leafHi ⟨148, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨148, by decide⟩ i)
      (CT755Cell22.leafHi ⟨148, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3872 (main, cell 22 pos 149): `deltaX > 0` on the leaf box. -/
theorem dxp_3872 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨149, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨149, by decide⟩ i)
      (CT755Cell22.leafHi ⟨149, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨149, by decide⟩ i)
      (CT755Cell22.leafHi ⟨149, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3874 (main, cell 22 pos 151): `deltaX > 0` on the leaf box. -/
theorem dxp_3874 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨151, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨151, by decide⟩ i)
      (CT755Cell22.leafHi ⟨151, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨151, by decide⟩ i)
      (CT755Cell22.leafHi ⟨151, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3876 (main, cell 22 pos 153): `deltaX > 0` on the leaf box. -/
theorem dxp_3876 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨153, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨153, by decide⟩ i)
      (CT755Cell22.leafHi ⟨153, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨153, by decide⟩ i)
      (CT755Cell22.leafHi ⟨153, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3877 (main, cell 22 pos 154): `deltaX > 0` on the leaf box. -/
theorem dxp_3877 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨154, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨154, by decide⟩ i)
      (CT755Cell22.leafHi ⟨154, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨154, by decide⟩ i)
      (CT755Cell22.leafHi ⟨154, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3878 (main, cell 22 pos 155): `deltaX > 0` on the leaf box. -/
theorem dxp_3878 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨155, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨155, by decide⟩ i)
      (CT755Cell22.leafHi ⟨155, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨155, by decide⟩ i)
      (CT755Cell22.leafHi ⟨155, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3879 (main, cell 22 pos 156): `deltaX > 0` on the leaf box. -/
theorem dxp_3879 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨156, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨156, by decide⟩ i)
      (CT755Cell22.leafHi ⟨156, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨156, by decide⟩ i)
      (CT755Cell22.leafHi ⟨156, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3880 (main, cell 22 pos 157): `deltaX > 0` on the leaf box. -/
theorem dxp_3880 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨157, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨157, by decide⟩ i)
      (CT755Cell22.leafHi ⟨157, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨157, by decide⟩ i)
      (CT755Cell22.leafHi ⟨157, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3881 (main, cell 22 pos 158): `deltaX > 0` on the leaf box. -/
theorem dxp_3881 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨158, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨158, by decide⟩ i)
      (CT755Cell22.leafHi ⟨158, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨158, by decide⟩ i)
      (CT755Cell22.leafHi ⟨158, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3882 (main, cell 22 pos 159): `deltaX > 0` on the leaf box. -/
theorem dxp_3882 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨159, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨159, by decide⟩ i)
      (CT755Cell22.leafHi ⟨159, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨159, by decide⟩ i)
      (CT755Cell22.leafHi ⟨159, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3883 (main, cell 22 pos 160): `deltaX > 0` on the leaf box. -/
theorem dxp_3883 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨160, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨160, by decide⟩ i)
      (CT755Cell22.leafHi ⟨160, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨160, by decide⟩ i)
      (CT755Cell22.leafHi ⟨160, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3884 (main, cell 22 pos 161): `deltaX > 0` on the leaf box. -/
theorem dxp_3884 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨161, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨161, by decide⟩ i)
      (CT755Cell22.leafHi ⟨161, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨161, by decide⟩ i)
      (CT755Cell22.leafHi ⟨161, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3886 (main, cell 22 pos 163): `deltaX > 0` on the leaf box. -/
theorem dxp_3886 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨163, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨163, by decide⟩ i)
      (CT755Cell22.leafHi ⟨163, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨163, by decide⟩ i)
      (CT755Cell22.leafHi ⟨163, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3887 (main, cell 22 pos 164): `deltaX > 0` on the leaf box. -/
theorem dxp_3887 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨164, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨164, by decide⟩ i)
      (CT755Cell22.leafHi ⟨164, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨164, by decide⟩ i)
      (CT755Cell22.leafHi ⟨164, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3889 (main, cell 22 pos 166): `deltaX > 0` on the leaf box. -/
theorem dxp_3889 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨166, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨166, by decide⟩ i)
      (CT755Cell22.leafHi ⟨166, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨166, by decide⟩ i)
      (CT755Cell22.leafHi ⟨166, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3890 (main, cell 22 pos 167): `deltaX > 0` on the leaf box. -/
theorem dxp_3890 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨167, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨167, by decide⟩ i)
      (CT755Cell22.leafHi ⟨167, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨167, by decide⟩ i)
      (CT755Cell22.leafHi ⟨167, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3891 (main, cell 22 pos 168): `deltaX > 0` on the leaf box. -/
theorem dxp_3891 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨168, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨168, by decide⟩ i)
      (CT755Cell22.leafHi ⟨168, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨168, by decide⟩ i)
      (CT755Cell22.leafHi ⟨168, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3892 (main, cell 22 pos 169): `deltaX > 0` on the leaf box. -/
theorem dxp_3892 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨169, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨169, by decide⟩ i)
      (CT755Cell22.leafHi ⟨169, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨169, by decide⟩ i)
      (CT755Cell22.leafHi ⟨169, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3893 (main, cell 22 pos 170): `deltaX > 0` on the leaf box. -/
theorem dxp_3893 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨170, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨170, by decide⟩ i)
      (CT755Cell22.leafHi ⟨170, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨170, by decide⟩ i)
      (CT755Cell22.leafHi ⟨170, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3894 (main, cell 22 pos 171): `deltaX > 0` on the leaf box. -/
theorem dxp_3894 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨171, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨171, by decide⟩ i)
      (CT755Cell22.leafHi ⟨171, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨171, by decide⟩ i)
      (CT755Cell22.leafHi ⟨171, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3895 (main, cell 22 pos 172): `deltaX > 0` on the leaf box. -/
theorem dxp_3895 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨172, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨172, by decide⟩ i)
      (CT755Cell22.leafHi ⟨172, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨172, by decide⟩ i)
      (CT755Cell22.leafHi ⟨172, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3898 (main, cell 22 pos 175): `deltaX > 0` on the leaf box. -/
theorem dxp_3898 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨175, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨175, by decide⟩ i)
      (CT755Cell22.leafHi ⟨175, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨175, by decide⟩ i)
      (CT755Cell22.leafHi ⟨175, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3900 (main, cell 22 pos 177): `deltaX > 0` on the leaf box. -/
theorem dxp_3900 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨177, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨177, by decide⟩ i)
      (CT755Cell22.leafHi ⟨177, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨177, by decide⟩ i)
      (CT755Cell22.leafHi ⟨177, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3901 (main, cell 22 pos 178): `deltaX > 0` on the leaf box. -/
theorem dxp_3901 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨178, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨178, by decide⟩ i)
      (CT755Cell22.leafHi ⟨178, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨178, by decide⟩ i)
      (CT755Cell22.leafHi ⟨178, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3904 (main, cell 22 pos 181): `deltaX > 0` on the leaf box. -/
theorem dxp_3904 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨181, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨181, by decide⟩ i)
      (CT755Cell22.leafHi ⟨181, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨181, by decide⟩ i)
      (CT755Cell22.leafHi ⟨181, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3906 (main, cell 22 pos 183): `deltaX > 0` on the leaf box. -/
theorem dxp_3906 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨183, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨183, by decide⟩ i)
      (CT755Cell22.leafHi ⟨183, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨183, by decide⟩ i)
      (CT755Cell22.leafHi ⟨183, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3907 (main, cell 22 pos 184): `deltaX > 0` on the leaf box. -/
theorem dxp_3907 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨184, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨184, by decide⟩ i)
      (CT755Cell22.leafHi ⟨184, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨184, by decide⟩ i)
      (CT755Cell22.leafHi ⟨184, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3909 (main, cell 22 pos 186): `deltaX > 0` on the leaf box. -/
theorem dxp_3909 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨186, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨186, by decide⟩ i)
      (CT755Cell22.leafHi ⟨186, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨186, by decide⟩ i)
      (CT755Cell22.leafHi ⟨186, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3911 (main, cell 22 pos 188): `deltaX > 0` on the leaf box. -/
theorem dxp_3911 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨188, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨188, by decide⟩ i)
      (CT755Cell22.leafHi ⟨188, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨188, by decide⟩ i)
      (CT755Cell22.leafHi ⟨188, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3913 (main, cell 22 pos 190): `deltaX > 0` on the leaf box. -/
theorem dxp_3913 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨190, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨190, by decide⟩ i)
      (CT755Cell22.leafHi ⟨190, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨190, by decide⟩ i)
      (CT755Cell22.leafHi ⟨190, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3915 (main, cell 22 pos 192): `deltaX > 0` on the leaf box. -/
theorem dxp_3915 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨192, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨192, by decide⟩ i)
      (CT755Cell22.leafHi ⟨192, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨192, by decide⟩ i)
      (CT755Cell22.leafHi ⟨192, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3918 (main, cell 22 pos 195): `deltaX > 0` on the leaf box. -/
theorem dxp_3918 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨195, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨195, by decide⟩ i)
      (CT755Cell22.leafHi ⟨195, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨195, by decide⟩ i)
      (CT755Cell22.leafHi ⟨195, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3919 (main, cell 22 pos 196): `deltaX > 0` on the leaf box. -/
theorem dxp_3919 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨196, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨196, by decide⟩ i)
      (CT755Cell22.leafHi ⟨196, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨196, by decide⟩ i)
      (CT755Cell22.leafHi ⟨196, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3923 (main, cell 22 pos 200): `deltaX > 0` on the leaf box. -/
theorem dxp_3923 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨200, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨200, by decide⟩ i)
      (CT755Cell22.leafHi ⟨200, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨200, by decide⟩ i)
      (CT755Cell22.leafHi ⟨200, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3924 (main, cell 22 pos 201): `deltaX > 0` on the leaf box. -/
theorem dxp_3924 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨201, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨201, by decide⟩ i)
      (CT755Cell22.leafHi ⟨201, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨201, by decide⟩ i)
      (CT755Cell22.leafHi ⟨201, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3927 (main, cell 22 pos 204): `deltaX > 0` on the leaf box. -/
theorem dxp_3927 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨204, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨204, by decide⟩ i)
      (CT755Cell22.leafHi ⟨204, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨204, by decide⟩ i)
      (CT755Cell22.leafHi ⟨204, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3929 (main, cell 22 pos 206): `deltaX > 0` on the leaf box. -/
theorem dxp_3929 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨206, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨206, by decide⟩ i)
      (CT755Cell22.leafHi ⟨206, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨206, by decide⟩ i)
      (CT755Cell22.leafHi ⟨206, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3932 (main, cell 22 pos 209): `deltaX > 0` on the leaf box. -/
theorem dxp_3932 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨209, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨209, by decide⟩ i)
      (CT755Cell22.leafHi ⟨209, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨209, by decide⟩ i)
      (CT755Cell22.leafHi ⟨209, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3935 (main, cell 22 pos 212): `deltaX > 0` on the leaf box. -/
theorem dxp_3935 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨212, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨212, by decide⟩ i)
      (CT755Cell22.leafHi ⟨212, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨212, by decide⟩ i)
      (CT755Cell22.leafHi ⟨212, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3937 (main, cell 22 pos 214): `deltaX > 0` on the leaf box. -/
theorem dxp_3937 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨214, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨214, by decide⟩ i)
      (CT755Cell22.leafHi ⟨214, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨214, by decide⟩ i)
      (CT755Cell22.leafHi ⟨214, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3940 (main, cell 22 pos 217): `deltaX > 0` on the leaf box. -/
theorem dxp_3940 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨217, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨217, by decide⟩ i)
      (CT755Cell22.leafHi ⟨217, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨217, by decide⟩ i)
      (CT755Cell22.leafHi ⟨217, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3941 (main, cell 22 pos 218): `deltaX > 0` on the leaf box. -/
theorem dxp_3941 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨218, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨218, by decide⟩ i)
      (CT755Cell22.leafHi ⟨218, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨218, by decide⟩ i)
      (CT755Cell22.leafHi ⟨218, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3943 (main, cell 22 pos 220): `deltaX > 0` on the leaf box. -/
theorem dxp_3943 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨220, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨220, by decide⟩ i)
      (CT755Cell22.leafHi ⟨220, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨220, by decide⟩ i)
      (CT755Cell22.leafHi ⟨220, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3944 (main, cell 22 pos 221): `deltaX > 0` on the leaf box. -/
theorem dxp_3944 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨221, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨221, by decide⟩ i)
      (CT755Cell22.leafHi ⟨221, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨221, by decide⟩ i)
      (CT755Cell22.leafHi ⟨221, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3947 (main, cell 22 pos 224): `deltaX > 0` on the leaf box. -/
theorem dxp_3947 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨224, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨224, by decide⟩ i)
      (CT755Cell22.leafHi ⟨224, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨224, by decide⟩ i)
      (CT755Cell22.leafHi ⟨224, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3948 (main, cell 22 pos 225): `deltaX > 0` on the leaf box. -/
theorem dxp_3948 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨225, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨225, by decide⟩ i)
      (CT755Cell22.leafHi ⟨225, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨225, by decide⟩ i)
      (CT755Cell22.leafHi ⟨225, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3951 (main, cell 22 pos 228): `deltaX > 0` on the leaf box. -/
theorem dxp_3951 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨228, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨228, by decide⟩ i)
      (CT755Cell22.leafHi ⟨228, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨228, by decide⟩ i)
      (CT755Cell22.leafHi ⟨228, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3953 (main, cell 22 pos 230): `deltaX > 0` on the leaf box. -/
theorem dxp_3953 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨230, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨230, by decide⟩ i)
      (CT755Cell22.leafHi ⟨230, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨230, by decide⟩ i)
      (CT755Cell22.leafHi ⟨230, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3956 (main, cell 22 pos 233): `deltaX > 0` on the leaf box. -/
theorem dxp_3956 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨233, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨233, by decide⟩ i)
      (CT755Cell22.leafHi ⟨233, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨233, by decide⟩ i)
      (CT755Cell22.leafHi ⟨233, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3957 (main, cell 22 pos 234): `deltaX > 0` on the leaf box. -/
theorem dxp_3957 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨234, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨234, by decide⟩ i)
      (CT755Cell22.leafHi ⟨234, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨234, by decide⟩ i)
      (CT755Cell22.leafHi ⟨234, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3959 (main, cell 22 pos 236): `deltaX > 0` on the leaf box. -/
theorem dxp_3959 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨236, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨236, by decide⟩ i)
      (CT755Cell22.leafHi ⟨236, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨236, by decide⟩ i)
      (CT755Cell22.leafHi ⟨236, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3960 (main, cell 22 pos 237): `deltaX > 0` on the leaf box. -/
theorem dxp_3960 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨237, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨237, by decide⟩ i)
      (CT755Cell22.leafHi ⟨237, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨237, by decide⟩ i)
      (CT755Cell22.leafHi ⟨237, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3962 (main, cell 22 pos 239): `deltaX > 0` on the leaf box. -/
theorem dxp_3962 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨239, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨239, by decide⟩ i)
      (CT755Cell22.leafHi ⟨239, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨239, by decide⟩ i)
      (CT755Cell22.leafHi ⟨239, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3964 (main, cell 22 pos 241): `deltaX > 0` on the leaf box. -/
theorem dxp_3964 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨241, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨241, by decide⟩ i)
      (CT755Cell22.leafHi ⟨241, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨241, by decide⟩ i)
      (CT755Cell22.leafHi ⟨241, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3965 (main, cell 22 pos 242): `deltaX > 0` on the leaf box. -/
theorem dxp_3965 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨242, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨242, by decide⟩ i)
      (CT755Cell22.leafHi ⟨242, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨242, by decide⟩ i)
      (CT755Cell22.leafHi ⟨242, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3967 (main, cell 22 pos 244): `deltaX > 0` on the leaf box. -/
theorem dxp_3967 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨244, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨244, by decide⟩ i)
      (CT755Cell22.leafHi ⟨244, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨244, by decide⟩ i)
      (CT755Cell22.leafHi ⟨244, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3969 (main, cell 22 pos 246): `deltaX > 0` on the leaf box. -/
theorem dxp_3969 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨246, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨246, by decide⟩ i)
      (CT755Cell22.leafHi ⟨246, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨246, by decide⟩ i)
      (CT755Cell22.leafHi ⟨246, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3970 (main, cell 22 pos 247): `deltaX > 0` on the leaf box. -/
theorem dxp_3970 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨247, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨247, by decide⟩ i)
      (CT755Cell22.leafHi ⟨247, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨247, by decide⟩ i)
      (CT755Cell22.leafHi ⟨247, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3972 (main, cell 22 pos 249): `deltaX > 0` on the leaf box. -/
theorem dxp_3972 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨249, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨249, by decide⟩ i)
      (CT755Cell22.leafHi ⟨249, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨249, by decide⟩ i)
      (CT755Cell22.leafHi ⟨249, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3974 (main, cell 22 pos 251): `deltaX > 0` on the leaf box. -/
theorem dxp_3974 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨251, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨251, by decide⟩ i)
      (CT755Cell22.leafHi ⟨251, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨251, by decide⟩ i)
      (CT755Cell22.leafHi ⟨251, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3975 (main, cell 22 pos 252): `deltaX > 0` on the leaf box. -/
theorem dxp_3975 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨252, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨252, by decide⟩ i)
      (CT755Cell22.leafHi ⟨252, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨252, by decide⟩ i)
      (CT755Cell22.leafHi ⟨252, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3977 (main, cell 22 pos 254): `deltaX > 0` on the leaf box. -/
theorem dxp_3977 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨254, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨254, by decide⟩ i)
      (CT755Cell22.leafHi ⟨254, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨254, by decide⟩ i)
      (CT755Cell22.leafHi ⟨254, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3978 (main, cell 22 pos 255): `deltaX > 0` on the leaf box. -/
theorem dxp_3978 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨255, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨255, by decide⟩ i)
      (CT755Cell22.leafHi ⟨255, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨255, by decide⟩ i)
      (CT755Cell22.leafHi ⟨255, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3980 (main, cell 22 pos 257): `deltaX > 0` on the leaf box. -/
theorem dxp_3980 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨257, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨257, by decide⟩ i)
      (CT755Cell22.leafHi ⟨257, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨257, by decide⟩ i)
      (CT755Cell22.leafHi ⟨257, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3982 (main, cell 22 pos 259): `deltaX > 0` on the leaf box. -/
theorem dxp_3982 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨259, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨259, by decide⟩ i)
      (CT755Cell22.leafHi ⟨259, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨259, by decide⟩ i)
      (CT755Cell22.leafHi ⟨259, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3984 (main, cell 22 pos 261): `deltaX > 0` on the leaf box. -/
theorem dxp_3984 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨261, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨261, by decide⟩ i)
      (CT755Cell22.leafHi ⟨261, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨261, by decide⟩ i)
      (CT755Cell22.leafHi ⟨261, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3985 (main, cell 22 pos 262): `deltaX > 0` on the leaf box. -/
theorem dxp_3985 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨262, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨262, by decide⟩ i)
      (CT755Cell22.leafHi ⟨262, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨262, by decide⟩ i)
      (CT755Cell22.leafHi ⟨262, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3986 (main, cell 22 pos 263): `deltaX > 0` on the leaf box. -/
theorem dxp_3986 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨263, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨263, by decide⟩ i)
      (CT755Cell22.leafHi ⟨263, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨263, by decide⟩ i)
      (CT755Cell22.leafHi ⟨263, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3987 (main, cell 22 pos 264): `deltaX > 0` on the leaf box. -/
theorem dxp_3987 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨264, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨264, by decide⟩ i)
      (CT755Cell22.leafHi ⟨264, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨264, by decide⟩ i)
      (CT755Cell22.leafHi ⟨264, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3988 (main, cell 22 pos 265): `deltaX > 0` on the leaf box. -/
theorem dxp_3988 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨265, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨265, by decide⟩ i)
      (CT755Cell22.leafHi ⟨265, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨265, by decide⟩ i)
      (CT755Cell22.leafHi ⟨265, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3989 (main, cell 22 pos 266): `deltaX > 0` on the leaf box. -/
theorem dxp_3989 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨266, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨266, by decide⟩ i)
      (CT755Cell22.leafHi ⟨266, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨266, by decide⟩ i)
      (CT755Cell22.leafHi ⟨266, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3990 (main, cell 22 pos 267): `deltaX > 0` on the leaf box. -/
theorem dxp_3990 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨267, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨267, by decide⟩ i)
      (CT755Cell22.leafHi ⟨267, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨267, by decide⟩ i)
      (CT755Cell22.leafHi ⟨267, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3992 (main, cell 22 pos 269): `deltaX > 0` on the leaf box. -/
theorem dxp_3992 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨269, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨269, by decide⟩ i)
      (CT755Cell22.leafHi ⟨269, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨269, by decide⟩ i)
      (CT755Cell22.leafHi ⟨269, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3993 (main, cell 22 pos 270): `deltaX > 0` on the leaf box. -/
theorem dxp_3993 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨270, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨270, by decide⟩ i)
      (CT755Cell22.leafHi ⟨270, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨270, by decide⟩ i)
      (CT755Cell22.leafHi ⟨270, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3994 (main, cell 22 pos 271): `deltaX > 0` on the leaf box. -/
theorem dxp_3994 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨271, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨271, by decide⟩ i)
      (CT755Cell22.leafHi ⟨271, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨271, by decide⟩ i)
      (CT755Cell22.leafHi ⟨271, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3995 (main, cell 22 pos 272): `deltaX > 0` on the leaf box. -/
theorem dxp_3995 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨272, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨272, by decide⟩ i)
      (CT755Cell22.leafHi ⟨272, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨272, by decide⟩ i)
      (CT755Cell22.leafHi ⟨272, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3996 (main, cell 22 pos 273): `deltaX > 0` on the leaf box. -/
theorem dxp_3996 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨273, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨273, by decide⟩ i)
      (CT755Cell22.leafHi ⟨273, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨273, by decide⟩ i)
      (CT755Cell22.leafHi ⟨273, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3998 (main, cell 22 pos 275): `deltaX > 0` on the leaf box. -/
theorem dxp_3998 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨275, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨275, by decide⟩ i)
      (CT755Cell22.leafHi ⟨275, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨275, by decide⟩ i)
      (CT755Cell22.leafHi ⟨275, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3999 (main, cell 22 pos 276): `deltaX > 0` on the leaf box. -/
theorem dxp_3999 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨276, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨276, by decide⟩ i)
      (CT755Cell22.leafHi ⟨276, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨276, by decide⟩ i)
      (CT755Cell22.leafHi ⟨276, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4000 (main, cell 22 pos 277): `deltaX > 0` on the leaf box. -/
theorem dxp_4000 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨277, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨277, by decide⟩ i)
      (CT755Cell22.leafHi ⟨277, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨277, by decide⟩ i)
      (CT755Cell22.leafHi ⟨277, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4001 (main, cell 22 pos 278): `deltaX > 0` on the leaf box. -/
theorem dxp_4001 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨278, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨278, by decide⟩ i)
      (CT755Cell22.leafHi ⟨278, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨278, by decide⟩ i)
      (CT755Cell22.leafHi ⟨278, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4002 (main, cell 22 pos 279): `deltaX > 0` on the leaf box. -/
theorem dxp_4002 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨279, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨279, by decide⟩ i)
      (CT755Cell22.leafHi ⟨279, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨279, by decide⟩ i)
      (CT755Cell22.leafHi ⟨279, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4004 (main, cell 22 pos 281): `deltaX > 0` on the leaf box. -/
theorem dxp_4004 (x : Fin 6 → ℝ)
    (hx : (CT755Cell22.leafB ⟨281, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell22.leafLo ⟨281, by decide⟩ i)
      (CT755Cell22.leafHi ⟨281, by decide⟩ i))
    (fun i => halfQ (CT755Cell22.leafLo ⟨281, by decide⟩ i)
      (CT755Cell22.leafHi ⟨281, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- The cell leaves as one dispatch. -/
theorem all_leaves (j : Fin 282) : ∀ x : Fin 6 → ℝ,
    (CT755Cell22.leafB j).mem x → SB755.P x := by
  intro x hx
  fin_cases j
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨0, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨0, by decide⟩ i)
        (hx i).1)
      (dxp_3723 x hx)
      (P2LmainB69.L3723.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨1, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨1, by decide⟩ i)
        (hx i).1)
      (dxp_3724 x hx)
      (P2LmainB69.L3724.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨2, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨2, by decide⟩ i)
        (hx i).1)
      (dxp_3725 x hx)
      (P2LmainB69.L3725.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨3, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨3, by decide⟩ i)
        (hx i).1)
      (dxp_3726 x hx)
      (P2LmainB69.L3726.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨4, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨4, by decide⟩ i)
        (hx i).1)
      (dxp_3727 x hx)
      (P2LmainB69.L3727.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨5, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨5, by decide⟩ i)
        (hx i).1)
      (dxp_3728 x hx)
      (P2LmainB69.L3728.target_pos x hx)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨6, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨6, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B1.L3729.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨7, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨7, by decide⟩ i)
        (hx i).1)
      (dxp_3730 x hx)
      (P2LmainB69.L3730.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨8, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨8, by decide⟩ i)
        (hx i).1)
      (dxp_3731 x hx)
      (P2LmainB70.L3731.target_pos x hx)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨9, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨9, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B1.L3732.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨10, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨10, by decide⟩ i)
        (hx i).1)
      (dxp_3733 x hx)
      (P2LmainB70.L3733.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨11, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨11, by decide⟩ i)
        (hx i).1)
      (dxp_3734 x hx)
      (P2LmainB70.L3734.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨12, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨12, by decide⟩ i)
        (hx i).1)
      (dxp_3735 x hx)
      (P2LmainB70.L3735.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨13, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨13, by decide⟩ i)
        (hx i).1)
      (dxp_3736 x hx)
      (P2LmainB70.L3736.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨14, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨14, by decide⟩ i)
        (hx i).1)
      (dxp_3737 x hx)
      (P2LmainB70.L3737.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨15, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨15, by decide⟩ i)
        (hx i).1)
      (dxp_3738 x hx)
      (P2LmainB70.L3738.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨16, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨16, by decide⟩ i)
        (hx i).1)
      (dxp_3739 x hx)
      (P2LmainB70.L3739.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨17, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨17, by decide⟩ i)
        (hx i).1)
      (dxp_3740 x hx)
      (P2LmainB70.L3740.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨18, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨18, by decide⟩ i)
        (hx i).1)
      (dxp_3741 x hx)
      (P2LmainB70.L3741.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨19, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨19, by decide⟩ i)
        (hx i).1)
      (dxp_3742 x hx)
      (P2LmainB70.L3742.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨20, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨20, by decide⟩ i)
        (hx i).1)
      (dxp_3743 x hx)
      (P2LmainB70.L3743.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨21, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨21, by decide⟩ i)
        (hx i).1)
      (dxp_3744 x hx)
      (P2LmainB70.L3744.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨22, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨22, by decide⟩ i)
        (hx i).1)
      (dxp_3745 x hx)
      (P2LmainB70.L3745.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨23, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨23, by decide⟩ i)
        (hx i).1)
      (dxp_3746 x hx)
      (P2LmainB70.L3746.target_pos x hx)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨24, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨24, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B1.L3747.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨25, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨25, by decide⟩ i)
        (hx i).1)
      (dxp_3748 x hx)
      (P2LmainB70.L3748.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨26, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨26, by decide⟩ i)
        (hx i).1)
      (dxp_3749 x hx)
      (P2LmainB70.L3749.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨27, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨27, by decide⟩ i)
        (hx i).1)
      (dxp_3750 x hx)
      (P2LmainB70.L3750.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3751.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨29, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨29, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B1.L3752.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨30, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨30, by decide⟩ i)
        (hx i).1)
      (dxp_3753 x hx)
      (P2LmainB70.L3753.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨31, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨31, by decide⟩ i)
        (hx i).1)
      (dxp_3754 x hx)
      (P2LmainB70.L3754.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3755.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨33, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨33, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B1.L3756.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3757.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨35, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨35, by decide⟩ i)
        (hx i).1)
      (dxp_3758 x hx)
      (P2LmainB70.L3758.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3759.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3760.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨38, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨38, by decide⟩ i)
        (hx i).1)
      (dxp_3761 x hx)
      (P2LmainB70.L3761.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨39, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨39, by decide⟩ i)
        (hx i).1)
      (dxp_3762 x hx)
      (P2LmainB70.L3762.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3763.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3764.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨42, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨42, by decide⟩ i)
        (hx i).1)
      (dxp_3765 x hx)
      (P2LmainB70.L3765.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3766.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3767.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨45, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨45, by decide⟩ i)
        (hx i).1)
      (dxp_3768 x hx)
      (P2LmainB70.L3768.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨46, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨46, by decide⟩ i)
        (hx i).1)
      (dxp_3769 x hx)
      (P2LmainB71.L3769.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3770.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨48, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨48, by decide⟩ i)
        (hx i).1)
      (dxp_3771 x hx)
      (P2LmainB71.L3771.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3772.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨50, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨50, by decide⟩ i)
        (hx i).1)
      (dxp_3773 x hx)
      (P2LmainB71.L3773.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨51, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨51, by decide⟩ i)
        (hx i).1)
      (dxp_3774 x hx)
      (P2LmainB71.L3774.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3775.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨53, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨53, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B1.L3776.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨54, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨54, by decide⟩ i)
        (hx i).1)
      (dxp_3777 x hx)
      (P2LmainB71.L3777.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨55, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨55, by decide⟩ i)
        (hx i).1)
      (dxp_3778 x hx)
      (P2LmainB71.L3778.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨56, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨56, by decide⟩ i)
        (hx i).1)
      (dxp_3779 x hx)
      (P2LmainB71.L3779.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨57, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨57, by decide⟩ i)
        (hx i).1)
      (dxp_3780 x hx)
      (P2LmainB71.L3780.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨58, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨58, by decide⟩ i)
        (hx i).1)
      (dxp_3781 x hx)
      (P2LmainB71.L3781.target_pos x hx)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨59, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨59, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B1.L3782.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨60, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨60, by decide⟩ i)
        (hx i).1)
      (dxp_3783 x hx)
      (P2LmainB71.L3783.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨61, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨61, by decide⟩ i)
        (hx i).1)
      (dxp_3784 x hx)
      (P2LmainB71.L3784.target_pos x hx)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨62, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨62, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B1.L3785.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨63, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨63, by decide⟩ i)
        (hx i).1)
      (dxp_3786 x hx)
      (P2LmainB71.L3786.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨64, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨64, by decide⟩ i)
        (hx i).1)
      (dxp_3787 x hx)
      (P2LmainB71.L3787.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨65, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨65, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L3788.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨66, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨66, by decide⟩ i)
        (hx i).1)
      (dxp_3789 x hx)
      (P2LmainB71.L3789.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨67, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨67, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L3790.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨68, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨68, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B1.L3791.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨69, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨69, by decide⟩ i)
        (hx i).1)
      (dxp_3792 x hx)
      (P2LmainB71.L3792.target_pos x hx)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨70, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨70, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B1.L3793.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨71, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨71, by decide⟩ i)
        (hx i).1)
      (dxp_3794 x hx)
      (P2LmainB71.L3794.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨72, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨72, by decide⟩ i)
        (hx i).1)
      (dxp_3795 x hx)
      (P2LmainB71.L3795.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨73, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨73, by decide⟩ i)
        (hx i).1)
      (dxp_3796 x hx)
      (P2LmainB71.L3796.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨74, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨74, by decide⟩ i)
        (hx i).1)
      (dxp_3797 x hx)
      (P2LmainB71.L3797.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨75, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨75, by decide⟩ i)
        (hx i).1)
      (dxp_3798 x hx)
      (P2LmainB71.L3798.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨76, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨76, by decide⟩ i)
        (hx i).1)
      (dxp_3799 x hx)
      (P2LmainB71.L3799.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨77, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨77, by decide⟩ i)
        (hx i).1)
      (dxp_3800 x hx)
      (P2LmainB71.L3800.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨78, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨78, by decide⟩ i)
        (hx i).1)
      (dxp_3801 x hx)
      (P2LmainB71.L3801.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨79, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨79, by decide⟩ i)
        (hx i).1)
      (dxp_3802 x hx)
      (P2LmainB71.L3802.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨80, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨80, by decide⟩ i)
        (hx i).1)
      (dxp_3803 x hx)
      (P2LmainB71.L3803.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨81, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨81, by decide⟩ i)
        (hx i).1)
      (dxp_3804 x hx)
      (P2LmainB72.L3804.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨82, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨82, by decide⟩ i)
        (hx i).1)
      (dxp_3805 x hx)
      (P2LmainB72.L3805.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨83, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨83, by decide⟩ i)
        (hx i).1)
      (dxp_3806 x hx)
      (P2LmainB72.L3806.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨84, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨84, by decide⟩ i)
        (hx i).1)
      (dxp_3807 x hx)
      (P2LmainB72.L3807.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨85, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨85, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L3808.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨86, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨86, by decide⟩ i)
        (hx i).1)
      (dxp_3809 x hx)
      (P2LmainB72.L3809.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨87, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨87, by decide⟩ i)
        (hx i).1)
      (dxp_3810 x hx)
      (P2LmainB72.L3810.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨88, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨88, by decide⟩ i)
        (hx i).1)
      (dxp_3811 x hx)
      (P2LmainB72.L3811.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨89, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨89, by decide⟩ i)
        (hx i).1)
      (dxp_3812 x hx)
      (P2LmainB72.L3812.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨90, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨90, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L3813.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨91, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨91, by decide⟩ i)
        (hx i).1)
      (dxp_3814 x hx)
      (P2LmainB72.L3814.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨92, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨92, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L3815.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨93, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨93, by decide⟩ i)
        (hx i).1)
      (dxp_3816 x hx)
      (P2LmainB72.L3816.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨94, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨94, by decide⟩ i)
        (hx i).1)
      (dxp_3817 x hx)
      (P2LmainB72.L3817.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨95, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨95, by decide⟩ i)
        (hx i).1)
      (dxp_3818 x hx)
      (P2LmainB72.L3818.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨96, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨96, by decide⟩ i)
        (hx i).1)
      (dxp_3819 x hx)
      (P2LmainB72.L3819.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨97, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨97, by decide⟩ i)
        (hx i).1)
      (dxp_3820 x hx)
      (P2LmainB72.L3820.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨98, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨98, by decide⟩ i)
        (hx i).1)
      (dxp_3821 x hx)
      (P2LmainB72.L3821.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨99, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨99, by decide⟩ i)
        (hx i).1)
      (dxp_3822 x hx)
      (P2LmainB72.L3822.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨100, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨100, by decide⟩ i)
        (hx i).1)
      (dxp_3823 x hx)
      (P2LmainB72.L3823.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨101, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨101, by decide⟩ i)
        (hx i).1)
      (dxp_3824 x hx)
      (P2LmainB72.L3824.target_pos x hx)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨102, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨102, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B1.L3825.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨103, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨103, by decide⟩ i)
        (hx i).1)
      (dxp_3826 x hx)
      (P2LmainB72.L3826.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨104, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨104, by decide⟩ i)
        (hx i).1)
      (dxp_3827 x hx)
      (P2LmainB72.L3827.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨105, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨105, by decide⟩ i)
        (hx i).1)
      (dxp_3828 x hx)
      (P2LmainB72.L3828.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨106, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨106, by decide⟩ i)
        (hx i).1)
      (dxp_3829 x hx)
      (P2LmainB72.L3829.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨107, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨107, by decide⟩ i)
        (hx i).1)
      (dxp_3830 x hx)
      (P2LmainB72.L3830.target_pos x hx)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨108, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨108, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B1.L3831.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨109, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨109, by decide⟩ i)
        (hx i).1)
      (dxp_3832 x hx)
      (P2LmainB72.L3832.target_pos x hx)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨110, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨110, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B1.L3833.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨111, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨111, by decide⟩ i)
        (hx i).1)
      (dxp_3834 x hx)
      (P2LmainB72.L3834.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨112, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨112, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L3835.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨113, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨113, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B1.L3836.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨114, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨114, by decide⟩ i)
        (hx i).1)
      (dxp_3837 x hx)
      (P2LmainB73.L3837.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨115, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨115, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L3838.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨116, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨116, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B1.L3839.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨117, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨117, by decide⟩ i)
        (hx i).1)
      (dxp_3840 x hx)
      (P2LmainB73.L3840.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨118, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨118, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L3841.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨119, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨119, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B1.L3842.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨120, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨120, by decide⟩ i)
        (hx i).1)
      (dxp_3843 x hx)
      (P2LmainB73.L3843.target_pos x hx)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨121, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨121, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B1.L3844.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨122, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨122, by decide⟩ i)
        (hx i).1)
      (dxp_3845 x hx)
      (P2LmainB73.L3845.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨123, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨123, by decide⟩ i)
        (hx i).1)
      (dxp_3846 x hx)
      (P2LmainB73.L3846.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨124, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨124, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L3847.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨125, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨125, by decide⟩ i)
        (hx i).1)
      (dxp_3848 x hx)
      (P2LmainB73.L3848.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨126, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨126, by decide⟩ i)
        (hx i).1)
      (dxp_3849 x hx)
      (P2LmainB73.L3849.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨127, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨127, by decide⟩ i)
        (hx i).1)
      (dxp_3850 x hx)
      (P2LmainB73.L3850.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨128, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨128, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L3851.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨129, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨129, by decide⟩ i)
        (hx i).1)
      (dxp_3852 x hx)
      (P2LmainB73.L3852.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨130, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨130, by decide⟩ i)
        (hx i).1)
      (dxp_3853 x hx)
      (P2LmainB73.L3853.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨131, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨131, by decide⟩ i)
        (hx i).1)
      (dxp_3854 x hx)
      (P2LmainB73.L3854.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨132, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨132, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L3855.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨133, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨133, by decide⟩ i)
        (hx i).1)
      (dxp_3856 x hx)
      (P2LmainB73.L3856.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨134, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨134, by decide⟩ i)
        (hx i).1)
      (dxp_3857 x hx)
      (P2LmainB73.L3857.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨135, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨135, by decide⟩ i)
        (hx i).1)
      (dxp_3858 x hx)
      (P2LmainB73.L3858.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨136, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨136, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L3859.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨137, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨137, by decide⟩ i)
        (hx i).1)
      (dxp_3860 x hx)
      (P2LmainB73.L3860.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨138, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨138, by decide⟩ i)
        (hx i).1)
      (dxp_3861 x hx)
      (P2LmainB73.L3861.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨139, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨139, by decide⟩ i)
        (hx i).1)
      (dxp_3862 x hx)
      (P2LmainB73.L3862.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨140, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨140, by decide⟩ i)
        (hx i).1)
      (dxp_3863 x hx)
      (P2LmainB73.L3863.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨141, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨141, by decide⟩ i)
        (hx i).1)
      (dxp_3864 x hx)
      (P2LmainB73.L3864.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨142, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨142, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L3865.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨143, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨143, by decide⟩ i)
        (hx i).1)
      (dxp_3866 x hx)
      (P2LmainB73.L3866.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨144, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨144, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L3867.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨145, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨145, by decide⟩ i)
        (hx i).1)
      (dxp_3868 x hx)
      (P2LmainB73.L3868.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨146, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨146, by decide⟩ i)
        (hx i).1)
      (dxp_3869 x hx)
      (P2LmainB73.L3869.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨147, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨147, by decide⟩ i)
        (hx i).1)
      (dxp_3870 x hx)
      (P2LmainB73.L3870.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨148, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨148, by decide⟩ i)
        (hx i).1)
      (dxp_3871 x hx)
      (P2LmainB73.L3871.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨149, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨149, by decide⟩ i)
        (hx i).1)
      (dxp_3872 x hx)
      (P2LmainB73.L3872.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨150, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨150, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L3873.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨151, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨151, by decide⟩ i)
        (hx i).1)
      (dxp_3874 x hx)
      (P2LmainB74.L3874.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨152, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨152, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L3875.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨153, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨153, by decide⟩ i)
        (hx i).1)
      (dxp_3876 x hx)
      (P2LmainB74.L3876.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨154, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨154, by decide⟩ i)
        (hx i).1)
      (dxp_3877 x hx)
      (P2LmainB74.L3877.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨155, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨155, by decide⟩ i)
        (hx i).1)
      (dxp_3878 x hx)
      (P2LmainB74.L3878.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨156, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨156, by decide⟩ i)
        (hx i).1)
      (dxp_3879 x hx)
      (P2LmainB74.L3879.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨157, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨157, by decide⟩ i)
        (hx i).1)
      (dxp_3880 x hx)
      (P2LmainB74.L3880.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨158, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨158, by decide⟩ i)
        (hx i).1)
      (dxp_3881 x hx)
      (P2LmainB74.L3881.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨159, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨159, by decide⟩ i)
        (hx i).1)
      (dxp_3882 x hx)
      (P2LmainB74.L3882.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨160, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨160, by decide⟩ i)
        (hx i).1)
      (dxp_3883 x hx)
      (P2LmainB74.L3883.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨161, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨161, by decide⟩ i)
        (hx i).1)
      (dxp_3884 x hx)
      (P2LmainB74.L3884.target_pos x hx)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨162, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨162, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B1.L3885.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨163, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨163, by decide⟩ i)
        (hx i).1)
      (dxp_3886 x hx)
      (P2LmainB74.L3886.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨164, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨164, by decide⟩ i)
        (hx i).1)
      (dxp_3887 x hx)
      (P2LmainB74.L3887.target_pos x hx)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨165, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨165, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B1.L3888.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨166, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨166, by decide⟩ i)
        (hx i).1)
      (dxp_3889 x hx)
      (P2LmainB74.L3889.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨167, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨167, by decide⟩ i)
        (hx i).1)
      (dxp_3890 x hx)
      (P2LmainB74.L3890.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨168, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨168, by decide⟩ i)
        (hx i).1)
      (dxp_3891 x hx)
      (P2LmainB74.L3891.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨169, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨169, by decide⟩ i)
        (hx i).1)
      (dxp_3892 x hx)
      (P2LmainB74.L3892.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨170, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨170, by decide⟩ i)
        (hx i).1)
      (dxp_3893 x hx)
      (P2LmainB74.L3893.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨171, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨171, by decide⟩ i)
        (hx i).1)
      (dxp_3894 x hx)
      (P2LmainB74.L3894.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨172, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨172, by decide⟩ i)
        (hx i).1)
      (dxp_3895 x hx)
      (P2LmainB74.L3895.target_pos x hx)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨173, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨173, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B1.L3896.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3897.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨175, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨175, by decide⟩ i)
        (hx i).1)
      (dxp_3898 x hx)
      (P2LmainB74.L3898.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3899.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨177, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨177, by decide⟩ i)
        (hx i).1)
      (dxp_3900 x hx)
      (P2LmainB74.L3900.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨178, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨178, by decide⟩ i)
        (hx i).1)
      (dxp_3901 x hx)
      (P2LmainB74.L3901.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3902.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3903.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨181, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨181, by decide⟩ i)
        (hx i).1)
      (dxp_3904 x hx)
      (P2LmainB74.L3904.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3905.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨183, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨183, by decide⟩ i)
        (hx i).1)
      (dxp_3906 x hx)
      (P2LmainB74.L3906.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨184, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨184, by decide⟩ i)
        (hx i).1)
      (dxp_3907 x hx)
      (P2LmainB74.L3907.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3908.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨186, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨186, by decide⟩ i)
        (hx i).1)
      (dxp_3909 x hx)
      (P2LmainB75.L3909.target_pos x hx)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨187, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨187, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B1.L3910.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨188, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨188, by decide⟩ i)
        (hx i).1)
      (dxp_3911 x hx)
      (P2LmainB75.L3911.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3912.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨190, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨190, by decide⟩ i)
        (hx i).1)
      (dxp_3913 x hx)
      (P2LmainB75.L3913.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3914.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨192, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨192, by decide⟩ i)
        (hx i).1)
      (dxp_3915 x hx)
      (P2LmainB75.L3915.target_pos x hx)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨193, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨193, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B1.L3916.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3917.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨195, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨195, by decide⟩ i)
        (hx i).1)
      (dxp_3918 x hx)
      (P2LmainB75.L3918.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨196, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨196, by decide⟩ i)
        (hx i).1)
      (dxp_3919 x hx)
      (P2LmainB75.L3919.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3920.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨198, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨198, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B1.L3921.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3922.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨200, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨200, by decide⟩ i)
        (hx i).1)
      (dxp_3923 x hx)
      (P2LmainB75.L3923.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨201, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨201, by decide⟩ i)
        (hx i).1)
      (dxp_3924 x hx)
      (P2LmainB75.L3924.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3925.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨203, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨203, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B1.L3926.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨204, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨204, by decide⟩ i)
        (hx i).1)
      (dxp_3927 x hx)
      (P2LmainB75.L3927.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3928.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨206, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨206, by decide⟩ i)
        (hx i).1)
      (dxp_3929 x hx)
      (P2LmainB75.L3929.target_pos x hx)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨207, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨207, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B1.L3930.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3931.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨209, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨209, by decide⟩ i)
        (hx i).1)
      (dxp_3932 x hx)
      (P2LmainB75.L3932.target_pos x hx)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨210, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨210, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B1.L3933.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3934.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨212, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨212, by decide⟩ i)
        (hx i).1)
      (dxp_3935 x hx)
      (P2LmainB75.L3935.target_pos x hx)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨213, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨213, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B1.L3936.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨214, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨214, by decide⟩ i)
        (hx i).1)
      (dxp_3937 x hx)
      (P2LmainB75.L3937.target_pos x hx)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨215, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨215, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B1.L3938.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3939.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨217, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨217, by decide⟩ i)
        (hx i).1)
      (dxp_3940 x hx)
      (P2LmainB75.L3940.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨218, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨218, by decide⟩ i)
        (hx i).1)
      (dxp_3941 x hx)
      (P2LmainB75.L3941.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3942.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨220, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨220, by decide⟩ i)
        (hx i).1)
      (dxp_3943 x hx)
      (P2LmainB75.L3943.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨221, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨221, by decide⟩ i)
        (hx i).1)
      (dxp_3944 x hx)
      (P2LmainB75.L3944.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3945.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3946.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨224, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨224, by decide⟩ i)
        (hx i).1)
      (dxp_3947 x hx)
      (P2LmainB75.L3947.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨225, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨225, by decide⟩ i)
        (hx i).1)
      (dxp_3948 x hx)
      (P2LmainB75.L3948.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3949.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨227, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨227, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L3950.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨228, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨228, by decide⟩ i)
        (hx i).1)
      (dxp_3951 x hx)
      (P2LmainB75.L3951.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3952.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨230, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨230, by decide⟩ i)
        (hx i).1)
      (dxp_3953 x hx)
      (P2LmainB75.L3953.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3954.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨232, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨232, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B1.L3955.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨233, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨233, by decide⟩ i)
        (hx i).1)
      (dxp_3956 x hx)
      (P2LmainB75.L3956.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨234, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨234, by decide⟩ i)
        (hx i).1)
      (dxp_3957 x hx)
      (P2LmainB75.L3957.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3958.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨236, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨236, by decide⟩ i)
        (hx i).1)
      (dxp_3959 x hx)
      (P2LmainB75.L3959.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨237, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨237, by decide⟩ i)
        (hx i).1)
      (dxp_3960 x hx)
      (P2LmainB75.L3960.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L3961.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨239, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨239, by decide⟩ i)
        (hx i).1)
      (dxp_3962 x hx)
      (P2LmainB76.L3962.target_pos x hx)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨240, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨240, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B1.L3963.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨241, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨241, by decide⟩ i)
        (hx i).1)
      (dxp_3964 x hx)
      (P2LmainB76.L3964.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨242, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨242, by decide⟩ i)
        (hx i).1)
      (dxp_3965 x hx)
      (P2LmainB76.L3965.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨243, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨243, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L3966.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨244, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨244, by decide⟩ i)
        (hx i).1)
      (dxp_3967 x hx)
      (P2LmainB76.L3967.target_pos x hx)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨245, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨245, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B1.L3968.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨246, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨246, by decide⟩ i)
        (hx i).1)
      (dxp_3969 x hx)
      (P2LmainB76.L3969.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨247, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨247, by decide⟩ i)
        (hx i).1)
      (dxp_3970 x hx)
      (P2LmainB76.L3970.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨248, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨248, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L3971.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨249, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨249, by decide⟩ i)
        (hx i).1)
      (dxp_3972 x hx)
      (P2LmainB76.L3972.target_pos x hx)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨250, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨250, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B1.L3973.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨251, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨251, by decide⟩ i)
        (hx i).1)
      (dxp_3974 x hx)
      (P2LmainB76.L3974.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨252, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨252, by decide⟩ i)
        (hx i).1)
      (dxp_3975 x hx)
      (P2LmainB76.L3975.target_pos x hx)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨253, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨253, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B1.L3976.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨254, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨254, by decide⟩ i)
        (hx i).1)
      (dxp_3977 x hx)
      (P2LmainB76.L3977.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨255, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨255, by decide⟩ i)
        (hx i).1)
      (dxp_3978 x hx)
      (P2LmainB76.L3978.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨256, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨256, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L3979.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨257, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨257, by decide⟩ i)
        (hx i).1)
      (dxp_3980 x hx)
      (P2LmainB76.L3980.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨258, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨258, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L3981.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨259, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨259, by decide⟩ i)
        (hx i).1)
      (dxp_3982 x hx)
      (P2LmainB76.L3982.target_pos x hx)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨260, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨260, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B1.L3983.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨261, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨261, by decide⟩ i)
        (hx i).1)
      (dxp_3984 x hx)
      (P2LmainB76.L3984.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨262, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨262, by decide⟩ i)
        (hx i).1)
      (dxp_3985 x hx)
      (P2LmainB76.L3985.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨263, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨263, by decide⟩ i)
        (hx i).1)
      (dxp_3986 x hx)
      (P2LmainB76.L3986.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨264, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨264, by decide⟩ i)
        (hx i).1)
      (dxp_3987 x hx)
      (P2LmainB76.L3987.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨265, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨265, by decide⟩ i)
        (hx i).1)
      (dxp_3988 x hx)
      (P2LmainB76.L3988.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨266, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨266, by decide⟩ i)
        (hx i).1)
      (dxp_3989 x hx)
      (P2LmainB76.L3989.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨267, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨267, by decide⟩ i)
        (hx i).1)
      (dxp_3990 x hx)
      (P2LmainB76.L3990.target_pos x hx)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨268, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨268, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B1.L3991.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨269, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨269, by decide⟩ i)
        (hx i).1)
      (dxp_3992 x hx)
      (P2LmainB76.L3992.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨270, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨270, by decide⟩ i)
        (hx i).1)
      (dxp_3993 x hx)
      (P2LmainB76.L3993.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨271, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨271, by decide⟩ i)
        (hx i).1)
      (dxp_3994 x hx)
      (P2LmainB76.L3994.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨272, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨272, by decide⟩ i)
        (hx i).1)
      (dxp_3995 x hx)
      (P2LmainB76.L3995.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨273, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨273, by decide⟩ i)
        (hx i).1)
      (dxp_3996 x hx)
      (P2LmainB76.L3996.target_pos x hx)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨274, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨274, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B1.L3997.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨275, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨275, by decide⟩ i)
        (hx i).1)
      (dxp_3998 x hx)
      (P2LmainB77.L3998.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨276, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨276, by decide⟩ i)
        (hx i).1)
      (dxp_3999 x hx)
      (P2LmainB77.L3999.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨277, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨277, by decide⟩ i)
        (hx i).1)
      (dxp_4000 x hx)
      (P2LmainB77.L4000.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨278, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨278, by decide⟩ i)
        (hx i).1)
      (dxp_4001 x hx)
      (P2LmainB77.L4001.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨279, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨279, by decide⟩ i)
        (hx i).1)
      (dxp_4002 x hx)
      (P2LmainB77.L4002.target_pos x hx)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨280, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨280, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B1.L4003.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell22.leafLo ⟨281, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨281, by decide⟩ i)
        (hx i).1)
      (dxp_4004 x hx)
      (P2LmainB77.L4004.target_pos x hx)

/-- **Cell cover**: the whole cell box satisfies the cover predicate. -/
theorem cell_cover (x : Fin 6 → ℝ) (hx : (SB755.cellBox 22).mem x) :
    SB755.P x :=
  CT755Cell22.coverTree_covers (fun j => all_leaves j) x hx

end

#print axioms cell_cover

end RT755Cell22
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
