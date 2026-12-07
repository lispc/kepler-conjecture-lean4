/-
P2RT32 — lane `t11-222-land-w1` (2026-12-06).

Cell 32: 143 leaves (main:110, c126:13, c135:9, s56:11).
Per-leaf disjunct dispatch + the cell cover through `CT755Cell32.coverTree`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.DeltaXTaylor
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Disj
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc126B5
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc135B10
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB115
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB116
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB117
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB118
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB119
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Ls56B4

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot755
namespace RT755Cell32

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero toQ_lt toQ_dZero)

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section

/-- Every cell leaf box has a strictly positive lower corner. -/
theorem leafLo_pos (j : Fin 143) (i : Fin 6) :
    (0 : ℚ) < ((CT755Cell32.leafLo j i).toQ) := by
  have h : (dZero.lt (CT755Cell32.leafLo j i)) = true := by
    revert j i
    decide +kernel
  have h2 := (toQ_lt dZero (CT755Cell32.leafLo j i)).mp h
  rwa [toQ_dZero] at h2

/-- Leaf 5738 (main, cell 32 pos 0): `deltaX > 0` on the leaf box. -/
theorem dxp_5738 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨0, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨0, by decide⟩ i)
      (CT755Cell32.leafHi ⟨0, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨0, by decide⟩ i)
      (CT755Cell32.leafHi ⟨0, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5739 (main, cell 32 pos 1): `deltaX > 0` on the leaf box. -/
theorem dxp_5739 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨1, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨1, by decide⟩ i)
      (CT755Cell32.leafHi ⟨1, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨1, by decide⟩ i)
      (CT755Cell32.leafHi ⟨1, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5740 (main, cell 32 pos 2): `deltaX > 0` on the leaf box. -/
theorem dxp_5740 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨2, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨2, by decide⟩ i)
      (CT755Cell32.leafHi ⟨2, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨2, by decide⟩ i)
      (CT755Cell32.leafHi ⟨2, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5741 (main, cell 32 pos 3): `deltaX > 0` on the leaf box. -/
theorem dxp_5741 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨3, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨3, by decide⟩ i)
      (CT755Cell32.leafHi ⟨3, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨3, by decide⟩ i)
      (CT755Cell32.leafHi ⟨3, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5742 (main, cell 32 pos 4): `deltaX > 0` on the leaf box. -/
theorem dxp_5742 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨4, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨4, by decide⟩ i)
      (CT755Cell32.leafHi ⟨4, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨4, by decide⟩ i)
      (CT755Cell32.leafHi ⟨4, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5743 (main, cell 32 pos 5): `deltaX > 0` on the leaf box. -/
theorem dxp_5743 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨5, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨5, by decide⟩ i)
      (CT755Cell32.leafHi ⟨5, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨5, by decide⟩ i)
      (CT755Cell32.leafHi ⟨5, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5744 (main, cell 32 pos 6): `deltaX > 0` on the leaf box. -/
theorem dxp_5744 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨6, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨6, by decide⟩ i)
      (CT755Cell32.leafHi ⟨6, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨6, by decide⟩ i)
      (CT755Cell32.leafHi ⟨6, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5745 (main, cell 32 pos 7): `deltaX > 0` on the leaf box. -/
theorem dxp_5745 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨7, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨7, by decide⟩ i)
      (CT755Cell32.leafHi ⟨7, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨7, by decide⟩ i)
      (CT755Cell32.leafHi ⟨7, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5746 (main, cell 32 pos 8): `deltaX > 0` on the leaf box. -/
theorem dxp_5746 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨8, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨8, by decide⟩ i)
      (CT755Cell32.leafHi ⟨8, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨8, by decide⟩ i)
      (CT755Cell32.leafHi ⟨8, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5747 (main, cell 32 pos 9): `deltaX > 0` on the leaf box. -/
theorem dxp_5747 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨9, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨9, by decide⟩ i)
      (CT755Cell32.leafHi ⟨9, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨9, by decide⟩ i)
      (CT755Cell32.leafHi ⟨9, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5748 (main, cell 32 pos 10): `deltaX > 0` on the leaf box. -/
theorem dxp_5748 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨10, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨10, by decide⟩ i)
      (CT755Cell32.leafHi ⟨10, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨10, by decide⟩ i)
      (CT755Cell32.leafHi ⟨10, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5749 (main, cell 32 pos 11): `deltaX > 0` on the leaf box. -/
theorem dxp_5749 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨11, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨11, by decide⟩ i)
      (CT755Cell32.leafHi ⟨11, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨11, by decide⟩ i)
      (CT755Cell32.leafHi ⟨11, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5750 (main, cell 32 pos 12): `deltaX > 0` on the leaf box. -/
theorem dxp_5750 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨12, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨12, by decide⟩ i)
      (CT755Cell32.leafHi ⟨12, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨12, by decide⟩ i)
      (CT755Cell32.leafHi ⟨12, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5751 (main, cell 32 pos 13): `deltaX > 0` on the leaf box. -/
theorem dxp_5751 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨13, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨13, by decide⟩ i)
      (CT755Cell32.leafHi ⟨13, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨13, by decide⟩ i)
      (CT755Cell32.leafHi ⟨13, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5752 (main, cell 32 pos 14): `deltaX > 0` on the leaf box. -/
theorem dxp_5752 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨14, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨14, by decide⟩ i)
      (CT755Cell32.leafHi ⟨14, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨14, by decide⟩ i)
      (CT755Cell32.leafHi ⟨14, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5753 (main, cell 32 pos 15): `deltaX > 0` on the leaf box. -/
theorem dxp_5753 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨15, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨15, by decide⟩ i)
      (CT755Cell32.leafHi ⟨15, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨15, by decide⟩ i)
      (CT755Cell32.leafHi ⟨15, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5754 (main, cell 32 pos 16): `deltaX > 0` on the leaf box. -/
theorem dxp_5754 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨16, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨16, by decide⟩ i)
      (CT755Cell32.leafHi ⟨16, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨16, by decide⟩ i)
      (CT755Cell32.leafHi ⟨16, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5755 (main, cell 32 pos 17): `deltaX > 0` on the leaf box. -/
theorem dxp_5755 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨17, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨17, by decide⟩ i)
      (CT755Cell32.leafHi ⟨17, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨17, by decide⟩ i)
      (CT755Cell32.leafHi ⟨17, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5756 (main, cell 32 pos 18): `deltaX > 0` on the leaf box. -/
theorem dxp_5756 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨18, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨18, by decide⟩ i)
      (CT755Cell32.leafHi ⟨18, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨18, by decide⟩ i)
      (CT755Cell32.leafHi ⟨18, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5757 (main, cell 32 pos 19): `deltaX > 0` on the leaf box. -/
theorem dxp_5757 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨19, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨19, by decide⟩ i)
      (CT755Cell32.leafHi ⟨19, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨19, by decide⟩ i)
      (CT755Cell32.leafHi ⟨19, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5758 (main, cell 32 pos 20): `deltaX > 0` on the leaf box. -/
theorem dxp_5758 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨20, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨20, by decide⟩ i)
      (CT755Cell32.leafHi ⟨20, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨20, by decide⟩ i)
      (CT755Cell32.leafHi ⟨20, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5759 (main, cell 32 pos 21): `deltaX > 0` on the leaf box. -/
theorem dxp_5759 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨21, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨21, by decide⟩ i)
      (CT755Cell32.leafHi ⟨21, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨21, by decide⟩ i)
      (CT755Cell32.leafHi ⟨21, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5760 (main, cell 32 pos 22): `deltaX > 0` on the leaf box. -/
theorem dxp_5760 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨22, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨22, by decide⟩ i)
      (CT755Cell32.leafHi ⟨22, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨22, by decide⟩ i)
      (CT755Cell32.leafHi ⟨22, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5761 (main, cell 32 pos 23): `deltaX > 0` on the leaf box. -/
theorem dxp_5761 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨23, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨23, by decide⟩ i)
      (CT755Cell32.leafHi ⟨23, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨23, by decide⟩ i)
      (CT755Cell32.leafHi ⟨23, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5763 (main, cell 32 pos 25): `deltaX > 0` on the leaf box. -/
theorem dxp_5763 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨25, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨25, by decide⟩ i)
      (CT755Cell32.leafHi ⟨25, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨25, by decide⟩ i)
      (CT755Cell32.leafHi ⟨25, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5764 (main, cell 32 pos 26): `deltaX > 0` on the leaf box. -/
theorem dxp_5764 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨26, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨26, by decide⟩ i)
      (CT755Cell32.leafHi ⟨26, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨26, by decide⟩ i)
      (CT755Cell32.leafHi ⟨26, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5768 (main, cell 32 pos 30): `deltaX > 0` on the leaf box. -/
theorem dxp_5768 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨30, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨30, by decide⟩ i)
      (CT755Cell32.leafHi ⟨30, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨30, by decide⟩ i)
      (CT755Cell32.leafHi ⟨30, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5769 (main, cell 32 pos 31): `deltaX > 0` on the leaf box. -/
theorem dxp_5769 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨31, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨31, by decide⟩ i)
      (CT755Cell32.leafHi ⟨31, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨31, by decide⟩ i)
      (CT755Cell32.leafHi ⟨31, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5772 (main, cell 32 pos 34): `deltaX > 0` on the leaf box. -/
theorem dxp_5772 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨34, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨34, by decide⟩ i)
      (CT755Cell32.leafHi ⟨34, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨34, by decide⟩ i)
      (CT755Cell32.leafHi ⟨34, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5774 (main, cell 32 pos 36): `deltaX > 0` on the leaf box. -/
theorem dxp_5774 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨36, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨36, by decide⟩ i)
      (CT755Cell32.leafHi ⟨36, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨36, by decide⟩ i)
      (CT755Cell32.leafHi ⟨36, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5776 (main, cell 32 pos 38): `deltaX > 0` on the leaf box. -/
theorem dxp_5776 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨38, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨38, by decide⟩ i)
      (CT755Cell32.leafHi ⟨38, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨38, by decide⟩ i)
      (CT755Cell32.leafHi ⟨38, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5778 (main, cell 32 pos 40): `deltaX > 0` on the leaf box. -/
theorem dxp_5778 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨40, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨40, by decide⟩ i)
      (CT755Cell32.leafHi ⟨40, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨40, by decide⟩ i)
      (CT755Cell32.leafHi ⟨40, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5779 (main, cell 32 pos 41): `deltaX > 0` on the leaf box. -/
theorem dxp_5779 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨41, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨41, by decide⟩ i)
      (CT755Cell32.leafHi ⟨41, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨41, by decide⟩ i)
      (CT755Cell32.leafHi ⟨41, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5781 (main, cell 32 pos 43): `deltaX > 0` on the leaf box. -/
theorem dxp_5781 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨43, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨43, by decide⟩ i)
      (CT755Cell32.leafHi ⟨43, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨43, by decide⟩ i)
      (CT755Cell32.leafHi ⟨43, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5783 (main, cell 32 pos 45): `deltaX > 0` on the leaf box. -/
theorem dxp_5783 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨45, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨45, by decide⟩ i)
      (CT755Cell32.leafHi ⟨45, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨45, by decide⟩ i)
      (CT755Cell32.leafHi ⟨45, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5785 (main, cell 32 pos 47): `deltaX > 0` on the leaf box. -/
theorem dxp_5785 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨47, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨47, by decide⟩ i)
      (CT755Cell32.leafHi ⟨47, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨47, by decide⟩ i)
      (CT755Cell32.leafHi ⟨47, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5786 (main, cell 32 pos 48): `deltaX > 0` on the leaf box. -/
theorem dxp_5786 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨48, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨48, by decide⟩ i)
      (CT755Cell32.leafHi ⟨48, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨48, by decide⟩ i)
      (CT755Cell32.leafHi ⟨48, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5787 (main, cell 32 pos 49): `deltaX > 0` on the leaf box. -/
theorem dxp_5787 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨49, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨49, by decide⟩ i)
      (CT755Cell32.leafHi ⟨49, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨49, by decide⟩ i)
      (CT755Cell32.leafHi ⟨49, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5788 (main, cell 32 pos 50): `deltaX > 0` on the leaf box. -/
theorem dxp_5788 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨50, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨50, by decide⟩ i)
      (CT755Cell32.leafHi ⟨50, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨50, by decide⟩ i)
      (CT755Cell32.leafHi ⟨50, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5789 (main, cell 32 pos 51): `deltaX > 0` on the leaf box. -/
theorem dxp_5789 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨51, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨51, by decide⟩ i)
      (CT755Cell32.leafHi ⟨51, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨51, by decide⟩ i)
      (CT755Cell32.leafHi ⟨51, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5790 (main, cell 32 pos 52): `deltaX > 0` on the leaf box. -/
theorem dxp_5790 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨52, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨52, by decide⟩ i)
      (CT755Cell32.leafHi ⟨52, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨52, by decide⟩ i)
      (CT755Cell32.leafHi ⟨52, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5791 (main, cell 32 pos 53): `deltaX > 0` on the leaf box. -/
theorem dxp_5791 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨53, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨53, by decide⟩ i)
      (CT755Cell32.leafHi ⟨53, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨53, by decide⟩ i)
      (CT755Cell32.leafHi ⟨53, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5793 (main, cell 32 pos 55): `deltaX > 0` on the leaf box. -/
theorem dxp_5793 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨55, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨55, by decide⟩ i)
      (CT755Cell32.leafHi ⟨55, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨55, by decide⟩ i)
      (CT755Cell32.leafHi ⟨55, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5795 (main, cell 32 pos 57): `deltaX > 0` on the leaf box. -/
theorem dxp_5795 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨57, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨57, by decide⟩ i)
      (CT755Cell32.leafHi ⟨57, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨57, by decide⟩ i)
      (CT755Cell32.leafHi ⟨57, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5796 (main, cell 32 pos 58): `deltaX > 0` on the leaf box. -/
theorem dxp_5796 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨58, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨58, by decide⟩ i)
      (CT755Cell32.leafHi ⟨58, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨58, by decide⟩ i)
      (CT755Cell32.leafHi ⟨58, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5797 (main, cell 32 pos 59): `deltaX > 0` on the leaf box. -/
theorem dxp_5797 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨59, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨59, by decide⟩ i)
      (CT755Cell32.leafHi ⟨59, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨59, by decide⟩ i)
      (CT755Cell32.leafHi ⟨59, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5798 (main, cell 32 pos 60): `deltaX > 0` on the leaf box. -/
theorem dxp_5798 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨60, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨60, by decide⟩ i)
      (CT755Cell32.leafHi ⟨60, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨60, by decide⟩ i)
      (CT755Cell32.leafHi ⟨60, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5799 (main, cell 32 pos 61): `deltaX > 0` on the leaf box. -/
theorem dxp_5799 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨61, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨61, by decide⟩ i)
      (CT755Cell32.leafHi ⟨61, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨61, by decide⟩ i)
      (CT755Cell32.leafHi ⟨61, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5800 (main, cell 32 pos 62): `deltaX > 0` on the leaf box. -/
theorem dxp_5800 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨62, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨62, by decide⟩ i)
      (CT755Cell32.leafHi ⟨62, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨62, by decide⟩ i)
      (CT755Cell32.leafHi ⟨62, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5802 (main, cell 32 pos 64): `deltaX > 0` on the leaf box. -/
theorem dxp_5802 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨64, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨64, by decide⟩ i)
      (CT755Cell32.leafHi ⟨64, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨64, by decide⟩ i)
      (CT755Cell32.leafHi ⟨64, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5804 (main, cell 32 pos 66): `deltaX > 0` on the leaf box. -/
theorem dxp_5804 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨66, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨66, by decide⟩ i)
      (CT755Cell32.leafHi ⟨66, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨66, by decide⟩ i)
      (CT755Cell32.leafHi ⟨66, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5805 (main, cell 32 pos 67): `deltaX > 0` on the leaf box. -/
theorem dxp_5805 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨67, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨67, by decide⟩ i)
      (CT755Cell32.leafHi ⟨67, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨67, by decide⟩ i)
      (CT755Cell32.leafHi ⟨67, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5806 (main, cell 32 pos 68): `deltaX > 0` on the leaf box. -/
theorem dxp_5806 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨68, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨68, by decide⟩ i)
      (CT755Cell32.leafHi ⟨68, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨68, by decide⟩ i)
      (CT755Cell32.leafHi ⟨68, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5807 (main, cell 32 pos 69): `deltaX > 0` on the leaf box. -/
theorem dxp_5807 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨69, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨69, by decide⟩ i)
      (CT755Cell32.leafHi ⟨69, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨69, by decide⟩ i)
      (CT755Cell32.leafHi ⟨69, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5808 (main, cell 32 pos 70): `deltaX > 0` on the leaf box. -/
theorem dxp_5808 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨70, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨70, by decide⟩ i)
      (CT755Cell32.leafHi ⟨70, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨70, by decide⟩ i)
      (CT755Cell32.leafHi ⟨70, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5809 (main, cell 32 pos 71): `deltaX > 0` on the leaf box. -/
theorem dxp_5809 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨71, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨71, by decide⟩ i)
      (CT755Cell32.leafHi ⟨71, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨71, by decide⟩ i)
      (CT755Cell32.leafHi ⟨71, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5810 (main, cell 32 pos 72): `deltaX > 0` on the leaf box. -/
theorem dxp_5810 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨72, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨72, by decide⟩ i)
      (CT755Cell32.leafHi ⟨72, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨72, by decide⟩ i)
      (CT755Cell32.leafHi ⟨72, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5811 (main, cell 32 pos 73): `deltaX > 0` on the leaf box. -/
theorem dxp_5811 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨73, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨73, by decide⟩ i)
      (CT755Cell32.leafHi ⟨73, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨73, by decide⟩ i)
      (CT755Cell32.leafHi ⟨73, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5812 (main, cell 32 pos 74): `deltaX > 0` on the leaf box. -/
theorem dxp_5812 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨74, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨74, by decide⟩ i)
      (CT755Cell32.leafHi ⟨74, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨74, by decide⟩ i)
      (CT755Cell32.leafHi ⟨74, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5813 (main, cell 32 pos 75): `deltaX > 0` on the leaf box. -/
theorem dxp_5813 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨75, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨75, by decide⟩ i)
      (CT755Cell32.leafHi ⟨75, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨75, by decide⟩ i)
      (CT755Cell32.leafHi ⟨75, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5814 (main, cell 32 pos 76): `deltaX > 0` on the leaf box. -/
theorem dxp_5814 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨76, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨76, by decide⟩ i)
      (CT755Cell32.leafHi ⟨76, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨76, by decide⟩ i)
      (CT755Cell32.leafHi ⟨76, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5815 (main, cell 32 pos 77): `deltaX > 0` on the leaf box. -/
theorem dxp_5815 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨77, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨77, by decide⟩ i)
      (CT755Cell32.leafHi ⟨77, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨77, by decide⟩ i)
      (CT755Cell32.leafHi ⟨77, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5816 (main, cell 32 pos 78): `deltaX > 0` on the leaf box. -/
theorem dxp_5816 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨78, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨78, by decide⟩ i)
      (CT755Cell32.leafHi ⟨78, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨78, by decide⟩ i)
      (CT755Cell32.leafHi ⟨78, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5817 (main, cell 32 pos 79): `deltaX > 0` on the leaf box. -/
theorem dxp_5817 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨79, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨79, by decide⟩ i)
      (CT755Cell32.leafHi ⟨79, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨79, by decide⟩ i)
      (CT755Cell32.leafHi ⟨79, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5818 (main, cell 32 pos 80): `deltaX > 0` on the leaf box. -/
theorem dxp_5818 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨80, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨80, by decide⟩ i)
      (CT755Cell32.leafHi ⟨80, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨80, by decide⟩ i)
      (CT755Cell32.leafHi ⟨80, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5819 (main, cell 32 pos 81): `deltaX > 0` on the leaf box. -/
theorem dxp_5819 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨81, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨81, by decide⟩ i)
      (CT755Cell32.leafHi ⟨81, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨81, by decide⟩ i)
      (CT755Cell32.leafHi ⟨81, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5820 (main, cell 32 pos 82): `deltaX > 0` on the leaf box. -/
theorem dxp_5820 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨82, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨82, by decide⟩ i)
      (CT755Cell32.leafHi ⟨82, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨82, by decide⟩ i)
      (CT755Cell32.leafHi ⟨82, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5821 (main, cell 32 pos 83): `deltaX > 0` on the leaf box. -/
theorem dxp_5821 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨83, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨83, by decide⟩ i)
      (CT755Cell32.leafHi ⟨83, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨83, by decide⟩ i)
      (CT755Cell32.leafHi ⟨83, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5823 (main, cell 32 pos 85): `deltaX > 0` on the leaf box. -/
theorem dxp_5823 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨85, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨85, by decide⟩ i)
      (CT755Cell32.leafHi ⟨85, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨85, by decide⟩ i)
      (CT755Cell32.leafHi ⟨85, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5824 (main, cell 32 pos 86): `deltaX > 0` on the leaf box. -/
theorem dxp_5824 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨86, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨86, by decide⟩ i)
      (CT755Cell32.leafHi ⟨86, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨86, by decide⟩ i)
      (CT755Cell32.leafHi ⟨86, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5826 (main, cell 32 pos 88): `deltaX > 0` on the leaf box. -/
theorem dxp_5826 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨88, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨88, by decide⟩ i)
      (CT755Cell32.leafHi ⟨88, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨88, by decide⟩ i)
      (CT755Cell32.leafHi ⟨88, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5828 (main, cell 32 pos 90): `deltaX > 0` on the leaf box. -/
theorem dxp_5828 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨90, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨90, by decide⟩ i)
      (CT755Cell32.leafHi ⟨90, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨90, by decide⟩ i)
      (CT755Cell32.leafHi ⟨90, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5831 (main, cell 32 pos 93): `deltaX > 0` on the leaf box. -/
theorem dxp_5831 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨93, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨93, by decide⟩ i)
      (CT755Cell32.leafHi ⟨93, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨93, by decide⟩ i)
      (CT755Cell32.leafHi ⟨93, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5833 (main, cell 32 pos 95): `deltaX > 0` on the leaf box. -/
theorem dxp_5833 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨95, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨95, by decide⟩ i)
      (CT755Cell32.leafHi ⟨95, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨95, by decide⟩ i)
      (CT755Cell32.leafHi ⟨95, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5834 (main, cell 32 pos 96): `deltaX > 0` on the leaf box. -/
theorem dxp_5834 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨96, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨96, by decide⟩ i)
      (CT755Cell32.leafHi ⟨96, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨96, by decide⟩ i)
      (CT755Cell32.leafHi ⟨96, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5837 (main, cell 32 pos 99): `deltaX > 0` on the leaf box. -/
theorem dxp_5837 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨99, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨99, by decide⟩ i)
      (CT755Cell32.leafHi ⟨99, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨99, by decide⟩ i)
      (CT755Cell32.leafHi ⟨99, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5839 (main, cell 32 pos 101): `deltaX > 0` on the leaf box. -/
theorem dxp_5839 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨101, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨101, by decide⟩ i)
      (CT755Cell32.leafHi ⟨101, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨101, by decide⟩ i)
      (CT755Cell32.leafHi ⟨101, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5840 (main, cell 32 pos 102): `deltaX > 0` on the leaf box. -/
theorem dxp_5840 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨102, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨102, by decide⟩ i)
      (CT755Cell32.leafHi ⟨102, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨102, by decide⟩ i)
      (CT755Cell32.leafHi ⟨102, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5843 (main, cell 32 pos 105): `deltaX > 0` on the leaf box. -/
theorem dxp_5843 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨105, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨105, by decide⟩ i)
      (CT755Cell32.leafHi ⟨105, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨105, by decide⟩ i)
      (CT755Cell32.leafHi ⟨105, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5844 (main, cell 32 pos 106): `deltaX > 0` on the leaf box. -/
theorem dxp_5844 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨106, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨106, by decide⟩ i)
      (CT755Cell32.leafHi ⟨106, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨106, by decide⟩ i)
      (CT755Cell32.leafHi ⟨106, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5845 (main, cell 32 pos 107): `deltaX > 0` on the leaf box. -/
theorem dxp_5845 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨107, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨107, by decide⟩ i)
      (CT755Cell32.leafHi ⟨107, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨107, by decide⟩ i)
      (CT755Cell32.leafHi ⟨107, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5846 (main, cell 32 pos 108): `deltaX > 0` on the leaf box. -/
theorem dxp_5846 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨108, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨108, by decide⟩ i)
      (CT755Cell32.leafHi ⟨108, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨108, by decide⟩ i)
      (CT755Cell32.leafHi ⟨108, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5848 (main, cell 32 pos 110): `deltaX > 0` on the leaf box. -/
theorem dxp_5848 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨110, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨110, by decide⟩ i)
      (CT755Cell32.leafHi ⟨110, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨110, by decide⟩ i)
      (CT755Cell32.leafHi ⟨110, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5849 (main, cell 32 pos 111): `deltaX > 0` on the leaf box. -/
theorem dxp_5849 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨111, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨111, by decide⟩ i)
      (CT755Cell32.leafHi ⟨111, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨111, by decide⟩ i)
      (CT755Cell32.leafHi ⟨111, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5851 (main, cell 32 pos 113): `deltaX > 0` on the leaf box. -/
theorem dxp_5851 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨113, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨113, by decide⟩ i)
      (CT755Cell32.leafHi ⟨113, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨113, by decide⟩ i)
      (CT755Cell32.leafHi ⟨113, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5852 (main, cell 32 pos 114): `deltaX > 0` on the leaf box. -/
theorem dxp_5852 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨114, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨114, by decide⟩ i)
      (CT755Cell32.leafHi ⟨114, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨114, by decide⟩ i)
      (CT755Cell32.leafHi ⟨114, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5854 (main, cell 32 pos 116): `deltaX > 0` on the leaf box. -/
theorem dxp_5854 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨116, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨116, by decide⟩ i)
      (CT755Cell32.leafHi ⟨116, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨116, by decide⟩ i)
      (CT755Cell32.leafHi ⟨116, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5855 (main, cell 32 pos 117): `deltaX > 0` on the leaf box. -/
theorem dxp_5855 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨117, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨117, by decide⟩ i)
      (CT755Cell32.leafHi ⟨117, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨117, by decide⟩ i)
      (CT755Cell32.leafHi ⟨117, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5856 (main, cell 32 pos 118): `deltaX > 0` on the leaf box. -/
theorem dxp_5856 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨118, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨118, by decide⟩ i)
      (CT755Cell32.leafHi ⟨118, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨118, by decide⟩ i)
      (CT755Cell32.leafHi ⟨118, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5858 (main, cell 32 pos 120): `deltaX > 0` on the leaf box. -/
theorem dxp_5858 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨120, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨120, by decide⟩ i)
      (CT755Cell32.leafHi ⟨120, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨120, by decide⟩ i)
      (CT755Cell32.leafHi ⟨120, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5859 (main, cell 32 pos 121): `deltaX > 0` on the leaf box. -/
theorem dxp_5859 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨121, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨121, by decide⟩ i)
      (CT755Cell32.leafHi ⟨121, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨121, by decide⟩ i)
      (CT755Cell32.leafHi ⟨121, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5860 (main, cell 32 pos 122): `deltaX > 0` on the leaf box. -/
theorem dxp_5860 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨122, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨122, by decide⟩ i)
      (CT755Cell32.leafHi ⟨122, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨122, by decide⟩ i)
      (CT755Cell32.leafHi ⟨122, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5862 (main, cell 32 pos 124): `deltaX > 0` on the leaf box. -/
theorem dxp_5862 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨124, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨124, by decide⟩ i)
      (CT755Cell32.leafHi ⟨124, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨124, by decide⟩ i)
      (CT755Cell32.leafHi ⟨124, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5864 (main, cell 32 pos 126): `deltaX > 0` on the leaf box. -/
theorem dxp_5864 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨126, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨126, by decide⟩ i)
      (CT755Cell32.leafHi ⟨126, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨126, by decide⟩ i)
      (CT755Cell32.leafHi ⟨126, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5865 (main, cell 32 pos 127): `deltaX > 0` on the leaf box. -/
theorem dxp_5865 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨127, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨127, by decide⟩ i)
      (CT755Cell32.leafHi ⟨127, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨127, by decide⟩ i)
      (CT755Cell32.leafHi ⟨127, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5866 (main, cell 32 pos 128): `deltaX > 0` on the leaf box. -/
theorem dxp_5866 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨128, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨128, by decide⟩ i)
      (CT755Cell32.leafHi ⟨128, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨128, by decide⟩ i)
      (CT755Cell32.leafHi ⟨128, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5867 (main, cell 32 pos 129): `deltaX > 0` on the leaf box. -/
theorem dxp_5867 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨129, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨129, by decide⟩ i)
      (CT755Cell32.leafHi ⟨129, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨129, by decide⟩ i)
      (CT755Cell32.leafHi ⟨129, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5868 (main, cell 32 pos 130): `deltaX > 0` on the leaf box. -/
theorem dxp_5868 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨130, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨130, by decide⟩ i)
      (CT755Cell32.leafHi ⟨130, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨130, by decide⟩ i)
      (CT755Cell32.leafHi ⟨130, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5869 (main, cell 32 pos 131): `deltaX > 0` on the leaf box. -/
theorem dxp_5869 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨131, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨131, by decide⟩ i)
      (CT755Cell32.leafHi ⟨131, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨131, by decide⟩ i)
      (CT755Cell32.leafHi ⟨131, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5870 (main, cell 32 pos 132): `deltaX > 0` on the leaf box. -/
theorem dxp_5870 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨132, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨132, by decide⟩ i)
      (CT755Cell32.leafHi ⟨132, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨132, by decide⟩ i)
      (CT755Cell32.leafHi ⟨132, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5871 (main, cell 32 pos 133): `deltaX > 0` on the leaf box. -/
theorem dxp_5871 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨133, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨133, by decide⟩ i)
      (CT755Cell32.leafHi ⟨133, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨133, by decide⟩ i)
      (CT755Cell32.leafHi ⟨133, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5872 (main, cell 32 pos 134): `deltaX > 0` on the leaf box. -/
theorem dxp_5872 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨134, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨134, by decide⟩ i)
      (CT755Cell32.leafHi ⟨134, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨134, by decide⟩ i)
      (CT755Cell32.leafHi ⟨134, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5873 (main, cell 32 pos 135): `deltaX > 0` on the leaf box. -/
theorem dxp_5873 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨135, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨135, by decide⟩ i)
      (CT755Cell32.leafHi ⟨135, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨135, by decide⟩ i)
      (CT755Cell32.leafHi ⟨135, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5874 (main, cell 32 pos 136): `deltaX > 0` on the leaf box. -/
theorem dxp_5874 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨136, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨136, by decide⟩ i)
      (CT755Cell32.leafHi ⟨136, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨136, by decide⟩ i)
      (CT755Cell32.leafHi ⟨136, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5875 (main, cell 32 pos 137): `deltaX > 0` on the leaf box. -/
theorem dxp_5875 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨137, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨137, by decide⟩ i)
      (CT755Cell32.leafHi ⟨137, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨137, by decide⟩ i)
      (CT755Cell32.leafHi ⟨137, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5876 (main, cell 32 pos 138): `deltaX > 0` on the leaf box. -/
theorem dxp_5876 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨138, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨138, by decide⟩ i)
      (CT755Cell32.leafHi ⟨138, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨138, by decide⟩ i)
      (CT755Cell32.leafHi ⟨138, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5877 (main, cell 32 pos 139): `deltaX > 0` on the leaf box. -/
theorem dxp_5877 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨139, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨139, by decide⟩ i)
      (CT755Cell32.leafHi ⟨139, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨139, by decide⟩ i)
      (CT755Cell32.leafHi ⟨139, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5878 (main, cell 32 pos 140): `deltaX > 0` on the leaf box. -/
theorem dxp_5878 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨140, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨140, by decide⟩ i)
      (CT755Cell32.leafHi ⟨140, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨140, by decide⟩ i)
      (CT755Cell32.leafHi ⟨140, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5879 (main, cell 32 pos 141): `deltaX > 0` on the leaf box. -/
theorem dxp_5879 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨141, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨141, by decide⟩ i)
      (CT755Cell32.leafHi ⟨141, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨141, by decide⟩ i)
      (CT755Cell32.leafHi ⟨141, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5880 (main, cell 32 pos 142): `deltaX > 0` on the leaf box. -/
theorem dxp_5880 (x : Fin 6 → ℝ)
    (hx : (CT755Cell32.leafB ⟨142, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell32.leafLo ⟨142, by decide⟩ i)
      (CT755Cell32.leafHi ⟨142, by decide⟩ i))
    (fun i => halfQ (CT755Cell32.leafLo ⟨142, by decide⟩ i)
      (CT755Cell32.leafHi ⟨142, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- The cell leaves as one dispatch. -/
theorem all_leaves (j : Fin 143) : ∀ x : Fin 6 → ℝ,
    (CT755Cell32.leafB j).mem x → SB755.P x := by
  intro x hx
  fin_cases j
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨0, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨0, by decide⟩ i)
        (hx i).1)
      (dxp_5738 x hx)
      (P2LmainB115.L5738.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨1, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨1, by decide⟩ i)
        (hx i).1)
      (dxp_5739 x hx)
      (P2LmainB115.L5739.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨2, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨2, by decide⟩ i)
        (hx i).1)
      (dxp_5740 x hx)
      (P2LmainB115.L5740.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨3, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨3, by decide⟩ i)
        (hx i).1)
      (dxp_5741 x hx)
      (P2LmainB115.L5741.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨4, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨4, by decide⟩ i)
        (hx i).1)
      (dxp_5742 x hx)
      (P2LmainB115.L5742.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨5, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨5, by decide⟩ i)
        (hx i).1)
      (dxp_5743 x hx)
      (P2LmainB115.L5743.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨6, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨6, by decide⟩ i)
        (hx i).1)
      (dxp_5744 x hx)
      (P2LmainB115.L5744.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨7, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨7, by decide⟩ i)
        (hx i).1)
      (dxp_5745 x hx)
      (P2LmainB115.L5745.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨8, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨8, by decide⟩ i)
        (hx i).1)
      (dxp_5746 x hx)
      (P2LmainB115.L5746.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨9, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨9, by decide⟩ i)
        (hx i).1)
      (dxp_5747 x hx)
      (P2LmainB115.L5747.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨10, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨10, by decide⟩ i)
        (hx i).1)
      (dxp_5748 x hx)
      (P2LmainB115.L5748.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨11, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨11, by decide⟩ i)
        (hx i).1)
      (dxp_5749 x hx)
      (P2LmainB115.L5749.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨12, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨12, by decide⟩ i)
        (hx i).1)
      (dxp_5750 x hx)
      (P2LmainB115.L5750.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨13, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨13, by decide⟩ i)
        (hx i).1)
      (dxp_5751 x hx)
      (P2LmainB115.L5751.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨14, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨14, by decide⟩ i)
        (hx i).1)
      (dxp_5752 x hx)
      (P2LmainB115.L5752.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨15, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨15, by decide⟩ i)
        (hx i).1)
      (dxp_5753 x hx)
      (P2LmainB116.L5753.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨16, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨16, by decide⟩ i)
        (hx i).1)
      (dxp_5754 x hx)
      (P2LmainB116.L5754.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨17, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨17, by decide⟩ i)
        (hx i).1)
      (dxp_5755 x hx)
      (P2LmainB116.L5755.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨18, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨18, by decide⟩ i)
        (hx i).1)
      (dxp_5756 x hx)
      (P2LmainB116.L5756.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨19, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨19, by decide⟩ i)
        (hx i).1)
      (dxp_5757 x hx)
      (P2LmainB116.L5757.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨20, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨20, by decide⟩ i)
        (hx i).1)
      (dxp_5758 x hx)
      (P2LmainB116.L5758.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨21, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨21, by decide⟩ i)
        (hx i).1)
      (dxp_5759 x hx)
      (P2LmainB116.L5759.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨22, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨22, by decide⟩ i)
        (hx i).1)
      (dxp_5760 x hx)
      (P2LmainB116.L5760.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨23, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨23, by decide⟩ i)
        (hx i).1)
      (dxp_5761 x hx)
      (P2LmainB116.L5761.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L5762.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨25, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨25, by decide⟩ i)
        (hx i).1)
      (dxp_5763 x hx)
      (P2LmainB116.L5763.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨26, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨26, by decide⟩ i)
        (hx i).1)
      (dxp_5764 x hx)
      (P2LmainB116.L5764.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L5765.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L5766.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨29, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨29, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L5767.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨30, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨30, by decide⟩ i)
        (hx i).1)
      (dxp_5768 x hx)
      (P2LmainB116.L5768.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨31, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨31, by decide⟩ i)
        (hx i).1)
      (dxp_5769 x hx)
      (P2LmainB116.L5769.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L5770.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L5771.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨34, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨34, by decide⟩ i)
        (hx i).1)
      (dxp_5772 x hx)
      (P2LmainB116.L5772.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L5773.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨36, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨36, by decide⟩ i)
        (hx i).1)
      (dxp_5774 x hx)
      (P2LmainB116.L5774.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L5775.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨38, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨38, by decide⟩ i)
        (hx i).1)
      (dxp_5776 x hx)
      (P2LmainB116.L5776.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L5777.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨40, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨40, by decide⟩ i)
        (hx i).1)
      (dxp_5778 x hx)
      (P2LmainB116.L5778.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨41, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨41, by decide⟩ i)
        (hx i).1)
      (dxp_5779 x hx)
      (P2LmainB116.L5779.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L5780.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨43, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨43, by decide⟩ i)
        (hx i).1)
      (dxp_5781 x hx)
      (P2LmainB116.L5781.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L5782.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨45, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨45, by decide⟩ i)
        (hx i).1)
      (dxp_5783 x hx)
      (P2LmainB116.L5783.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L5784.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨47, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨47, by decide⟩ i)
        (hx i).1)
      (dxp_5785 x hx)
      (P2LmainB116.L5785.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨48, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨48, by decide⟩ i)
        (hx i).1)
      (dxp_5786 x hx)
      (P2LmainB116.L5786.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨49, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨49, by decide⟩ i)
        (hx i).1)
      (dxp_5787 x hx)
      (P2LmainB116.L5787.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨50, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨50, by decide⟩ i)
        (hx i).1)
      (dxp_5788 x hx)
      (P2LmainB116.L5788.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨51, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨51, by decide⟩ i)
        (hx i).1)
      (dxp_5789 x hx)
      (P2LmainB116.L5789.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨52, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨52, by decide⟩ i)
        (hx i).1)
      (dxp_5790 x hx)
      (P2LmainB117.L5790.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨53, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨53, by decide⟩ i)
        (hx i).1)
      (dxp_5791 x hx)
      (P2LmainB117.L5791.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨54, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨54, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L5792.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨55, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨55, by decide⟩ i)
        (hx i).1)
      (dxp_5793 x hx)
      (P2LmainB117.L5793.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨56, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨56, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L5794.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨57, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨57, by decide⟩ i)
        (hx i).1)
      (dxp_5795 x hx)
      (P2LmainB117.L5795.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨58, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨58, by decide⟩ i)
        (hx i).1)
      (dxp_5796 x hx)
      (P2LmainB117.L5796.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨59, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨59, by decide⟩ i)
        (hx i).1)
      (dxp_5797 x hx)
      (P2LmainB117.L5797.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨60, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨60, by decide⟩ i)
        (hx i).1)
      (dxp_5798 x hx)
      (P2LmainB117.L5798.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨61, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨61, by decide⟩ i)
        (hx i).1)
      (dxp_5799 x hx)
      (P2LmainB117.L5799.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨62, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨62, by decide⟩ i)
        (hx i).1)
      (dxp_5800 x hx)
      (P2LmainB117.L5800.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨63, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨63, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L5801.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨64, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨64, by decide⟩ i)
        (hx i).1)
      (dxp_5802 x hx)
      (P2LmainB117.L5802.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨65, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨65, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L5803.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨66, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨66, by decide⟩ i)
        (hx i).1)
      (dxp_5804 x hx)
      (P2LmainB117.L5804.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨67, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨67, by decide⟩ i)
        (hx i).1)
      (dxp_5805 x hx)
      (P2LmainB117.L5805.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨68, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨68, by decide⟩ i)
        (hx i).1)
      (dxp_5806 x hx)
      (P2LmainB117.L5806.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨69, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨69, by decide⟩ i)
        (hx i).1)
      (dxp_5807 x hx)
      (P2LmainB117.L5807.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨70, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨70, by decide⟩ i)
        (hx i).1)
      (dxp_5808 x hx)
      (P2LmainB117.L5808.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨71, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨71, by decide⟩ i)
        (hx i).1)
      (dxp_5809 x hx)
      (P2LmainB117.L5809.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨72, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨72, by decide⟩ i)
        (hx i).1)
      (dxp_5810 x hx)
      (P2LmainB117.L5810.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨73, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨73, by decide⟩ i)
        (hx i).1)
      (dxp_5811 x hx)
      (P2LmainB117.L5811.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨74, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨74, by decide⟩ i)
        (hx i).1)
      (dxp_5812 x hx)
      (P2LmainB117.L5812.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨75, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨75, by decide⟩ i)
        (hx i).1)
      (dxp_5813 x hx)
      (P2LmainB117.L5813.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨76, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨76, by decide⟩ i)
        (hx i).1)
      (dxp_5814 x hx)
      (P2LmainB117.L5814.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨77, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨77, by decide⟩ i)
        (hx i).1)
      (dxp_5815 x hx)
      (P2LmainB117.L5815.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨78, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨78, by decide⟩ i)
        (hx i).1)
      (dxp_5816 x hx)
      (P2LmainB117.L5816.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨79, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨79, by decide⟩ i)
        (hx i).1)
      (dxp_5817 x hx)
      (P2LmainB117.L5817.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨80, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨80, by decide⟩ i)
        (hx i).1)
      (dxp_5818 x hx)
      (P2LmainB117.L5818.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨81, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨81, by decide⟩ i)
        (hx i).1)
      (dxp_5819 x hx)
      (P2LmainB118.L5819.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨82, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨82, by decide⟩ i)
        (hx i).1)
      (dxp_5820 x hx)
      (P2LmainB118.L5820.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨83, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨83, by decide⟩ i)
        (hx i).1)
      (dxp_5821 x hx)
      (P2LmainB118.L5821.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨84, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨84, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L5822.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨85, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨85, by decide⟩ i)
        (hx i).1)
      (dxp_5823 x hx)
      (P2LmainB118.L5823.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨86, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨86, by decide⟩ i)
        (hx i).1)
      (dxp_5824 x hx)
      (P2LmainB118.L5824.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨87, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨87, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L5825.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨88, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨88, by decide⟩ i)
        (hx i).1)
      (dxp_5826 x hx)
      (P2LmainB118.L5826.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨89, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨89, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L5827.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨90, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨90, by decide⟩ i)
        (hx i).1)
      (dxp_5828 x hx)
      (P2LmainB118.L5828.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨91, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨91, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L5829.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨92, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨92, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L5830.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨93, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨93, by decide⟩ i)
        (hx i).1)
      (dxp_5831 x hx)
      (P2LmainB118.L5831.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨94, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨94, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L5832.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨95, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨95, by decide⟩ i)
        (hx i).1)
      (dxp_5833 x hx)
      (P2LmainB118.L5833.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨96, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨96, by decide⟩ i)
        (hx i).1)
      (dxp_5834 x hx)
      (P2LmainB118.L5834.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨97, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨97, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L5835.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨98, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨98, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L5836.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨99, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨99, by decide⟩ i)
        (hx i).1)
      (dxp_5837 x hx)
      (P2LmainB118.L5837.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨100, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨100, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L5838.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨101, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨101, by decide⟩ i)
        (hx i).1)
      (dxp_5839 x hx)
      (P2LmainB118.L5839.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨102, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨102, by decide⟩ i)
        (hx i).1)
      (dxp_5840 x hx)
      (P2LmainB118.L5840.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨103, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨103, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L5841.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨104, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨104, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L5842.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨105, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨105, by decide⟩ i)
        (hx i).1)
      (dxp_5843 x hx)
      (P2LmainB118.L5843.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨106, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨106, by decide⟩ i)
        (hx i).1)
      (dxp_5844 x hx)
      (P2LmainB118.L5844.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨107, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨107, by decide⟩ i)
        (hx i).1)
      (dxp_5845 x hx)
      (P2LmainB118.L5845.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨108, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨108, by decide⟩ i)
        (hx i).1)
      (dxp_5846 x hx)
      (P2LmainB118.L5846.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨109, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨109, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L5847.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨110, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨110, by decide⟩ i)
        (hx i).1)
      (dxp_5848 x hx)
      (P2LmainB118.L5848.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨111, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨111, by decide⟩ i)
        (hx i).1)
      (dxp_5849 x hx)
      (P2LmainB118.L5849.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨112, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨112, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L5850.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨113, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨113, by decide⟩ i)
        (hx i).1)
      (dxp_5851 x hx)
      (P2LmainB118.L5851.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨114, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨114, by decide⟩ i)
        (hx i).1)
      (dxp_5852 x hx)
      (P2LmainB118.L5852.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨115, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨115, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L5853.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨116, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨116, by decide⟩ i)
        (hx i).1)
      (dxp_5854 x hx)
      (P2LmainB118.L5854.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨117, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨117, by decide⟩ i)
        (hx i).1)
      (dxp_5855 x hx)
      (P2LmainB118.L5855.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨118, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨118, by decide⟩ i)
        (hx i).1)
      (dxp_5856 x hx)
      (P2LmainB118.L5856.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨119, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨119, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L5857.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨120, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨120, by decide⟩ i)
        (hx i).1)
      (dxp_5858 x hx)
      (P2LmainB118.L5858.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨121, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨121, by decide⟩ i)
        (hx i).1)
      (dxp_5859 x hx)
      (P2LmainB119.L5859.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨122, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨122, by decide⟩ i)
        (hx i).1)
      (dxp_5860 x hx)
      (P2LmainB119.L5860.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨123, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨123, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L5861.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨124, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨124, by decide⟩ i)
        (hx i).1)
      (dxp_5862 x hx)
      (P2LmainB119.L5862.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨125, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨125, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L5863.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨126, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨126, by decide⟩ i)
        (hx i).1)
      (dxp_5864 x hx)
      (P2LmainB119.L5864.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨127, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨127, by decide⟩ i)
        (hx i).1)
      (dxp_5865 x hx)
      (P2LmainB119.L5865.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨128, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨128, by decide⟩ i)
        (hx i).1)
      (dxp_5866 x hx)
      (P2LmainB119.L5866.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨129, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨129, by decide⟩ i)
        (hx i).1)
      (dxp_5867 x hx)
      (P2LmainB119.L5867.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨130, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨130, by decide⟩ i)
        (hx i).1)
      (dxp_5868 x hx)
      (P2LmainB119.L5868.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨131, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨131, by decide⟩ i)
        (hx i).1)
      (dxp_5869 x hx)
      (P2LmainB119.L5869.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨132, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨132, by decide⟩ i)
        (hx i).1)
      (dxp_5870 x hx)
      (P2LmainB119.L5870.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨133, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨133, by decide⟩ i)
        (hx i).1)
      (dxp_5871 x hx)
      (P2LmainB119.L5871.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨134, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨134, by decide⟩ i)
        (hx i).1)
      (dxp_5872 x hx)
      (P2LmainB119.L5872.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨135, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨135, by decide⟩ i)
        (hx i).1)
      (dxp_5873 x hx)
      (P2LmainB119.L5873.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨136, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨136, by decide⟩ i)
        (hx i).1)
      (dxp_5874 x hx)
      (P2LmainB119.L5874.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨137, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨137, by decide⟩ i)
        (hx i).1)
      (dxp_5875 x hx)
      (P2LmainB119.L5875.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨138, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨138, by decide⟩ i)
        (hx i).1)
      (dxp_5876 x hx)
      (P2LmainB119.L5876.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨139, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨139, by decide⟩ i)
        (hx i).1)
      (dxp_5877 x hx)
      (P2LmainB119.L5877.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨140, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨140, by decide⟩ i)
        (hx i).1)
      (dxp_5878 x hx)
      (P2LmainB119.L5878.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨141, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨141, by decide⟩ i)
        (hx i).1)
      (dxp_5879 x hx)
      (P2LmainB119.L5879.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell32.leafLo ⟨142, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨142, by decide⟩ i)
        (hx i).1)
      (dxp_5880 x hx)
      (P2LmainB119.L5880.target_pos x hx)

/-- **Cell cover**: the whole cell box satisfies the cover predicate. -/
theorem cell_cover (x : Fin 6 → ℝ) (hx : (SB755.cellBox 32).mem x) :
    SB755.P x :=
  CT755Cell32.coverTree_covers (fun j => all_leaves j) x hx

end

#print axioms cell_cover

end RT755Cell32
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
