/-
P2RT45 — lane `t11-222-land-w1` (2026-12-06).

Cell 45: 180 leaves (main:88, c126:12, s56:80).
Per-leaf disjunct dispatch + the cell cover through `CT755Cell45.coverTree`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.DeltaXTaylor
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Disj
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc126B7
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB169
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB170
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB171
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB172
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Ls56B4
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Ls56B5

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot755
namespace RT755Cell45

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero toQ_lt toQ_dZero)

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section

/-- Every cell leaf box has a strictly positive lower corner. -/
theorem leafLo_pos (j : Fin 180) (i : Fin 6) :
    (0 : ℚ) < ((CT755Cell45.leafLo j i).toQ) := by
  have h : (dZero.lt (CT755Cell45.leafLo j i)) = true := by
    revert j i
    decide +kernel
  have h2 := (toQ_lt dZero (CT755Cell45.leafLo j i)).mp h
  rwa [toQ_dZero] at h2

/-- Leaf 7726 (main, cell 45 pos 4): `deltaX > 0` on the leaf box. -/
theorem dxp_7726 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨4, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨4, by decide⟩ i)
      (CT755Cell45.leafHi ⟨4, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨4, by decide⟩ i)
      (CT755Cell45.leafHi ⟨4, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7731 (main, cell 45 pos 9): `deltaX > 0` on the leaf box. -/
theorem dxp_7731 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨9, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨9, by decide⟩ i)
      (CT755Cell45.leafHi ⟨9, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨9, by decide⟩ i)
      (CT755Cell45.leafHi ⟨9, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7735 (main, cell 45 pos 13): `deltaX > 0` on the leaf box. -/
theorem dxp_7735 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨13, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨13, by decide⟩ i)
      (CT755Cell45.leafHi ⟨13, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨13, by decide⟩ i)
      (CT755Cell45.leafHi ⟨13, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7739 (main, cell 45 pos 17): `deltaX > 0` on the leaf box. -/
theorem dxp_7739 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨17, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨17, by decide⟩ i)
      (CT755Cell45.leafHi ⟨17, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨17, by decide⟩ i)
      (CT755Cell45.leafHi ⟨17, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7742 (main, cell 45 pos 20): `deltaX > 0` on the leaf box. -/
theorem dxp_7742 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨20, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨20, by decide⟩ i)
      (CT755Cell45.leafHi ⟨20, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨20, by decide⟩ i)
      (CT755Cell45.leafHi ⟨20, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7743 (main, cell 45 pos 21): `deltaX > 0` on the leaf box. -/
theorem dxp_7743 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨21, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨21, by decide⟩ i)
      (CT755Cell45.leafHi ⟨21, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨21, by decide⟩ i)
      (CT755Cell45.leafHi ⟨21, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7746 (main, cell 45 pos 24): `deltaX > 0` on the leaf box. -/
theorem dxp_7746 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨24, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨24, by decide⟩ i)
      (CT755Cell45.leafHi ⟨24, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨24, by decide⟩ i)
      (CT755Cell45.leafHi ⟨24, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7747 (main, cell 45 pos 25): `deltaX > 0` on the leaf box. -/
theorem dxp_7747 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨25, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨25, by decide⟩ i)
      (CT755Cell45.leafHi ⟨25, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨25, by decide⟩ i)
      (CT755Cell45.leafHi ⟨25, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7750 (main, cell 45 pos 28): `deltaX > 0` on the leaf box. -/
theorem dxp_7750 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨28, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨28, by decide⟩ i)
      (CT755Cell45.leafHi ⟨28, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨28, by decide⟩ i)
      (CT755Cell45.leafHi ⟨28, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7752 (main, cell 45 pos 30): `deltaX > 0` on the leaf box. -/
theorem dxp_7752 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨30, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨30, by decide⟩ i)
      (CT755Cell45.leafHi ⟨30, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨30, by decide⟩ i)
      (CT755Cell45.leafHi ⟨30, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7754 (main, cell 45 pos 32): `deltaX > 0` on the leaf box. -/
theorem dxp_7754 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨32, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨32, by decide⟩ i)
      (CT755Cell45.leafHi ⟨32, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨32, by decide⟩ i)
      (CT755Cell45.leafHi ⟨32, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7755 (main, cell 45 pos 33): `deltaX > 0` on the leaf box. -/
theorem dxp_7755 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨33, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨33, by decide⟩ i)
      (CT755Cell45.leafHi ⟨33, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨33, by decide⟩ i)
      (CT755Cell45.leafHi ⟨33, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7758 (main, cell 45 pos 36): `deltaX > 0` on the leaf box. -/
theorem dxp_7758 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨36, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨36, by decide⟩ i)
      (CT755Cell45.leafHi ⟨36, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨36, by decide⟩ i)
      (CT755Cell45.leafHi ⟨36, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7759 (main, cell 45 pos 37): `deltaX > 0` on the leaf box. -/
theorem dxp_7759 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨37, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨37, by decide⟩ i)
      (CT755Cell45.leafHi ⟨37, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨37, by decide⟩ i)
      (CT755Cell45.leafHi ⟨37, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7761 (main, cell 45 pos 39): `deltaX > 0` on the leaf box. -/
theorem dxp_7761 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨39, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨39, by decide⟩ i)
      (CT755Cell45.leafHi ⟨39, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨39, by decide⟩ i)
      (CT755Cell45.leafHi ⟨39, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7763 (main, cell 45 pos 41): `deltaX > 0` on the leaf box. -/
theorem dxp_7763 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨41, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨41, by decide⟩ i)
      (CT755Cell45.leafHi ⟨41, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨41, by decide⟩ i)
      (CT755Cell45.leafHi ⟨41, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7764 (main, cell 45 pos 42): `deltaX > 0` on the leaf box. -/
theorem dxp_7764 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨42, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨42, by decide⟩ i)
      (CT755Cell45.leafHi ⟨42, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨42, by decide⟩ i)
      (CT755Cell45.leafHi ⟨42, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7765 (main, cell 45 pos 43): `deltaX > 0` on the leaf box. -/
theorem dxp_7765 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨43, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨43, by decide⟩ i)
      (CT755Cell45.leafHi ⟨43, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨43, by decide⟩ i)
      (CT755Cell45.leafHi ⟨43, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7766 (main, cell 45 pos 44): `deltaX > 0` on the leaf box. -/
theorem dxp_7766 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨44, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨44, by decide⟩ i)
      (CT755Cell45.leafHi ⟨44, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨44, by decide⟩ i)
      (CT755Cell45.leafHi ⟨44, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7772 (main, cell 45 pos 50): `deltaX > 0` on the leaf box. -/
theorem dxp_7772 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨50, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨50, by decide⟩ i)
      (CT755Cell45.leafHi ⟨50, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨50, by decide⟩ i)
      (CT755Cell45.leafHi ⟨50, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7777 (main, cell 45 pos 55): `deltaX > 0` on the leaf box. -/
theorem dxp_7777 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨55, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨55, by decide⟩ i)
      (CT755Cell45.leafHi ⟨55, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨55, by decide⟩ i)
      (CT755Cell45.leafHi ⟨55, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7781 (main, cell 45 pos 59): `deltaX > 0` on the leaf box. -/
theorem dxp_7781 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨59, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨59, by decide⟩ i)
      (CT755Cell45.leafHi ⟨59, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨59, by decide⟩ i)
      (CT755Cell45.leafHi ⟨59, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7785 (main, cell 45 pos 63): `deltaX > 0` on the leaf box. -/
theorem dxp_7785 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨63, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨63, by decide⟩ i)
      (CT755Cell45.leafHi ⟨63, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨63, by decide⟩ i)
      (CT755Cell45.leafHi ⟨63, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7788 (main, cell 45 pos 66): `deltaX > 0` on the leaf box. -/
theorem dxp_7788 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨66, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨66, by decide⟩ i)
      (CT755Cell45.leafHi ⟨66, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨66, by decide⟩ i)
      (CT755Cell45.leafHi ⟨66, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7789 (main, cell 45 pos 67): `deltaX > 0` on the leaf box. -/
theorem dxp_7789 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨67, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨67, by decide⟩ i)
      (CT755Cell45.leafHi ⟨67, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨67, by decide⟩ i)
      (CT755Cell45.leafHi ⟨67, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7792 (main, cell 45 pos 70): `deltaX > 0` on the leaf box. -/
theorem dxp_7792 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨70, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨70, by decide⟩ i)
      (CT755Cell45.leafHi ⟨70, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨70, by decide⟩ i)
      (CT755Cell45.leafHi ⟨70, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7793 (main, cell 45 pos 71): `deltaX > 0` on the leaf box. -/
theorem dxp_7793 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨71, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨71, by decide⟩ i)
      (CT755Cell45.leafHi ⟨71, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨71, by decide⟩ i)
      (CT755Cell45.leafHi ⟨71, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7794 (main, cell 45 pos 72): `deltaX > 0` on the leaf box. -/
theorem dxp_7794 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨72, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨72, by decide⟩ i)
      (CT755Cell45.leafHi ⟨72, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨72, by decide⟩ i)
      (CT755Cell45.leafHi ⟨72, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7797 (main, cell 45 pos 75): `deltaX > 0` on the leaf box. -/
theorem dxp_7797 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨75, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨75, by decide⟩ i)
      (CT755Cell45.leafHi ⟨75, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨75, by decide⟩ i)
      (CT755Cell45.leafHi ⟨75, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7800 (main, cell 45 pos 78): `deltaX > 0` on the leaf box. -/
theorem dxp_7800 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨78, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨78, by decide⟩ i)
      (CT755Cell45.leafHi ⟨78, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨78, by decide⟩ i)
      (CT755Cell45.leafHi ⟨78, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7803 (main, cell 45 pos 81): `deltaX > 0` on the leaf box. -/
theorem dxp_7803 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨81, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨81, by decide⟩ i)
      (CT755Cell45.leafHi ⟨81, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨81, by decide⟩ i)
      (CT755Cell45.leafHi ⟨81, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7804 (main, cell 45 pos 82): `deltaX > 0` on the leaf box. -/
theorem dxp_7804 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨82, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨82, by decide⟩ i)
      (CT755Cell45.leafHi ⟨82, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨82, by decide⟩ i)
      (CT755Cell45.leafHi ⟨82, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7807 (main, cell 45 pos 85): `deltaX > 0` on the leaf box. -/
theorem dxp_7807 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨85, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨85, by decide⟩ i)
      (CT755Cell45.leafHi ⟨85, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨85, by decide⟩ i)
      (CT755Cell45.leafHi ⟨85, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7808 (main, cell 45 pos 86): `deltaX > 0` on the leaf box. -/
theorem dxp_7808 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨86, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨86, by decide⟩ i)
      (CT755Cell45.leafHi ⟨86, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨86, by decide⟩ i)
      (CT755Cell45.leafHi ⟨86, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7809 (main, cell 45 pos 87): `deltaX > 0` on the leaf box. -/
theorem dxp_7809 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨87, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨87, by decide⟩ i)
      (CT755Cell45.leafHi ⟨87, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨87, by decide⟩ i)
      (CT755Cell45.leafHi ⟨87, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7812 (main, cell 45 pos 90): `deltaX > 0` on the leaf box. -/
theorem dxp_7812 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨90, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨90, by decide⟩ i)
      (CT755Cell45.leafHi ⟨90, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨90, by decide⟩ i)
      (CT755Cell45.leafHi ⟨90, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7815 (main, cell 45 pos 93): `deltaX > 0` on the leaf box. -/
theorem dxp_7815 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨93, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨93, by decide⟩ i)
      (CT755Cell45.leafHi ⟨93, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨93, by decide⟩ i)
      (CT755Cell45.leafHi ⟨93, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7818 (main, cell 45 pos 96): `deltaX > 0` on the leaf box. -/
theorem dxp_7818 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨96, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨96, by decide⟩ i)
      (CT755Cell45.leafHi ⟨96, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨96, by decide⟩ i)
      (CT755Cell45.leafHi ⟨96, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7820 (main, cell 45 pos 98): `deltaX > 0` on the leaf box. -/
theorem dxp_7820 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨98, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨98, by decide⟩ i)
      (CT755Cell45.leafHi ⟨98, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨98, by decide⟩ i)
      (CT755Cell45.leafHi ⟨98, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7822 (main, cell 45 pos 100): `deltaX > 0` on the leaf box. -/
theorem dxp_7822 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨100, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨100, by decide⟩ i)
      (CT755Cell45.leafHi ⟨100, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨100, by decide⟩ i)
      (CT755Cell45.leafHi ⟨100, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7826 (main, cell 45 pos 104): `deltaX > 0` on the leaf box. -/
theorem dxp_7826 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨104, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨104, by decide⟩ i)
      (CT755Cell45.leafHi ⟨104, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨104, by decide⟩ i)
      (CT755Cell45.leafHi ⟨104, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7829 (main, cell 45 pos 107): `deltaX > 0` on the leaf box. -/
theorem dxp_7829 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨107, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨107, by decide⟩ i)
      (CT755Cell45.leafHi ⟨107, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨107, by decide⟩ i)
      (CT755Cell45.leafHi ⟨107, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7832 (main, cell 45 pos 110): `deltaX > 0` on the leaf box. -/
theorem dxp_7832 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨110, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨110, by decide⟩ i)
      (CT755Cell45.leafHi ⟨110, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨110, by decide⟩ i)
      (CT755Cell45.leafHi ⟨110, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7834 (main, cell 45 pos 112): `deltaX > 0` on the leaf box. -/
theorem dxp_7834 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨112, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨112, by decide⟩ i)
      (CT755Cell45.leafHi ⟨112, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨112, by decide⟩ i)
      (CT755Cell45.leafHi ⟨112, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7835 (main, cell 45 pos 113): `deltaX > 0` on the leaf box. -/
theorem dxp_7835 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨113, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨113, by decide⟩ i)
      (CT755Cell45.leafHi ⟨113, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨113, by decide⟩ i)
      (CT755Cell45.leafHi ⟨113, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7836 (main, cell 45 pos 114): `deltaX > 0` on the leaf box. -/
theorem dxp_7836 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨114, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨114, by decide⟩ i)
      (CT755Cell45.leafHi ⟨114, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨114, by decide⟩ i)
      (CT755Cell45.leafHi ⟨114, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7837 (main, cell 45 pos 115): `deltaX > 0` on the leaf box. -/
theorem dxp_7837 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨115, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨115, by decide⟩ i)
      (CT755Cell45.leafHi ⟨115, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨115, by decide⟩ i)
      (CT755Cell45.leafHi ⟨115, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7838 (main, cell 45 pos 116): `deltaX > 0` on the leaf box. -/
theorem dxp_7838 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨116, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨116, by decide⟩ i)
      (CT755Cell45.leafHi ⟨116, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨116, by decide⟩ i)
      (CT755Cell45.leafHi ⟨116, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7839 (main, cell 45 pos 117): `deltaX > 0` on the leaf box. -/
theorem dxp_7839 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨117, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨117, by decide⟩ i)
      (CT755Cell45.leafHi ⟨117, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨117, by decide⟩ i)
      (CT755Cell45.leafHi ⟨117, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7840 (main, cell 45 pos 118): `deltaX > 0` on the leaf box. -/
theorem dxp_7840 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨118, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨118, by decide⟩ i)
      (CT755Cell45.leafHi ⟨118, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨118, by decide⟩ i)
      (CT755Cell45.leafHi ⟨118, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7844 (main, cell 45 pos 122): `deltaX > 0` on the leaf box. -/
theorem dxp_7844 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨122, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨122, by decide⟩ i)
      (CT755Cell45.leafHi ⟨122, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨122, by decide⟩ i)
      (CT755Cell45.leafHi ⟨122, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7847 (main, cell 45 pos 125): `deltaX > 0` on the leaf box. -/
theorem dxp_7847 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨125, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨125, by decide⟩ i)
      (CT755Cell45.leafHi ⟨125, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨125, by decide⟩ i)
      (CT755Cell45.leafHi ⟨125, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7850 (main, cell 45 pos 128): `deltaX > 0` on the leaf box. -/
theorem dxp_7850 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨128, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨128, by decide⟩ i)
      (CT755Cell45.leafHi ⟨128, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨128, by decide⟩ i)
      (CT755Cell45.leafHi ⟨128, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7852 (main, cell 45 pos 130): `deltaX > 0` on the leaf box. -/
theorem dxp_7852 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨130, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨130, by decide⟩ i)
      (CT755Cell45.leafHi ⟨130, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨130, by decide⟩ i)
      (CT755Cell45.leafHi ⟨130, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7853 (main, cell 45 pos 131): `deltaX > 0` on the leaf box. -/
theorem dxp_7853 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨131, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨131, by decide⟩ i)
      (CT755Cell45.leafHi ⟨131, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨131, by decide⟩ i)
      (CT755Cell45.leafHi ⟨131, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7854 (main, cell 45 pos 132): `deltaX > 0` on the leaf box. -/
theorem dxp_7854 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨132, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨132, by decide⟩ i)
      (CT755Cell45.leafHi ⟨132, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨132, by decide⟩ i)
      (CT755Cell45.leafHi ⟨132, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7855 (main, cell 45 pos 133): `deltaX > 0` on the leaf box. -/
theorem dxp_7855 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨133, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨133, by decide⟩ i)
      (CT755Cell45.leafHi ⟨133, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨133, by decide⟩ i)
      (CT755Cell45.leafHi ⟨133, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7856 (main, cell 45 pos 134): `deltaX > 0` on the leaf box. -/
theorem dxp_7856 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨134, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨134, by decide⟩ i)
      (CT755Cell45.leafHi ⟨134, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨134, by decide⟩ i)
      (CT755Cell45.leafHi ⟨134, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7857 (main, cell 45 pos 135): `deltaX > 0` on the leaf box. -/
theorem dxp_7857 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨135, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨135, by decide⟩ i)
      (CT755Cell45.leafHi ⟨135, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨135, by decide⟩ i)
      (CT755Cell45.leafHi ⟨135, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7858 (main, cell 45 pos 136): `deltaX > 0` on the leaf box. -/
theorem dxp_7858 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨136, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨136, by decide⟩ i)
      (CT755Cell45.leafHi ⟨136, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨136, by decide⟩ i)
      (CT755Cell45.leafHi ⟨136, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7862 (main, cell 45 pos 140): `deltaX > 0` on the leaf box. -/
theorem dxp_7862 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨140, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨140, by decide⟩ i)
      (CT755Cell45.leafHi ⟨140, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨140, by decide⟩ i)
      (CT755Cell45.leafHi ⟨140, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7864 (main, cell 45 pos 142): `deltaX > 0` on the leaf box. -/
theorem dxp_7864 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨142, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨142, by decide⟩ i)
      (CT755Cell45.leafHi ⟨142, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨142, by decide⟩ i)
      (CT755Cell45.leafHi ⟨142, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7865 (main, cell 45 pos 143): `deltaX > 0` on the leaf box. -/
theorem dxp_7865 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨143, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨143, by decide⟩ i)
      (CT755Cell45.leafHi ⟨143, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨143, by decide⟩ i)
      (CT755Cell45.leafHi ⟨143, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7866 (main, cell 45 pos 144): `deltaX > 0` on the leaf box. -/
theorem dxp_7866 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨144, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨144, by decide⟩ i)
      (CT755Cell45.leafHi ⟨144, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨144, by decide⟩ i)
      (CT755Cell45.leafHi ⟨144, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7867 (main, cell 45 pos 145): `deltaX > 0` on the leaf box. -/
theorem dxp_7867 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨145, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨145, by decide⟩ i)
      (CT755Cell45.leafHi ⟨145, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨145, by decide⟩ i)
      (CT755Cell45.leafHi ⟨145, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7868 (main, cell 45 pos 146): `deltaX > 0` on the leaf box. -/
theorem dxp_7868 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨146, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨146, by decide⟩ i)
      (CT755Cell45.leafHi ⟨146, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨146, by decide⟩ i)
      (CT755Cell45.leafHi ⟨146, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7869 (main, cell 45 pos 147): `deltaX > 0` on the leaf box. -/
theorem dxp_7869 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨147, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨147, by decide⟩ i)
      (CT755Cell45.leafHi ⟨147, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨147, by decide⟩ i)
      (CT755Cell45.leafHi ⟨147, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7870 (main, cell 45 pos 148): `deltaX > 0` on the leaf box. -/
theorem dxp_7870 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨148, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨148, by decide⟩ i)
      (CT755Cell45.leafHi ⟨148, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨148, by decide⟩ i)
      (CT755Cell45.leafHi ⟨148, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7871 (main, cell 45 pos 149): `deltaX > 0` on the leaf box. -/
theorem dxp_7871 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨149, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨149, by decide⟩ i)
      (CT755Cell45.leafHi ⟨149, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨149, by decide⟩ i)
      (CT755Cell45.leafHi ⟨149, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7875 (main, cell 45 pos 153): `deltaX > 0` on the leaf box. -/
theorem dxp_7875 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨153, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨153, by decide⟩ i)
      (CT755Cell45.leafHi ⟨153, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨153, by decide⟩ i)
      (CT755Cell45.leafHi ⟨153, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7878 (main, cell 45 pos 156): `deltaX > 0` on the leaf box. -/
theorem dxp_7878 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨156, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨156, by decide⟩ i)
      (CT755Cell45.leafHi ⟨156, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨156, by decide⟩ i)
      (CT755Cell45.leafHi ⟨156, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7880 (main, cell 45 pos 158): `deltaX > 0` on the leaf box. -/
theorem dxp_7880 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨158, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨158, by decide⟩ i)
      (CT755Cell45.leafHi ⟨158, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨158, by decide⟩ i)
      (CT755Cell45.leafHi ⟨158, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7881 (main, cell 45 pos 159): `deltaX > 0` on the leaf box. -/
theorem dxp_7881 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨159, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨159, by decide⟩ i)
      (CT755Cell45.leafHi ⟨159, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨159, by decide⟩ i)
      (CT755Cell45.leafHi ⟨159, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7882 (main, cell 45 pos 160): `deltaX > 0` on the leaf box. -/
theorem dxp_7882 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨160, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨160, by decide⟩ i)
      (CT755Cell45.leafHi ⟨160, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨160, by decide⟩ i)
      (CT755Cell45.leafHi ⟨160, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7883 (main, cell 45 pos 161): `deltaX > 0` on the leaf box. -/
theorem dxp_7883 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨161, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨161, by decide⟩ i)
      (CT755Cell45.leafHi ⟨161, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨161, by decide⟩ i)
      (CT755Cell45.leafHi ⟨161, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7884 (main, cell 45 pos 162): `deltaX > 0` on the leaf box. -/
theorem dxp_7884 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨162, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨162, by decide⟩ i)
      (CT755Cell45.leafHi ⟨162, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨162, by decide⟩ i)
      (CT755Cell45.leafHi ⟨162, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7885 (main, cell 45 pos 163): `deltaX > 0` on the leaf box. -/
theorem dxp_7885 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨163, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨163, by decide⟩ i)
      (CT755Cell45.leafHi ⟨163, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨163, by decide⟩ i)
      (CT755Cell45.leafHi ⟨163, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7886 (main, cell 45 pos 164): `deltaX > 0` on the leaf box. -/
theorem dxp_7886 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨164, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨164, by decide⟩ i)
      (CT755Cell45.leafHi ⟨164, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨164, by decide⟩ i)
      (CT755Cell45.leafHi ⟨164, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7889 (main, cell 45 pos 167): `deltaX > 0` on the leaf box. -/
theorem dxp_7889 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨167, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨167, by decide⟩ i)
      (CT755Cell45.leafHi ⟨167, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨167, by decide⟩ i)
      (CT755Cell45.leafHi ⟨167, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7890 (main, cell 45 pos 168): `deltaX > 0` on the leaf box. -/
theorem dxp_7890 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨168, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨168, by decide⟩ i)
      (CT755Cell45.leafHi ⟨168, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨168, by decide⟩ i)
      (CT755Cell45.leafHi ⟨168, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7891 (main, cell 45 pos 169): `deltaX > 0` on the leaf box. -/
theorem dxp_7891 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨169, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨169, by decide⟩ i)
      (CT755Cell45.leafHi ⟨169, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨169, by decide⟩ i)
      (CT755Cell45.leafHi ⟨169, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7892 (main, cell 45 pos 170): `deltaX > 0` on the leaf box. -/
theorem dxp_7892 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨170, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨170, by decide⟩ i)
      (CT755Cell45.leafHi ⟨170, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨170, by decide⟩ i)
      (CT755Cell45.leafHi ⟨170, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7893 (main, cell 45 pos 171): `deltaX > 0` on the leaf box. -/
theorem dxp_7893 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨171, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨171, by decide⟩ i)
      (CT755Cell45.leafHi ⟨171, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨171, by decide⟩ i)
      (CT755Cell45.leafHi ⟨171, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7896 (main, cell 45 pos 174): `deltaX > 0` on the leaf box. -/
theorem dxp_7896 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨174, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨174, by decide⟩ i)
      (CT755Cell45.leafHi ⟨174, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨174, by decide⟩ i)
      (CT755Cell45.leafHi ⟨174, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7897 (main, cell 45 pos 175): `deltaX > 0` on the leaf box. -/
theorem dxp_7897 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨175, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨175, by decide⟩ i)
      (CT755Cell45.leafHi ⟨175, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨175, by decide⟩ i)
      (CT755Cell45.leafHi ⟨175, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7898 (main, cell 45 pos 176): `deltaX > 0` on the leaf box. -/
theorem dxp_7898 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨176, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨176, by decide⟩ i)
      (CT755Cell45.leafHi ⟨176, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨176, by decide⟩ i)
      (CT755Cell45.leafHi ⟨176, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7899 (main, cell 45 pos 177): `deltaX > 0` on the leaf box. -/
theorem dxp_7899 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨177, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨177, by decide⟩ i)
      (CT755Cell45.leafHi ⟨177, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨177, by decide⟩ i)
      (CT755Cell45.leafHi ⟨177, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7900 (main, cell 45 pos 178): `deltaX > 0` on the leaf box. -/
theorem dxp_7900 (x : Fin 6 → ℝ)
    (hx : (CT755Cell45.leafB ⟨178, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell45.leafLo ⟨178, by decide⟩ i)
      (CT755Cell45.leafHi ⟨178, by decide⟩ i))
    (fun i => halfQ (CT755Cell45.leafLo ⟨178, by decide⟩ i)
      (CT755Cell45.leafHi ⟨178, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- The cell leaves as one dispatch. -/
theorem all_leaves (j : Fin 180) : ∀ x : Fin 6 → ℝ,
    (CT755Cell45.leafB j).mem x → SB755.P x := by
  intro x hx
  fin_cases j
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L7722.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L7723.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨2, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨2, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B7.L7724.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨3, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨3, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B7.L7725.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨4, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨4, by decide⟩ i)
        (hx i).1)
      (dxp_7726 x hx)
      (P2LmainB169.L7726.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L7727.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L7728.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨7, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨7, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B7.L7729.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨8, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨8, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B7.L7730.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨9, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨9, by decide⟩ i)
        (hx i).1)
      (dxp_7731 x hx)
      (P2LmainB169.L7731.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L7732.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L7733.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨12, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨12, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B7.L7734.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨13, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨13, by decide⟩ i)
        (hx i).1)
      (dxp_7735 x hx)
      (P2LmainB169.L7735.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L7736.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L7737.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨16, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨16, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B7.L7738.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨17, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨17, by decide⟩ i)
        (hx i).1)
      (dxp_7739 x hx)
      (P2LmainB169.L7739.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L7740.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L7741.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨20, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨20, by decide⟩ i)
        (hx i).1)
      (dxp_7742 x hx)
      (P2LmainB169.L7742.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨21, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨21, by decide⟩ i)
        (hx i).1)
      (dxp_7743 x hx)
      (P2LmainB169.L7743.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L7744.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L7745.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨24, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨24, by decide⟩ i)
        (hx i).1)
      (dxp_7746 x hx)
      (P2LmainB169.L7746.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨25, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨25, by decide⟩ i)
        (hx i).1)
      (dxp_7747 x hx)
      (P2LmainB169.L7747.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L7748.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L7749.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨28, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨28, by decide⟩ i)
        (hx i).1)
      (dxp_7750 x hx)
      (P2LmainB169.L7750.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L7751.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨30, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨30, by decide⟩ i)
        (hx i).1)
      (dxp_7752 x hx)
      (P2LmainB169.L7752.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L7753.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨32, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨32, by decide⟩ i)
        (hx i).1)
      (dxp_7754 x hx)
      (P2LmainB169.L7754.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨33, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨33, by decide⟩ i)
        (hx i).1)
      (dxp_7755 x hx)
      (P2LmainB169.L7755.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L7756.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L7757.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨36, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨36, by decide⟩ i)
        (hx i).1)
      (dxp_7758 x hx)
      (P2LmainB169.L7758.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨37, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨37, by decide⟩ i)
        (hx i).1)
      (dxp_7759 x hx)
      (P2LmainB169.L7759.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L7760.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨39, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨39, by decide⟩ i)
        (hx i).1)
      (dxp_7761 x hx)
      (P2LmainB169.L7761.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L7762.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨41, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨41, by decide⟩ i)
        (hx i).1)
      (dxp_7763 x hx)
      (P2LmainB169.L7763.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨42, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨42, by decide⟩ i)
        (hx i).1)
      (dxp_7764 x hx)
      (P2LmainB169.L7764.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨43, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨43, by decide⟩ i)
        (hx i).1)
      (dxp_7765 x hx)
      (P2LmainB170.L7765.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨44, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨44, by decide⟩ i)
        (hx i).1)
      (dxp_7766 x hx)
      (P2LmainB170.L7766.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L7767.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L7768.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L7769.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨48, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨48, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B7.L7770.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨49, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨49, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B7.L7771.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨50, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨50, by decide⟩ i)
        (hx i).1)
      (dxp_7772 x hx)
      (P2LmainB170.L7772.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L7773.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L7774.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨53, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨53, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B7.L7775.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨54, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨54, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B7.L7776.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨55, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨55, by decide⟩ i)
        (hx i).1)
      (dxp_7777 x hx)
      (P2LmainB170.L7777.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L7778.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B5.L7779.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨58, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨58, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B7.L7780.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨59, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨59, by decide⟩ i)
        (hx i).1)
      (dxp_7781 x hx)
      (P2LmainB170.L7781.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B5.L7782.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B5.L7783.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨62, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨62, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B7.L7784.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨63, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨63, by decide⟩ i)
        (hx i).1)
      (dxp_7785 x hx)
      (P2LmainB170.L7785.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B5.L7786.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B5.L7787.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨66, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨66, by decide⟩ i)
        (hx i).1)
      (dxp_7788 x hx)
      (P2LmainB170.L7788.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨67, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨67, by decide⟩ i)
        (hx i).1)
      (dxp_7789 x hx)
      (P2LmainB170.L7789.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B5.L7790.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B5.L7791.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨70, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨70, by decide⟩ i)
        (hx i).1)
      (dxp_7792 x hx)
      (P2LmainB170.L7792.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨71, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨71, by decide⟩ i)
        (hx i).1)
      (dxp_7793 x hx)
      (P2LmainB170.L7793.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨72, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨72, by decide⟩ i)
        (hx i).1)
      (dxp_7794 x hx)
      (P2LmainB170.L7794.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B5.L7795.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B5.L7796.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨75, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨75, by decide⟩ i)
        (hx i).1)
      (dxp_7797 x hx)
      (P2LmainB170.L7797.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B5.L7798.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B5.L7799.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨78, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨78, by decide⟩ i)
        (hx i).1)
      (dxp_7800 x hx)
      (P2LmainB170.L7800.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B5.L7801.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B5.L7802.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨81, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨81, by decide⟩ i)
        (hx i).1)
      (dxp_7803 x hx)
      (P2LmainB170.L7803.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨82, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨82, by decide⟩ i)
        (hx i).1)
      (dxp_7804 x hx)
      (P2LmainB170.L7804.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B5.L7805.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B5.L7806.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨85, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨85, by decide⟩ i)
        (hx i).1)
      (dxp_7807 x hx)
      (P2LmainB170.L7807.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨86, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨86, by decide⟩ i)
        (hx i).1)
      (dxp_7808 x hx)
      (P2LmainB170.L7808.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨87, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨87, by decide⟩ i)
        (hx i).1)
      (dxp_7809 x hx)
      (P2LmainB170.L7809.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B5.L7810.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B5.L7811.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨90, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨90, by decide⟩ i)
        (hx i).1)
      (dxp_7812 x hx)
      (P2LmainB170.L7812.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B5.L7813.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B5.L7814.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨93, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨93, by decide⟩ i)
        (hx i).1)
      (dxp_7815 x hx)
      (P2LmainB170.L7815.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B5.L7816.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B5.L7817.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨96, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨96, by decide⟩ i)
        (hx i).1)
      (dxp_7818 x hx)
      (P2LmainB170.L7818.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B5.L7819.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨98, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨98, by decide⟩ i)
        (hx i).1)
      (dxp_7820 x hx)
      (P2LmainB170.L7820.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B5.L7821.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨100, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨100, by decide⟩ i)
        (hx i).1)
      (dxp_7822 x hx)
      (P2LmainB170.L7822.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B5.L7823.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B5.L7824.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B5.L7825.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨104, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨104, by decide⟩ i)
        (hx i).1)
      (dxp_7826 x hx)
      (P2LmainB170.L7826.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B5.L7827.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B5.L7828.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨107, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨107, by decide⟩ i)
        (hx i).1)
      (dxp_7829 x hx)
      (P2LmainB170.L7829.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B5.L7830.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B5.L7831.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨110, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨110, by decide⟩ i)
        (hx i).1)
      (dxp_7832 x hx)
      (P2LmainB171.L7832.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B5.L7833.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨112, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨112, by decide⟩ i)
        (hx i).1)
      (dxp_7834 x hx)
      (P2LmainB171.L7834.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨113, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨113, by decide⟩ i)
        (hx i).1)
      (dxp_7835 x hx)
      (P2LmainB171.L7835.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨114, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨114, by decide⟩ i)
        (hx i).1)
      (dxp_7836 x hx)
      (P2LmainB171.L7836.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨115, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨115, by decide⟩ i)
        (hx i).1)
      (dxp_7837 x hx)
      (P2LmainB171.L7837.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨116, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨116, by decide⟩ i)
        (hx i).1)
      (dxp_7838 x hx)
      (P2LmainB171.L7838.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨117, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨117, by decide⟩ i)
        (hx i).1)
      (dxp_7839 x hx)
      (P2LmainB171.L7839.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨118, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨118, by decide⟩ i)
        (hx i).1)
      (dxp_7840 x hx)
      (P2LmainB171.L7840.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B5.L7841.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B5.L7842.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B5.L7843.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨122, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨122, by decide⟩ i)
        (hx i).1)
      (dxp_7844 x hx)
      (P2LmainB171.L7844.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B5.L7845.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B5.L7846.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨125, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨125, by decide⟩ i)
        (hx i).1)
      (dxp_7847 x hx)
      (P2LmainB171.L7847.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B5.L7848.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B5.L7849.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨128, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨128, by decide⟩ i)
        (hx i).1)
      (dxp_7850 x hx)
      (P2LmainB171.L7850.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B5.L7851.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨130, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨130, by decide⟩ i)
        (hx i).1)
      (dxp_7852 x hx)
      (P2LmainB171.L7852.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨131, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨131, by decide⟩ i)
        (hx i).1)
      (dxp_7853 x hx)
      (P2LmainB171.L7853.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨132, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨132, by decide⟩ i)
        (hx i).1)
      (dxp_7854 x hx)
      (P2LmainB171.L7854.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨133, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨133, by decide⟩ i)
        (hx i).1)
      (dxp_7855 x hx)
      (P2LmainB171.L7855.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨134, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨134, by decide⟩ i)
        (hx i).1)
      (dxp_7856 x hx)
      (P2LmainB171.L7856.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨135, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨135, by decide⟩ i)
        (hx i).1)
      (dxp_7857 x hx)
      (P2LmainB171.L7857.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨136, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨136, by decide⟩ i)
        (hx i).1)
      (dxp_7858 x hx)
      (P2LmainB171.L7858.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B5.L7859.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B5.L7860.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B5.L7861.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨140, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨140, by decide⟩ i)
        (hx i).1)
      (dxp_7862 x hx)
      (P2LmainB171.L7862.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B5.L7863.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨142, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨142, by decide⟩ i)
        (hx i).1)
      (dxp_7864 x hx)
      (P2LmainB171.L7864.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨143, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨143, by decide⟩ i)
        (hx i).1)
      (dxp_7865 x hx)
      (P2LmainB171.L7865.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨144, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨144, by decide⟩ i)
        (hx i).1)
      (dxp_7866 x hx)
      (P2LmainB171.L7866.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨145, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨145, by decide⟩ i)
        (hx i).1)
      (dxp_7867 x hx)
      (P2LmainB171.L7867.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨146, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨146, by decide⟩ i)
        (hx i).1)
      (dxp_7868 x hx)
      (P2LmainB171.L7868.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨147, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨147, by decide⟩ i)
        (hx i).1)
      (dxp_7869 x hx)
      (P2LmainB171.L7869.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨148, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨148, by decide⟩ i)
        (hx i).1)
      (dxp_7870 x hx)
      (P2LmainB172.L7870.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨149, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨149, by decide⟩ i)
        (hx i).1)
      (dxp_7871 x hx)
      (P2LmainB172.L7871.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B5.L7872.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B5.L7873.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B5.L7874.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨153, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨153, by decide⟩ i)
        (hx i).1)
      (dxp_7875 x hx)
      (P2LmainB172.L7875.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B5.L7876.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B5.L7877.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨156, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨156, by decide⟩ i)
        (hx i).1)
      (dxp_7878 x hx)
      (P2LmainB172.L7878.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B5.L7879.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨158, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨158, by decide⟩ i)
        (hx i).1)
      (dxp_7880 x hx)
      (P2LmainB172.L7880.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨159, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨159, by decide⟩ i)
        (hx i).1)
      (dxp_7881 x hx)
      (P2LmainB172.L7881.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨160, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨160, by decide⟩ i)
        (hx i).1)
      (dxp_7882 x hx)
      (P2LmainB172.L7882.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨161, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨161, by decide⟩ i)
        (hx i).1)
      (dxp_7883 x hx)
      (P2LmainB172.L7883.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨162, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨162, by decide⟩ i)
        (hx i).1)
      (dxp_7884 x hx)
      (P2LmainB172.L7884.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨163, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨163, by decide⟩ i)
        (hx i).1)
      (dxp_7885 x hx)
      (P2LmainB172.L7885.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨164, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨164, by decide⟩ i)
        (hx i).1)
      (dxp_7886 x hx)
      (P2LmainB172.L7886.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B5.L7887.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B5.L7888.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨167, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨167, by decide⟩ i)
        (hx i).1)
      (dxp_7889 x hx)
      (P2LmainB172.L7889.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨168, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨168, by decide⟩ i)
        (hx i).1)
      (dxp_7890 x hx)
      (P2LmainB172.L7890.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨169, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨169, by decide⟩ i)
        (hx i).1)
      (dxp_7891 x hx)
      (P2LmainB172.L7891.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨170, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨170, by decide⟩ i)
        (hx i).1)
      (dxp_7892 x hx)
      (P2LmainB172.L7892.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨171, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨171, by decide⟩ i)
        (hx i).1)
      (dxp_7893 x hx)
      (P2LmainB172.L7893.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B5.L7894.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B5.L7895.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨174, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨174, by decide⟩ i)
        (hx i).1)
      (dxp_7896 x hx)
      (P2LmainB172.L7896.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨175, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨175, by decide⟩ i)
        (hx i).1)
      (dxp_7897 x hx)
      (P2LmainB172.L7897.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨176, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨176, by decide⟩ i)
        (hx i).1)
      (dxp_7898 x hx)
      (P2LmainB172.L7898.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨177, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨177, by decide⟩ i)
        (hx i).1)
      (dxp_7899 x hx)
      (P2LmainB172.L7899.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell45.leafLo ⟨178, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨178, by decide⟩ i)
        (hx i).1)
      (dxp_7900 x hx)
      (P2LmainB172.L7900.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B5.L7901.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)

/-- **Cell cover**: the whole cell box satisfies the cover predicate. -/
theorem cell_cover (x : Fin 6 → ℝ) (hx : (SB755.cellBox 45).mem x) :
    SB755.P x :=
  CT755Cell45.coverTree_covers (fun j => all_leaves j) x hx

end

#print axioms cell_cover

end RT755Cell45
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
