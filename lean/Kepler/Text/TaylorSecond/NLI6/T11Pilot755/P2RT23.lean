/-
P2RT23 — lane `t11-222-land-w1` (2026-12-06).

Cell 23: 71 leaves (main:68, c126:1, s45:1, s56:1).
Per-leaf disjunct dispatch + the cell cover through `CT755Cell23.coverTree`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.DeltaXTaylor
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Disj
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc126B3
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB77
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB78
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB79
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Ls45B1
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Ls56B2

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot755
namespace RT755Cell23

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero toQ_lt toQ_dZero)

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section

/-- Every cell leaf box has a strictly positive lower corner. -/
theorem leafLo_pos (j : Fin 71) (i : Fin 6) :
    (0 : ℚ) < ((CT755Cell23.leafLo j i).toQ) := by
  have h : (dZero.lt (CT755Cell23.leafLo j i)) = true := by
    revert j i
    decide +kernel
  have h2 := (toQ_lt dZero (CT755Cell23.leafLo j i)).mp h
  rwa [toQ_dZero] at h2

/-- Leaf 4005 (main, cell 23 pos 0): `deltaX > 0` on the leaf box. -/
theorem dxp_4005 (x : Fin 6 → ℝ)
    (hx : (CT755Cell23.leafB ⟨0, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell23.leafLo ⟨0, by decide⟩ i)
      (CT755Cell23.leafHi ⟨0, by decide⟩ i))
    (fun i => halfQ (CT755Cell23.leafLo ⟨0, by decide⟩ i)
      (CT755Cell23.leafHi ⟨0, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4006 (main, cell 23 pos 1): `deltaX > 0` on the leaf box. -/
theorem dxp_4006 (x : Fin 6 → ℝ)
    (hx : (CT755Cell23.leafB ⟨1, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell23.leafLo ⟨1, by decide⟩ i)
      (CT755Cell23.leafHi ⟨1, by decide⟩ i))
    (fun i => halfQ (CT755Cell23.leafLo ⟨1, by decide⟩ i)
      (CT755Cell23.leafHi ⟨1, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4007 (main, cell 23 pos 2): `deltaX > 0` on the leaf box. -/
theorem dxp_4007 (x : Fin 6 → ℝ)
    (hx : (CT755Cell23.leafB ⟨2, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell23.leafLo ⟨2, by decide⟩ i)
      (CT755Cell23.leafHi ⟨2, by decide⟩ i))
    (fun i => halfQ (CT755Cell23.leafLo ⟨2, by decide⟩ i)
      (CT755Cell23.leafHi ⟨2, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4008 (main, cell 23 pos 3): `deltaX > 0` on the leaf box. -/
theorem dxp_4008 (x : Fin 6 → ℝ)
    (hx : (CT755Cell23.leafB ⟨3, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell23.leafLo ⟨3, by decide⟩ i)
      (CT755Cell23.leafHi ⟨3, by decide⟩ i))
    (fun i => halfQ (CT755Cell23.leafLo ⟨3, by decide⟩ i)
      (CT755Cell23.leafHi ⟨3, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4009 (main, cell 23 pos 4): `deltaX > 0` on the leaf box. -/
theorem dxp_4009 (x : Fin 6 → ℝ)
    (hx : (CT755Cell23.leafB ⟨4, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell23.leafLo ⟨4, by decide⟩ i)
      (CT755Cell23.leafHi ⟨4, by decide⟩ i))
    (fun i => halfQ (CT755Cell23.leafLo ⟨4, by decide⟩ i)
      (CT755Cell23.leafHi ⟨4, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4010 (main, cell 23 pos 5): `deltaX > 0` on the leaf box. -/
theorem dxp_4010 (x : Fin 6 → ℝ)
    (hx : (CT755Cell23.leafB ⟨5, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell23.leafLo ⟨5, by decide⟩ i)
      (CT755Cell23.leafHi ⟨5, by decide⟩ i))
    (fun i => halfQ (CT755Cell23.leafLo ⟨5, by decide⟩ i)
      (CT755Cell23.leafHi ⟨5, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4011 (main, cell 23 pos 6): `deltaX > 0` on the leaf box. -/
theorem dxp_4011 (x : Fin 6 → ℝ)
    (hx : (CT755Cell23.leafB ⟨6, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell23.leafLo ⟨6, by decide⟩ i)
      (CT755Cell23.leafHi ⟨6, by decide⟩ i))
    (fun i => halfQ (CT755Cell23.leafLo ⟨6, by decide⟩ i)
      (CT755Cell23.leafHi ⟨6, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4012 (main, cell 23 pos 7): `deltaX > 0` on the leaf box. -/
theorem dxp_4012 (x : Fin 6 → ℝ)
    (hx : (CT755Cell23.leafB ⟨7, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell23.leafLo ⟨7, by decide⟩ i)
      (CT755Cell23.leafHi ⟨7, by decide⟩ i))
    (fun i => halfQ (CT755Cell23.leafLo ⟨7, by decide⟩ i)
      (CT755Cell23.leafHi ⟨7, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4013 (main, cell 23 pos 8): `deltaX > 0` on the leaf box. -/
theorem dxp_4013 (x : Fin 6 → ℝ)
    (hx : (CT755Cell23.leafB ⟨8, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell23.leafLo ⟨8, by decide⟩ i)
      (CT755Cell23.leafHi ⟨8, by decide⟩ i))
    (fun i => halfQ (CT755Cell23.leafLo ⟨8, by decide⟩ i)
      (CT755Cell23.leafHi ⟨8, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4014 (main, cell 23 pos 9): `deltaX > 0` on the leaf box. -/
theorem dxp_4014 (x : Fin 6 → ℝ)
    (hx : (CT755Cell23.leafB ⟨9, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell23.leafLo ⟨9, by decide⟩ i)
      (CT755Cell23.leafHi ⟨9, by decide⟩ i))
    (fun i => halfQ (CT755Cell23.leafLo ⟨9, by decide⟩ i)
      (CT755Cell23.leafHi ⟨9, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4015 (main, cell 23 pos 10): `deltaX > 0` on the leaf box. -/
theorem dxp_4015 (x : Fin 6 → ℝ)
    (hx : (CT755Cell23.leafB ⟨10, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell23.leafLo ⟨10, by decide⟩ i)
      (CT755Cell23.leafHi ⟨10, by decide⟩ i))
    (fun i => halfQ (CT755Cell23.leafLo ⟨10, by decide⟩ i)
      (CT755Cell23.leafHi ⟨10, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4016 (main, cell 23 pos 11): `deltaX > 0` on the leaf box. -/
theorem dxp_4016 (x : Fin 6 → ℝ)
    (hx : (CT755Cell23.leafB ⟨11, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell23.leafLo ⟨11, by decide⟩ i)
      (CT755Cell23.leafHi ⟨11, by decide⟩ i))
    (fun i => halfQ (CT755Cell23.leafLo ⟨11, by decide⟩ i)
      (CT755Cell23.leafHi ⟨11, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4017 (main, cell 23 pos 12): `deltaX > 0` on the leaf box. -/
theorem dxp_4017 (x : Fin 6 → ℝ)
    (hx : (CT755Cell23.leafB ⟨12, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell23.leafLo ⟨12, by decide⟩ i)
      (CT755Cell23.leafHi ⟨12, by decide⟩ i))
    (fun i => halfQ (CT755Cell23.leafLo ⟨12, by decide⟩ i)
      (CT755Cell23.leafHi ⟨12, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4018 (main, cell 23 pos 13): `deltaX > 0` on the leaf box. -/
theorem dxp_4018 (x : Fin 6 → ℝ)
    (hx : (CT755Cell23.leafB ⟨13, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell23.leafLo ⟨13, by decide⟩ i)
      (CT755Cell23.leafHi ⟨13, by decide⟩ i))
    (fun i => halfQ (CT755Cell23.leafLo ⟨13, by decide⟩ i)
      (CT755Cell23.leafHi ⟨13, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4019 (main, cell 23 pos 14): `deltaX > 0` on the leaf box. -/
theorem dxp_4019 (x : Fin 6 → ℝ)
    (hx : (CT755Cell23.leafB ⟨14, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell23.leafLo ⟨14, by decide⟩ i)
      (CT755Cell23.leafHi ⟨14, by decide⟩ i))
    (fun i => halfQ (CT755Cell23.leafLo ⟨14, by decide⟩ i)
      (CT755Cell23.leafHi ⟨14, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4020 (main, cell 23 pos 15): `deltaX > 0` on the leaf box. -/
theorem dxp_4020 (x : Fin 6 → ℝ)
    (hx : (CT755Cell23.leafB ⟨15, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell23.leafLo ⟨15, by decide⟩ i)
      (CT755Cell23.leafHi ⟨15, by decide⟩ i))
    (fun i => halfQ (CT755Cell23.leafLo ⟨15, by decide⟩ i)
      (CT755Cell23.leafHi ⟨15, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4021 (main, cell 23 pos 16): `deltaX > 0` on the leaf box. -/
theorem dxp_4021 (x : Fin 6 → ℝ)
    (hx : (CT755Cell23.leafB ⟨16, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell23.leafLo ⟨16, by decide⟩ i)
      (CT755Cell23.leafHi ⟨16, by decide⟩ i))
    (fun i => halfQ (CT755Cell23.leafLo ⟨16, by decide⟩ i)
      (CT755Cell23.leafHi ⟨16, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4022 (main, cell 23 pos 17): `deltaX > 0` on the leaf box. -/
theorem dxp_4022 (x : Fin 6 → ℝ)
    (hx : (CT755Cell23.leafB ⟨17, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell23.leafLo ⟨17, by decide⟩ i)
      (CT755Cell23.leafHi ⟨17, by decide⟩ i))
    (fun i => halfQ (CT755Cell23.leafLo ⟨17, by decide⟩ i)
      (CT755Cell23.leafHi ⟨17, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4023 (main, cell 23 pos 18): `deltaX > 0` on the leaf box. -/
theorem dxp_4023 (x : Fin 6 → ℝ)
    (hx : (CT755Cell23.leafB ⟨18, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell23.leafLo ⟨18, by decide⟩ i)
      (CT755Cell23.leafHi ⟨18, by decide⟩ i))
    (fun i => halfQ (CT755Cell23.leafLo ⟨18, by decide⟩ i)
      (CT755Cell23.leafHi ⟨18, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4024 (main, cell 23 pos 19): `deltaX > 0` on the leaf box. -/
theorem dxp_4024 (x : Fin 6 → ℝ)
    (hx : (CT755Cell23.leafB ⟨19, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell23.leafLo ⟨19, by decide⟩ i)
      (CT755Cell23.leafHi ⟨19, by decide⟩ i))
    (fun i => halfQ (CT755Cell23.leafLo ⟨19, by decide⟩ i)
      (CT755Cell23.leafHi ⟨19, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4025 (main, cell 23 pos 20): `deltaX > 0` on the leaf box. -/
theorem dxp_4025 (x : Fin 6 → ℝ)
    (hx : (CT755Cell23.leafB ⟨20, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell23.leafLo ⟨20, by decide⟩ i)
      (CT755Cell23.leafHi ⟨20, by decide⟩ i))
    (fun i => halfQ (CT755Cell23.leafLo ⟨20, by decide⟩ i)
      (CT755Cell23.leafHi ⟨20, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4026 (main, cell 23 pos 21): `deltaX > 0` on the leaf box. -/
theorem dxp_4026 (x : Fin 6 → ℝ)
    (hx : (CT755Cell23.leafB ⟨21, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell23.leafLo ⟨21, by decide⟩ i)
      (CT755Cell23.leafHi ⟨21, by decide⟩ i))
    (fun i => halfQ (CT755Cell23.leafLo ⟨21, by decide⟩ i)
      (CT755Cell23.leafHi ⟨21, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4027 (main, cell 23 pos 22): `deltaX > 0` on the leaf box. -/
theorem dxp_4027 (x : Fin 6 → ℝ)
    (hx : (CT755Cell23.leafB ⟨22, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell23.leafLo ⟨22, by decide⟩ i)
      (CT755Cell23.leafHi ⟨22, by decide⟩ i))
    (fun i => halfQ (CT755Cell23.leafLo ⟨22, by decide⟩ i)
      (CT755Cell23.leafHi ⟨22, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4028 (main, cell 23 pos 23): `deltaX > 0` on the leaf box. -/
theorem dxp_4028 (x : Fin 6 → ℝ)
    (hx : (CT755Cell23.leafB ⟨23, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell23.leafLo ⟨23, by decide⟩ i)
      (CT755Cell23.leafHi ⟨23, by decide⟩ i))
    (fun i => halfQ (CT755Cell23.leafLo ⟨23, by decide⟩ i)
      (CT755Cell23.leafHi ⟨23, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4029 (main, cell 23 pos 24): `deltaX > 0` on the leaf box. -/
theorem dxp_4029 (x : Fin 6 → ℝ)
    (hx : (CT755Cell23.leafB ⟨24, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell23.leafLo ⟨24, by decide⟩ i)
      (CT755Cell23.leafHi ⟨24, by decide⟩ i))
    (fun i => halfQ (CT755Cell23.leafLo ⟨24, by decide⟩ i)
      (CT755Cell23.leafHi ⟨24, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4030 (main, cell 23 pos 25): `deltaX > 0` on the leaf box. -/
theorem dxp_4030 (x : Fin 6 → ℝ)
    (hx : (CT755Cell23.leafB ⟨25, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell23.leafLo ⟨25, by decide⟩ i)
      (CT755Cell23.leafHi ⟨25, by decide⟩ i))
    (fun i => halfQ (CT755Cell23.leafLo ⟨25, by decide⟩ i)
      (CT755Cell23.leafHi ⟨25, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4031 (main, cell 23 pos 26): `deltaX > 0` on the leaf box. -/
theorem dxp_4031 (x : Fin 6 → ℝ)
    (hx : (CT755Cell23.leafB ⟨26, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell23.leafLo ⟨26, by decide⟩ i)
      (CT755Cell23.leafHi ⟨26, by decide⟩ i))
    (fun i => halfQ (CT755Cell23.leafLo ⟨26, by decide⟩ i)
      (CT755Cell23.leafHi ⟨26, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4032 (main, cell 23 pos 27): `deltaX > 0` on the leaf box. -/
theorem dxp_4032 (x : Fin 6 → ℝ)
    (hx : (CT755Cell23.leafB ⟨27, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell23.leafLo ⟨27, by decide⟩ i)
      (CT755Cell23.leafHi ⟨27, by decide⟩ i))
    (fun i => halfQ (CT755Cell23.leafLo ⟨27, by decide⟩ i)
      (CT755Cell23.leafHi ⟨27, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4033 (main, cell 23 pos 28): `deltaX > 0` on the leaf box. -/
theorem dxp_4033 (x : Fin 6 → ℝ)
    (hx : (CT755Cell23.leafB ⟨28, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell23.leafLo ⟨28, by decide⟩ i)
      (CT755Cell23.leafHi ⟨28, by decide⟩ i))
    (fun i => halfQ (CT755Cell23.leafLo ⟨28, by decide⟩ i)
      (CT755Cell23.leafHi ⟨28, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4034 (main, cell 23 pos 29): `deltaX > 0` on the leaf box. -/
theorem dxp_4034 (x : Fin 6 → ℝ)
    (hx : (CT755Cell23.leafB ⟨29, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell23.leafLo ⟨29, by decide⟩ i)
      (CT755Cell23.leafHi ⟨29, by decide⟩ i))
    (fun i => halfQ (CT755Cell23.leafLo ⟨29, by decide⟩ i)
      (CT755Cell23.leafHi ⟨29, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4035 (main, cell 23 pos 30): `deltaX > 0` on the leaf box. -/
theorem dxp_4035 (x : Fin 6 → ℝ)
    (hx : (CT755Cell23.leafB ⟨30, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell23.leafLo ⟨30, by decide⟩ i)
      (CT755Cell23.leafHi ⟨30, by decide⟩ i))
    (fun i => halfQ (CT755Cell23.leafLo ⟨30, by decide⟩ i)
      (CT755Cell23.leafHi ⟨30, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4036 (main, cell 23 pos 31): `deltaX > 0` on the leaf box. -/
theorem dxp_4036 (x : Fin 6 → ℝ)
    (hx : (CT755Cell23.leafB ⟨31, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell23.leafLo ⟨31, by decide⟩ i)
      (CT755Cell23.leafHi ⟨31, by decide⟩ i))
    (fun i => halfQ (CT755Cell23.leafLo ⟨31, by decide⟩ i)
      (CT755Cell23.leafHi ⟨31, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4037 (main, cell 23 pos 32): `deltaX > 0` on the leaf box. -/
theorem dxp_4037 (x : Fin 6 → ℝ)
    (hx : (CT755Cell23.leafB ⟨32, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell23.leafLo ⟨32, by decide⟩ i)
      (CT755Cell23.leafHi ⟨32, by decide⟩ i))
    (fun i => halfQ (CT755Cell23.leafLo ⟨32, by decide⟩ i)
      (CT755Cell23.leafHi ⟨32, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4038 (main, cell 23 pos 33): `deltaX > 0` on the leaf box. -/
theorem dxp_4038 (x : Fin 6 → ℝ)
    (hx : (CT755Cell23.leafB ⟨33, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell23.leafLo ⟨33, by decide⟩ i)
      (CT755Cell23.leafHi ⟨33, by decide⟩ i))
    (fun i => halfQ (CT755Cell23.leafLo ⟨33, by decide⟩ i)
      (CT755Cell23.leafHi ⟨33, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4039 (main, cell 23 pos 34): `deltaX > 0` on the leaf box. -/
theorem dxp_4039 (x : Fin 6 → ℝ)
    (hx : (CT755Cell23.leafB ⟨34, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell23.leafLo ⟨34, by decide⟩ i)
      (CT755Cell23.leafHi ⟨34, by decide⟩ i))
    (fun i => halfQ (CT755Cell23.leafLo ⟨34, by decide⟩ i)
      (CT755Cell23.leafHi ⟨34, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4040 (main, cell 23 pos 35): `deltaX > 0` on the leaf box. -/
theorem dxp_4040 (x : Fin 6 → ℝ)
    (hx : (CT755Cell23.leafB ⟨35, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell23.leafLo ⟨35, by decide⟩ i)
      (CT755Cell23.leafHi ⟨35, by decide⟩ i))
    (fun i => halfQ (CT755Cell23.leafLo ⟨35, by decide⟩ i)
      (CT755Cell23.leafHi ⟨35, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4041 (main, cell 23 pos 36): `deltaX > 0` on the leaf box. -/
theorem dxp_4041 (x : Fin 6 → ℝ)
    (hx : (CT755Cell23.leafB ⟨36, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell23.leafLo ⟨36, by decide⟩ i)
      (CT755Cell23.leafHi ⟨36, by decide⟩ i))
    (fun i => halfQ (CT755Cell23.leafLo ⟨36, by decide⟩ i)
      (CT755Cell23.leafHi ⟨36, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4042 (main, cell 23 pos 37): `deltaX > 0` on the leaf box. -/
theorem dxp_4042 (x : Fin 6 → ℝ)
    (hx : (CT755Cell23.leafB ⟨37, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell23.leafLo ⟨37, by decide⟩ i)
      (CT755Cell23.leafHi ⟨37, by decide⟩ i))
    (fun i => halfQ (CT755Cell23.leafLo ⟨37, by decide⟩ i)
      (CT755Cell23.leafHi ⟨37, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4043 (main, cell 23 pos 38): `deltaX > 0` on the leaf box. -/
theorem dxp_4043 (x : Fin 6 → ℝ)
    (hx : (CT755Cell23.leafB ⟨38, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell23.leafLo ⟨38, by decide⟩ i)
      (CT755Cell23.leafHi ⟨38, by decide⟩ i))
    (fun i => halfQ (CT755Cell23.leafLo ⟨38, by decide⟩ i)
      (CT755Cell23.leafHi ⟨38, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4044 (main, cell 23 pos 39): `deltaX > 0` on the leaf box. -/
theorem dxp_4044 (x : Fin 6 → ℝ)
    (hx : (CT755Cell23.leafB ⟨39, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell23.leafLo ⟨39, by decide⟩ i)
      (CT755Cell23.leafHi ⟨39, by decide⟩ i))
    (fun i => halfQ (CT755Cell23.leafLo ⟨39, by decide⟩ i)
      (CT755Cell23.leafHi ⟨39, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4045 (main, cell 23 pos 40): `deltaX > 0` on the leaf box. -/
theorem dxp_4045 (x : Fin 6 → ℝ)
    (hx : (CT755Cell23.leafB ⟨40, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell23.leafLo ⟨40, by decide⟩ i)
      (CT755Cell23.leafHi ⟨40, by decide⟩ i))
    (fun i => halfQ (CT755Cell23.leafLo ⟨40, by decide⟩ i)
      (CT755Cell23.leafHi ⟨40, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4047 (main, cell 23 pos 42): `deltaX > 0` on the leaf box. -/
theorem dxp_4047 (x : Fin 6 → ℝ)
    (hx : (CT755Cell23.leafB ⟨42, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell23.leafLo ⟨42, by decide⟩ i)
      (CT755Cell23.leafHi ⟨42, by decide⟩ i))
    (fun i => halfQ (CT755Cell23.leafLo ⟨42, by decide⟩ i)
      (CT755Cell23.leafHi ⟨42, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4048 (main, cell 23 pos 43): `deltaX > 0` on the leaf box. -/
theorem dxp_4048 (x : Fin 6 → ℝ)
    (hx : (CT755Cell23.leafB ⟨43, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell23.leafLo ⟨43, by decide⟩ i)
      (CT755Cell23.leafHi ⟨43, by decide⟩ i))
    (fun i => halfQ (CT755Cell23.leafLo ⟨43, by decide⟩ i)
      (CT755Cell23.leafHi ⟨43, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4049 (main, cell 23 pos 44): `deltaX > 0` on the leaf box. -/
theorem dxp_4049 (x : Fin 6 → ℝ)
    (hx : (CT755Cell23.leafB ⟨44, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell23.leafLo ⟨44, by decide⟩ i)
      (CT755Cell23.leafHi ⟨44, by decide⟩ i))
    (fun i => halfQ (CT755Cell23.leafLo ⟨44, by decide⟩ i)
      (CT755Cell23.leafHi ⟨44, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4050 (main, cell 23 pos 45): `deltaX > 0` on the leaf box. -/
theorem dxp_4050 (x : Fin 6 → ℝ)
    (hx : (CT755Cell23.leafB ⟨45, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell23.leafLo ⟨45, by decide⟩ i)
      (CT755Cell23.leafHi ⟨45, by decide⟩ i))
    (fun i => halfQ (CT755Cell23.leafLo ⟨45, by decide⟩ i)
      (CT755Cell23.leafHi ⟨45, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4051 (main, cell 23 pos 46): `deltaX > 0` on the leaf box. -/
theorem dxp_4051 (x : Fin 6 → ℝ)
    (hx : (CT755Cell23.leafB ⟨46, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell23.leafLo ⟨46, by decide⟩ i)
      (CT755Cell23.leafHi ⟨46, by decide⟩ i))
    (fun i => halfQ (CT755Cell23.leafLo ⟨46, by decide⟩ i)
      (CT755Cell23.leafHi ⟨46, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4052 (main, cell 23 pos 47): `deltaX > 0` on the leaf box. -/
theorem dxp_4052 (x : Fin 6 → ℝ)
    (hx : (CT755Cell23.leafB ⟨47, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell23.leafLo ⟨47, by decide⟩ i)
      (CT755Cell23.leafHi ⟨47, by decide⟩ i))
    (fun i => halfQ (CT755Cell23.leafLo ⟨47, by decide⟩ i)
      (CT755Cell23.leafHi ⟨47, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4053 (main, cell 23 pos 48): `deltaX > 0` on the leaf box. -/
theorem dxp_4053 (x : Fin 6 → ℝ)
    (hx : (CT755Cell23.leafB ⟨48, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell23.leafLo ⟨48, by decide⟩ i)
      (CT755Cell23.leafHi ⟨48, by decide⟩ i))
    (fun i => halfQ (CT755Cell23.leafLo ⟨48, by decide⟩ i)
      (CT755Cell23.leafHi ⟨48, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4054 (main, cell 23 pos 49): `deltaX > 0` on the leaf box. -/
theorem dxp_4054 (x : Fin 6 → ℝ)
    (hx : (CT755Cell23.leafB ⟨49, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell23.leafLo ⟨49, by decide⟩ i)
      (CT755Cell23.leafHi ⟨49, by decide⟩ i))
    (fun i => halfQ (CT755Cell23.leafLo ⟨49, by decide⟩ i)
      (CT755Cell23.leafHi ⟨49, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4056 (main, cell 23 pos 51): `deltaX > 0` on the leaf box. -/
theorem dxp_4056 (x : Fin 6 → ℝ)
    (hx : (CT755Cell23.leafB ⟨51, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell23.leafLo ⟨51, by decide⟩ i)
      (CT755Cell23.leafHi ⟨51, by decide⟩ i))
    (fun i => halfQ (CT755Cell23.leafLo ⟨51, by decide⟩ i)
      (CT755Cell23.leafHi ⟨51, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4057 (main, cell 23 pos 52): `deltaX > 0` on the leaf box. -/
theorem dxp_4057 (x : Fin 6 → ℝ)
    (hx : (CT755Cell23.leafB ⟨52, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell23.leafLo ⟨52, by decide⟩ i)
      (CT755Cell23.leafHi ⟨52, by decide⟩ i))
    (fun i => halfQ (CT755Cell23.leafLo ⟨52, by decide⟩ i)
      (CT755Cell23.leafHi ⟨52, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4058 (main, cell 23 pos 53): `deltaX > 0` on the leaf box. -/
theorem dxp_4058 (x : Fin 6 → ℝ)
    (hx : (CT755Cell23.leafB ⟨53, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell23.leafLo ⟨53, by decide⟩ i)
      (CT755Cell23.leafHi ⟨53, by decide⟩ i))
    (fun i => halfQ (CT755Cell23.leafLo ⟨53, by decide⟩ i)
      (CT755Cell23.leafHi ⟨53, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4059 (main, cell 23 pos 54): `deltaX > 0` on the leaf box. -/
theorem dxp_4059 (x : Fin 6 → ℝ)
    (hx : (CT755Cell23.leafB ⟨54, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell23.leafLo ⟨54, by decide⟩ i)
      (CT755Cell23.leafHi ⟨54, by decide⟩ i))
    (fun i => halfQ (CT755Cell23.leafLo ⟨54, by decide⟩ i)
      (CT755Cell23.leafHi ⟨54, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4060 (main, cell 23 pos 55): `deltaX > 0` on the leaf box. -/
theorem dxp_4060 (x : Fin 6 → ℝ)
    (hx : (CT755Cell23.leafB ⟨55, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell23.leafLo ⟨55, by decide⟩ i)
      (CT755Cell23.leafHi ⟨55, by decide⟩ i))
    (fun i => halfQ (CT755Cell23.leafLo ⟨55, by decide⟩ i)
      (CT755Cell23.leafHi ⟨55, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4061 (main, cell 23 pos 56): `deltaX > 0` on the leaf box. -/
theorem dxp_4061 (x : Fin 6 → ℝ)
    (hx : (CT755Cell23.leafB ⟨56, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell23.leafLo ⟨56, by decide⟩ i)
      (CT755Cell23.leafHi ⟨56, by decide⟩ i))
    (fun i => halfQ (CT755Cell23.leafLo ⟨56, by decide⟩ i)
      (CT755Cell23.leafHi ⟨56, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4062 (main, cell 23 pos 57): `deltaX > 0` on the leaf box. -/
theorem dxp_4062 (x : Fin 6 → ℝ)
    (hx : (CT755Cell23.leafB ⟨57, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell23.leafLo ⟨57, by decide⟩ i)
      (CT755Cell23.leafHi ⟨57, by decide⟩ i))
    (fun i => halfQ (CT755Cell23.leafLo ⟨57, by decide⟩ i)
      (CT755Cell23.leafHi ⟨57, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4063 (main, cell 23 pos 58): `deltaX > 0` on the leaf box. -/
theorem dxp_4063 (x : Fin 6 → ℝ)
    (hx : (CT755Cell23.leafB ⟨58, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell23.leafLo ⟨58, by decide⟩ i)
      (CT755Cell23.leafHi ⟨58, by decide⟩ i))
    (fun i => halfQ (CT755Cell23.leafLo ⟨58, by decide⟩ i)
      (CT755Cell23.leafHi ⟨58, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4064 (main, cell 23 pos 59): `deltaX > 0` on the leaf box. -/
theorem dxp_4064 (x : Fin 6 → ℝ)
    (hx : (CT755Cell23.leafB ⟨59, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell23.leafLo ⟨59, by decide⟩ i)
      (CT755Cell23.leafHi ⟨59, by decide⟩ i))
    (fun i => halfQ (CT755Cell23.leafLo ⟨59, by decide⟩ i)
      (CT755Cell23.leafHi ⟨59, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4065 (main, cell 23 pos 60): `deltaX > 0` on the leaf box. -/
theorem dxp_4065 (x : Fin 6 → ℝ)
    (hx : (CT755Cell23.leafB ⟨60, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell23.leafLo ⟨60, by decide⟩ i)
      (CT755Cell23.leafHi ⟨60, by decide⟩ i))
    (fun i => halfQ (CT755Cell23.leafLo ⟨60, by decide⟩ i)
      (CT755Cell23.leafHi ⟨60, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4066 (main, cell 23 pos 61): `deltaX > 0` on the leaf box. -/
theorem dxp_4066 (x : Fin 6 → ℝ)
    (hx : (CT755Cell23.leafB ⟨61, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell23.leafLo ⟨61, by decide⟩ i)
      (CT755Cell23.leafHi ⟨61, by decide⟩ i))
    (fun i => halfQ (CT755Cell23.leafLo ⟨61, by decide⟩ i)
      (CT755Cell23.leafHi ⟨61, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4067 (main, cell 23 pos 62): `deltaX > 0` on the leaf box. -/
theorem dxp_4067 (x : Fin 6 → ℝ)
    (hx : (CT755Cell23.leafB ⟨62, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell23.leafLo ⟨62, by decide⟩ i)
      (CT755Cell23.leafHi ⟨62, by decide⟩ i))
    (fun i => halfQ (CT755Cell23.leafLo ⟨62, by decide⟩ i)
      (CT755Cell23.leafHi ⟨62, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4069 (main, cell 23 pos 64): `deltaX > 0` on the leaf box. -/
theorem dxp_4069 (x : Fin 6 → ℝ)
    (hx : (CT755Cell23.leafB ⟨64, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell23.leafLo ⟨64, by decide⟩ i)
      (CT755Cell23.leafHi ⟨64, by decide⟩ i))
    (fun i => halfQ (CT755Cell23.leafLo ⟨64, by decide⟩ i)
      (CT755Cell23.leafHi ⟨64, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4070 (main, cell 23 pos 65): `deltaX > 0` on the leaf box. -/
theorem dxp_4070 (x : Fin 6 → ℝ)
    (hx : (CT755Cell23.leafB ⟨65, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell23.leafLo ⟨65, by decide⟩ i)
      (CT755Cell23.leafHi ⟨65, by decide⟩ i))
    (fun i => halfQ (CT755Cell23.leafLo ⟨65, by decide⟩ i)
      (CT755Cell23.leafHi ⟨65, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4071 (main, cell 23 pos 66): `deltaX > 0` on the leaf box. -/
theorem dxp_4071 (x : Fin 6 → ℝ)
    (hx : (CT755Cell23.leafB ⟨66, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell23.leafLo ⟨66, by decide⟩ i)
      (CT755Cell23.leafHi ⟨66, by decide⟩ i))
    (fun i => halfQ (CT755Cell23.leafLo ⟨66, by decide⟩ i)
      (CT755Cell23.leafHi ⟨66, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4072 (main, cell 23 pos 67): `deltaX > 0` on the leaf box. -/
theorem dxp_4072 (x : Fin 6 → ℝ)
    (hx : (CT755Cell23.leafB ⟨67, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell23.leafLo ⟨67, by decide⟩ i)
      (CT755Cell23.leafHi ⟨67, by decide⟩ i))
    (fun i => halfQ (CT755Cell23.leafLo ⟨67, by decide⟩ i)
      (CT755Cell23.leafHi ⟨67, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4073 (main, cell 23 pos 68): `deltaX > 0` on the leaf box. -/
theorem dxp_4073 (x : Fin 6 → ℝ)
    (hx : (CT755Cell23.leafB ⟨68, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell23.leafLo ⟨68, by decide⟩ i)
      (CT755Cell23.leafHi ⟨68, by decide⟩ i))
    (fun i => halfQ (CT755Cell23.leafLo ⟨68, by decide⟩ i)
      (CT755Cell23.leafHi ⟨68, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4074 (main, cell 23 pos 69): `deltaX > 0` on the leaf box. -/
theorem dxp_4074 (x : Fin 6 → ℝ)
    (hx : (CT755Cell23.leafB ⟨69, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell23.leafLo ⟨69, by decide⟩ i)
      (CT755Cell23.leafHi ⟨69, by decide⟩ i))
    (fun i => halfQ (CT755Cell23.leafLo ⟨69, by decide⟩ i)
      (CT755Cell23.leafHi ⟨69, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4075 (main, cell 23 pos 70): `deltaX > 0` on the leaf box. -/
theorem dxp_4075 (x : Fin 6 → ℝ)
    (hx : (CT755Cell23.leafB ⟨70, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell23.leafLo ⟨70, by decide⟩ i)
      (CT755Cell23.leafHi ⟨70, by decide⟩ i))
    (fun i => halfQ (CT755Cell23.leafLo ⟨70, by decide⟩ i)
      (CT755Cell23.leafHi ⟨70, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- The cell leaves as one dispatch. -/
theorem all_leaves (j : Fin 71) : ∀ x : Fin 6 → ℝ,
    (CT755Cell23.leafB j).mem x → SB755.P x := by
  intro x hx
  fin_cases j
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell23.leafLo ⟨0, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨0, by decide⟩ i)
        (hx i).1)
      (dxp_4005 x hx)
      (P2LmainB77.L4005.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell23.leafLo ⟨1, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨1, by decide⟩ i)
        (hx i).1)
      (dxp_4006 x hx)
      (P2LmainB77.L4006.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell23.leafLo ⟨2, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨2, by decide⟩ i)
        (hx i).1)
      (dxp_4007 x hx)
      (P2LmainB77.L4007.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell23.leafLo ⟨3, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨3, by decide⟩ i)
        (hx i).1)
      (dxp_4008 x hx)
      (P2LmainB77.L4008.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell23.leafLo ⟨4, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨4, by decide⟩ i)
        (hx i).1)
      (dxp_4009 x hx)
      (P2LmainB77.L4009.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell23.leafLo ⟨5, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨5, by decide⟩ i)
        (hx i).1)
      (dxp_4010 x hx)
      (P2LmainB77.L4010.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell23.leafLo ⟨6, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨6, by decide⟩ i)
        (hx i).1)
      (dxp_4011 x hx)
      (P2LmainB77.L4011.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell23.leafLo ⟨7, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨7, by decide⟩ i)
        (hx i).1)
      (dxp_4012 x hx)
      (P2LmainB77.L4012.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell23.leafLo ⟨8, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨8, by decide⟩ i)
        (hx i).1)
      (dxp_4013 x hx)
      (P2LmainB77.L4013.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell23.leafLo ⟨9, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨9, by decide⟩ i)
        (hx i).1)
      (dxp_4014 x hx)
      (P2LmainB77.L4014.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell23.leafLo ⟨10, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨10, by decide⟩ i)
        (hx i).1)
      (dxp_4015 x hx)
      (P2LmainB77.L4015.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell23.leafLo ⟨11, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨11, by decide⟩ i)
        (hx i).1)
      (dxp_4016 x hx)
      (P2LmainB77.L4016.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell23.leafLo ⟨12, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨12, by decide⟩ i)
        (hx i).1)
      (dxp_4017 x hx)
      (P2LmainB77.L4017.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell23.leafLo ⟨13, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨13, by decide⟩ i)
        (hx i).1)
      (dxp_4018 x hx)
      (P2LmainB77.L4018.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell23.leafLo ⟨14, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨14, by decide⟩ i)
        (hx i).1)
      (dxp_4019 x hx)
      (P2LmainB77.L4019.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell23.leafLo ⟨15, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨15, by decide⟩ i)
        (hx i).1)
      (dxp_4020 x hx)
      (P2LmainB77.L4020.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell23.leafLo ⟨16, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨16, by decide⟩ i)
        (hx i).1)
      (dxp_4021 x hx)
      (P2LmainB77.L4021.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell23.leafLo ⟨17, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨17, by decide⟩ i)
        (hx i).1)
      (dxp_4022 x hx)
      (P2LmainB77.L4022.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell23.leafLo ⟨18, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨18, by decide⟩ i)
        (hx i).1)
      (dxp_4023 x hx)
      (P2LmainB77.L4023.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell23.leafLo ⟨19, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨19, by decide⟩ i)
        (hx i).1)
      (dxp_4024 x hx)
      (P2LmainB78.L4024.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell23.leafLo ⟨20, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨20, by decide⟩ i)
        (hx i).1)
      (dxp_4025 x hx)
      (P2LmainB78.L4025.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell23.leafLo ⟨21, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨21, by decide⟩ i)
        (hx i).1)
      (dxp_4026 x hx)
      (P2LmainB78.L4026.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell23.leafLo ⟨22, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨22, by decide⟩ i)
        (hx i).1)
      (dxp_4027 x hx)
      (P2LmainB78.L4027.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell23.leafLo ⟨23, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨23, by decide⟩ i)
        (hx i).1)
      (dxp_4028 x hx)
      (P2LmainB78.L4028.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell23.leafLo ⟨24, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨24, by decide⟩ i)
        (hx i).1)
      (dxp_4029 x hx)
      (P2LmainB78.L4029.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell23.leafLo ⟨25, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨25, by decide⟩ i)
        (hx i).1)
      (dxp_4030 x hx)
      (P2LmainB78.L4030.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell23.leafLo ⟨26, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨26, by decide⟩ i)
        (hx i).1)
      (dxp_4031 x hx)
      (P2LmainB78.L4031.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell23.leafLo ⟨27, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨27, by decide⟩ i)
        (hx i).1)
      (dxp_4032 x hx)
      (P2LmainB78.L4032.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell23.leafLo ⟨28, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨28, by decide⟩ i)
        (hx i).1)
      (dxp_4033 x hx)
      (P2LmainB78.L4033.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell23.leafLo ⟨29, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨29, by decide⟩ i)
        (hx i).1)
      (dxp_4034 x hx)
      (P2LmainB78.L4034.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell23.leafLo ⟨30, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨30, by decide⟩ i)
        (hx i).1)
      (dxp_4035 x hx)
      (P2LmainB78.L4035.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell23.leafLo ⟨31, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨31, by decide⟩ i)
        (hx i).1)
      (dxp_4036 x hx)
      (P2LmainB78.L4036.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell23.leafLo ⟨32, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨32, by decide⟩ i)
        (hx i).1)
      (dxp_4037 x hx)
      (P2LmainB78.L4037.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell23.leafLo ⟨33, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨33, by decide⟩ i)
        (hx i).1)
      (dxp_4038 x hx)
      (P2LmainB78.L4038.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell23.leafLo ⟨34, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨34, by decide⟩ i)
        (hx i).1)
      (dxp_4039 x hx)
      (P2LmainB78.L4039.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell23.leafLo ⟨35, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨35, by decide⟩ i)
        (hx i).1)
      (dxp_4040 x hx)
      (P2LmainB78.L4040.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell23.leafLo ⟨36, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨36, by decide⟩ i)
        (hx i).1)
      (dxp_4041 x hx)
      (P2LmainB78.L4041.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell23.leafLo ⟨37, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨37, by decide⟩ i)
        (hx i).1)
      (dxp_4042 x hx)
      (P2LmainB78.L4042.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell23.leafLo ⟨38, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨38, by decide⟩ i)
        (hx i).1)
      (dxp_4043 x hx)
      (P2LmainB78.L4043.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell23.leafLo ⟨39, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨39, by decide⟩ i)
        (hx i).1)
      (dxp_4044 x hx)
      (P2LmainB78.L4044.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell23.leafLo ⟨40, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨40, by decide⟩ i)
        (hx i).1)
      (dxp_4045 x hx)
      (P2LmainB78.L4045.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L4046.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell23.leafLo ⟨42, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨42, by decide⟩ i)
        (hx i).1)
      (dxp_4047 x hx)
      (P2LmainB78.L4047.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell23.leafLo ⟨43, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨43, by decide⟩ i)
        (hx i).1)
      (dxp_4048 x hx)
      (P2LmainB78.L4048.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell23.leafLo ⟨44, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨44, by decide⟩ i)
        (hx i).1)
      (dxp_4049 x hx)
      (P2LmainB78.L4049.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell23.leafLo ⟨45, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨45, by decide⟩ i)
        (hx i).1)
      (dxp_4050 x hx)
      (P2LmainB79.L4050.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell23.leafLo ⟨46, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨46, by decide⟩ i)
        (hx i).1)
      (dxp_4051 x hx)
      (P2LmainB79.L4051.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell23.leafLo ⟨47, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨47, by decide⟩ i)
        (hx i).1)
      (dxp_4052 x hx)
      (P2LmainB79.L4052.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell23.leafLo ⟨48, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨48, by decide⟩ i)
        (hx i).1)
      (dxp_4053 x hx)
      (P2LmainB79.L4053.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell23.leafLo ⟨49, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨49, by decide⟩ i)
        (hx i).1)
      (dxp_4054 x hx)
      (P2LmainB79.L4054.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L4055.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell23.leafLo ⟨51, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨51, by decide⟩ i)
        (hx i).1)
      (dxp_4056 x hx)
      (P2LmainB79.L4056.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell23.leafLo ⟨52, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨52, by decide⟩ i)
        (hx i).1)
      (dxp_4057 x hx)
      (P2LmainB79.L4057.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell23.leafLo ⟨53, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨53, by decide⟩ i)
        (hx i).1)
      (dxp_4058 x hx)
      (P2LmainB79.L4058.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell23.leafLo ⟨54, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨54, by decide⟩ i)
        (hx i).1)
      (dxp_4059 x hx)
      (P2LmainB79.L4059.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell23.leafLo ⟨55, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨55, by decide⟩ i)
        (hx i).1)
      (dxp_4060 x hx)
      (P2LmainB79.L4060.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell23.leafLo ⟨56, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨56, by decide⟩ i)
        (hx i).1)
      (dxp_4061 x hx)
      (P2LmainB79.L4061.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell23.leafLo ⟨57, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨57, by decide⟩ i)
        (hx i).1)
      (dxp_4062 x hx)
      (P2LmainB79.L4062.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell23.leafLo ⟨58, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨58, by decide⟩ i)
        (hx i).1)
      (dxp_4063 x hx)
      (P2LmainB79.L4063.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell23.leafLo ⟨59, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨59, by decide⟩ i)
        (hx i).1)
      (dxp_4064 x hx)
      (P2LmainB79.L4064.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell23.leafLo ⟨60, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨60, by decide⟩ i)
        (hx i).1)
      (dxp_4065 x hx)
      (P2LmainB79.L4065.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell23.leafLo ⟨61, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨61, by decide⟩ i)
        (hx i).1)
      (dxp_4066 x hx)
      (P2LmainB79.L4066.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell23.leafLo ⟨62, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨62, by decide⟩ i)
        (hx i).1)
      (dxp_4067 x hx)
      (P2LmainB79.L4067.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell23.leafLo ⟨63, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨63, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4068.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell23.leafLo ⟨64, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨64, by decide⟩ i)
        (hx i).1)
      (dxp_4069 x hx)
      (P2LmainB79.L4069.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell23.leafLo ⟨65, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨65, by decide⟩ i)
        (hx i).1)
      (dxp_4070 x hx)
      (P2LmainB79.L4070.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell23.leafLo ⟨66, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨66, by decide⟩ i)
        (hx i).1)
      (dxp_4071 x hx)
      (P2LmainB79.L4071.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell23.leafLo ⟨67, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨67, by decide⟩ i)
        (hx i).1)
      (dxp_4072 x hx)
      (P2LmainB79.L4072.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell23.leafLo ⟨68, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨68, by decide⟩ i)
        (hx i).1)
      (dxp_4073 x hx)
      (P2LmainB79.L4073.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell23.leafLo ⟨69, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨69, by decide⟩ i)
        (hx i).1)
      (dxp_4074 x hx)
      (P2LmainB79.L4074.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell23.leafLo ⟨70, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨70, by decide⟩ i)
        (hx i).1)
      (dxp_4075 x hx)
      (P2LmainB79.L4075.target_pos x hx)

/-- **Cell cover**: the whole cell box satisfies the cover predicate. -/
theorem cell_cover (x : Fin 6 → ℝ) (hx : (SB755.cellBox 23).mem x) :
    SB755.P x :=
  CT755Cell23.coverTree_covers (fun j => all_leaves j) x hx

end

#print axioms cell_cover

end RT755Cell23
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
