/-
P2RT48 — lane `t11-222-land-w1` (2026-12-06).

Cell 48: 68 leaves (main:67, s45:1).
Per-leaf disjunct dispatch + the cell cover through `CT755Cell48.coverTree`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.DeltaXTaylor
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Disj
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB177
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB178
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB179
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Ls45B3

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot755
namespace RT755Cell48

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero toQ_lt toQ_dZero)

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section

/-- Every cell leaf box has a strictly positive lower corner. -/
theorem leafLo_pos (j : Fin 68) (i : Fin 6) :
    (0 : ℚ) < ((CT755Cell48.leafLo j i).toQ) := by
  have h : (dZero.lt (CT755Cell48.leafLo j i)) = true := by
    revert j i
    decide +kernel
  have h2 := (toQ_lt dZero (CT755Cell48.leafLo j i)).mp h
  rwa [toQ_dZero] at h2

/-- Leaf 8008 (main, cell 48 pos 0): `deltaX > 0` on the leaf box. -/
theorem dxp_8008 (x : Fin 6 → ℝ)
    (hx : (CT755Cell48.leafB ⟨0, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell48.leafLo ⟨0, by decide⟩ i)
      (CT755Cell48.leafHi ⟨0, by decide⟩ i))
    (fun i => halfQ (CT755Cell48.leafLo ⟨0, by decide⟩ i)
      (CT755Cell48.leafHi ⟨0, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8009 (main, cell 48 pos 1): `deltaX > 0` on the leaf box. -/
theorem dxp_8009 (x : Fin 6 → ℝ)
    (hx : (CT755Cell48.leafB ⟨1, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell48.leafLo ⟨1, by decide⟩ i)
      (CT755Cell48.leafHi ⟨1, by decide⟩ i))
    (fun i => halfQ (CT755Cell48.leafLo ⟨1, by decide⟩ i)
      (CT755Cell48.leafHi ⟨1, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8010 (main, cell 48 pos 2): `deltaX > 0` on the leaf box. -/
theorem dxp_8010 (x : Fin 6 → ℝ)
    (hx : (CT755Cell48.leafB ⟨2, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell48.leafLo ⟨2, by decide⟩ i)
      (CT755Cell48.leafHi ⟨2, by decide⟩ i))
    (fun i => halfQ (CT755Cell48.leafLo ⟨2, by decide⟩ i)
      (CT755Cell48.leafHi ⟨2, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8011 (main, cell 48 pos 3): `deltaX > 0` on the leaf box. -/
theorem dxp_8011 (x : Fin 6 → ℝ)
    (hx : (CT755Cell48.leafB ⟨3, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell48.leafLo ⟨3, by decide⟩ i)
      (CT755Cell48.leafHi ⟨3, by decide⟩ i))
    (fun i => halfQ (CT755Cell48.leafLo ⟨3, by decide⟩ i)
      (CT755Cell48.leafHi ⟨3, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8012 (main, cell 48 pos 4): `deltaX > 0` on the leaf box. -/
theorem dxp_8012 (x : Fin 6 → ℝ)
    (hx : (CT755Cell48.leafB ⟨4, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell48.leafLo ⟨4, by decide⟩ i)
      (CT755Cell48.leafHi ⟨4, by decide⟩ i))
    (fun i => halfQ (CT755Cell48.leafLo ⟨4, by decide⟩ i)
      (CT755Cell48.leafHi ⟨4, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8013 (main, cell 48 pos 5): `deltaX > 0` on the leaf box. -/
theorem dxp_8013 (x : Fin 6 → ℝ)
    (hx : (CT755Cell48.leafB ⟨5, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell48.leafLo ⟨5, by decide⟩ i)
      (CT755Cell48.leafHi ⟨5, by decide⟩ i))
    (fun i => halfQ (CT755Cell48.leafLo ⟨5, by decide⟩ i)
      (CT755Cell48.leafHi ⟨5, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8014 (main, cell 48 pos 6): `deltaX > 0` on the leaf box. -/
theorem dxp_8014 (x : Fin 6 → ℝ)
    (hx : (CT755Cell48.leafB ⟨6, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell48.leafLo ⟨6, by decide⟩ i)
      (CT755Cell48.leafHi ⟨6, by decide⟩ i))
    (fun i => halfQ (CT755Cell48.leafLo ⟨6, by decide⟩ i)
      (CT755Cell48.leafHi ⟨6, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8015 (main, cell 48 pos 7): `deltaX > 0` on the leaf box. -/
theorem dxp_8015 (x : Fin 6 → ℝ)
    (hx : (CT755Cell48.leafB ⟨7, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell48.leafLo ⟨7, by decide⟩ i)
      (CT755Cell48.leafHi ⟨7, by decide⟩ i))
    (fun i => halfQ (CT755Cell48.leafLo ⟨7, by decide⟩ i)
      (CT755Cell48.leafHi ⟨7, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8016 (main, cell 48 pos 8): `deltaX > 0` on the leaf box. -/
theorem dxp_8016 (x : Fin 6 → ℝ)
    (hx : (CT755Cell48.leafB ⟨8, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell48.leafLo ⟨8, by decide⟩ i)
      (CT755Cell48.leafHi ⟨8, by decide⟩ i))
    (fun i => halfQ (CT755Cell48.leafLo ⟨8, by decide⟩ i)
      (CT755Cell48.leafHi ⟨8, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8017 (main, cell 48 pos 9): `deltaX > 0` on the leaf box. -/
theorem dxp_8017 (x : Fin 6 → ℝ)
    (hx : (CT755Cell48.leafB ⟨9, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell48.leafLo ⟨9, by decide⟩ i)
      (CT755Cell48.leafHi ⟨9, by decide⟩ i))
    (fun i => halfQ (CT755Cell48.leafLo ⟨9, by decide⟩ i)
      (CT755Cell48.leafHi ⟨9, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8018 (main, cell 48 pos 10): `deltaX > 0` on the leaf box. -/
theorem dxp_8018 (x : Fin 6 → ℝ)
    (hx : (CT755Cell48.leafB ⟨10, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell48.leafLo ⟨10, by decide⟩ i)
      (CT755Cell48.leafHi ⟨10, by decide⟩ i))
    (fun i => halfQ (CT755Cell48.leafLo ⟨10, by decide⟩ i)
      (CT755Cell48.leafHi ⟨10, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8019 (main, cell 48 pos 11): `deltaX > 0` on the leaf box. -/
theorem dxp_8019 (x : Fin 6 → ℝ)
    (hx : (CT755Cell48.leafB ⟨11, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell48.leafLo ⟨11, by decide⟩ i)
      (CT755Cell48.leafHi ⟨11, by decide⟩ i))
    (fun i => halfQ (CT755Cell48.leafLo ⟨11, by decide⟩ i)
      (CT755Cell48.leafHi ⟨11, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8020 (main, cell 48 pos 12): `deltaX > 0` on the leaf box. -/
theorem dxp_8020 (x : Fin 6 → ℝ)
    (hx : (CT755Cell48.leafB ⟨12, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell48.leafLo ⟨12, by decide⟩ i)
      (CT755Cell48.leafHi ⟨12, by decide⟩ i))
    (fun i => halfQ (CT755Cell48.leafLo ⟨12, by decide⟩ i)
      (CT755Cell48.leafHi ⟨12, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8021 (main, cell 48 pos 13): `deltaX > 0` on the leaf box. -/
theorem dxp_8021 (x : Fin 6 → ℝ)
    (hx : (CT755Cell48.leafB ⟨13, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell48.leafLo ⟨13, by decide⟩ i)
      (CT755Cell48.leafHi ⟨13, by decide⟩ i))
    (fun i => halfQ (CT755Cell48.leafLo ⟨13, by decide⟩ i)
      (CT755Cell48.leafHi ⟨13, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8022 (main, cell 48 pos 14): `deltaX > 0` on the leaf box. -/
theorem dxp_8022 (x : Fin 6 → ℝ)
    (hx : (CT755Cell48.leafB ⟨14, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell48.leafLo ⟨14, by decide⟩ i)
      (CT755Cell48.leafHi ⟨14, by decide⟩ i))
    (fun i => halfQ (CT755Cell48.leafLo ⟨14, by decide⟩ i)
      (CT755Cell48.leafHi ⟨14, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8023 (main, cell 48 pos 15): `deltaX > 0` on the leaf box. -/
theorem dxp_8023 (x : Fin 6 → ℝ)
    (hx : (CT755Cell48.leafB ⟨15, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell48.leafLo ⟨15, by decide⟩ i)
      (CT755Cell48.leafHi ⟨15, by decide⟩ i))
    (fun i => halfQ (CT755Cell48.leafLo ⟨15, by decide⟩ i)
      (CT755Cell48.leafHi ⟨15, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8024 (main, cell 48 pos 16): `deltaX > 0` on the leaf box. -/
theorem dxp_8024 (x : Fin 6 → ℝ)
    (hx : (CT755Cell48.leafB ⟨16, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell48.leafLo ⟨16, by decide⟩ i)
      (CT755Cell48.leafHi ⟨16, by decide⟩ i))
    (fun i => halfQ (CT755Cell48.leafLo ⟨16, by decide⟩ i)
      (CT755Cell48.leafHi ⟨16, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8025 (main, cell 48 pos 17): `deltaX > 0` on the leaf box. -/
theorem dxp_8025 (x : Fin 6 → ℝ)
    (hx : (CT755Cell48.leafB ⟨17, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell48.leafLo ⟨17, by decide⟩ i)
      (CT755Cell48.leafHi ⟨17, by decide⟩ i))
    (fun i => halfQ (CT755Cell48.leafLo ⟨17, by decide⟩ i)
      (CT755Cell48.leafHi ⟨17, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8026 (main, cell 48 pos 18): `deltaX > 0` on the leaf box. -/
theorem dxp_8026 (x : Fin 6 → ℝ)
    (hx : (CT755Cell48.leafB ⟨18, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell48.leafLo ⟨18, by decide⟩ i)
      (CT755Cell48.leafHi ⟨18, by decide⟩ i))
    (fun i => halfQ (CT755Cell48.leafLo ⟨18, by decide⟩ i)
      (CT755Cell48.leafHi ⟨18, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8027 (main, cell 48 pos 19): `deltaX > 0` on the leaf box. -/
theorem dxp_8027 (x : Fin 6 → ℝ)
    (hx : (CT755Cell48.leafB ⟨19, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell48.leafLo ⟨19, by decide⟩ i)
      (CT755Cell48.leafHi ⟨19, by decide⟩ i))
    (fun i => halfQ (CT755Cell48.leafLo ⟨19, by decide⟩ i)
      (CT755Cell48.leafHi ⟨19, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8028 (main, cell 48 pos 20): `deltaX > 0` on the leaf box. -/
theorem dxp_8028 (x : Fin 6 → ℝ)
    (hx : (CT755Cell48.leafB ⟨20, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell48.leafLo ⟨20, by decide⟩ i)
      (CT755Cell48.leafHi ⟨20, by decide⟩ i))
    (fun i => halfQ (CT755Cell48.leafLo ⟨20, by decide⟩ i)
      (CT755Cell48.leafHi ⟨20, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8029 (main, cell 48 pos 21): `deltaX > 0` on the leaf box. -/
theorem dxp_8029 (x : Fin 6 → ℝ)
    (hx : (CT755Cell48.leafB ⟨21, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell48.leafLo ⟨21, by decide⟩ i)
      (CT755Cell48.leafHi ⟨21, by decide⟩ i))
    (fun i => halfQ (CT755Cell48.leafLo ⟨21, by decide⟩ i)
      (CT755Cell48.leafHi ⟨21, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8030 (main, cell 48 pos 22): `deltaX > 0` on the leaf box. -/
theorem dxp_8030 (x : Fin 6 → ℝ)
    (hx : (CT755Cell48.leafB ⟨22, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell48.leafLo ⟨22, by decide⟩ i)
      (CT755Cell48.leafHi ⟨22, by decide⟩ i))
    (fun i => halfQ (CT755Cell48.leafLo ⟨22, by decide⟩ i)
      (CT755Cell48.leafHi ⟨22, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8031 (main, cell 48 pos 23): `deltaX > 0` on the leaf box. -/
theorem dxp_8031 (x : Fin 6 → ℝ)
    (hx : (CT755Cell48.leafB ⟨23, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell48.leafLo ⟨23, by decide⟩ i)
      (CT755Cell48.leafHi ⟨23, by decide⟩ i))
    (fun i => halfQ (CT755Cell48.leafLo ⟨23, by decide⟩ i)
      (CT755Cell48.leafHi ⟨23, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8032 (main, cell 48 pos 24): `deltaX > 0` on the leaf box. -/
theorem dxp_8032 (x : Fin 6 → ℝ)
    (hx : (CT755Cell48.leafB ⟨24, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell48.leafLo ⟨24, by decide⟩ i)
      (CT755Cell48.leafHi ⟨24, by decide⟩ i))
    (fun i => halfQ (CT755Cell48.leafLo ⟨24, by decide⟩ i)
      (CT755Cell48.leafHi ⟨24, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8033 (main, cell 48 pos 25): `deltaX > 0` on the leaf box. -/
theorem dxp_8033 (x : Fin 6 → ℝ)
    (hx : (CT755Cell48.leafB ⟨25, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell48.leafLo ⟨25, by decide⟩ i)
      (CT755Cell48.leafHi ⟨25, by decide⟩ i))
    (fun i => halfQ (CT755Cell48.leafLo ⟨25, by decide⟩ i)
      (CT755Cell48.leafHi ⟨25, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8034 (main, cell 48 pos 26): `deltaX > 0` on the leaf box. -/
theorem dxp_8034 (x : Fin 6 → ℝ)
    (hx : (CT755Cell48.leafB ⟨26, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell48.leafLo ⟨26, by decide⟩ i)
      (CT755Cell48.leafHi ⟨26, by decide⟩ i))
    (fun i => halfQ (CT755Cell48.leafLo ⟨26, by decide⟩ i)
      (CT755Cell48.leafHi ⟨26, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8035 (main, cell 48 pos 27): `deltaX > 0` on the leaf box. -/
theorem dxp_8035 (x : Fin 6 → ℝ)
    (hx : (CT755Cell48.leafB ⟨27, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell48.leafLo ⟨27, by decide⟩ i)
      (CT755Cell48.leafHi ⟨27, by decide⟩ i))
    (fun i => halfQ (CT755Cell48.leafLo ⟨27, by decide⟩ i)
      (CT755Cell48.leafHi ⟨27, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8036 (main, cell 48 pos 28): `deltaX > 0` on the leaf box. -/
theorem dxp_8036 (x : Fin 6 → ℝ)
    (hx : (CT755Cell48.leafB ⟨28, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell48.leafLo ⟨28, by decide⟩ i)
      (CT755Cell48.leafHi ⟨28, by decide⟩ i))
    (fun i => halfQ (CT755Cell48.leafLo ⟨28, by decide⟩ i)
      (CT755Cell48.leafHi ⟨28, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8037 (main, cell 48 pos 29): `deltaX > 0` on the leaf box. -/
theorem dxp_8037 (x : Fin 6 → ℝ)
    (hx : (CT755Cell48.leafB ⟨29, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell48.leafLo ⟨29, by decide⟩ i)
      (CT755Cell48.leafHi ⟨29, by decide⟩ i))
    (fun i => halfQ (CT755Cell48.leafLo ⟨29, by decide⟩ i)
      (CT755Cell48.leafHi ⟨29, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8038 (main, cell 48 pos 30): `deltaX > 0` on the leaf box. -/
theorem dxp_8038 (x : Fin 6 → ℝ)
    (hx : (CT755Cell48.leafB ⟨30, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell48.leafLo ⟨30, by decide⟩ i)
      (CT755Cell48.leafHi ⟨30, by decide⟩ i))
    (fun i => halfQ (CT755Cell48.leafLo ⟨30, by decide⟩ i)
      (CT755Cell48.leafHi ⟨30, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8039 (main, cell 48 pos 31): `deltaX > 0` on the leaf box. -/
theorem dxp_8039 (x : Fin 6 → ℝ)
    (hx : (CT755Cell48.leafB ⟨31, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell48.leafLo ⟨31, by decide⟩ i)
      (CT755Cell48.leafHi ⟨31, by decide⟩ i))
    (fun i => halfQ (CT755Cell48.leafLo ⟨31, by decide⟩ i)
      (CT755Cell48.leafHi ⟨31, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8040 (main, cell 48 pos 32): `deltaX > 0` on the leaf box. -/
theorem dxp_8040 (x : Fin 6 → ℝ)
    (hx : (CT755Cell48.leafB ⟨32, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell48.leafLo ⟨32, by decide⟩ i)
      (CT755Cell48.leafHi ⟨32, by decide⟩ i))
    (fun i => halfQ (CT755Cell48.leafLo ⟨32, by decide⟩ i)
      (CT755Cell48.leafHi ⟨32, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8041 (main, cell 48 pos 33): `deltaX > 0` on the leaf box. -/
theorem dxp_8041 (x : Fin 6 → ℝ)
    (hx : (CT755Cell48.leafB ⟨33, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell48.leafLo ⟨33, by decide⟩ i)
      (CT755Cell48.leafHi ⟨33, by decide⟩ i))
    (fun i => halfQ (CT755Cell48.leafLo ⟨33, by decide⟩ i)
      (CT755Cell48.leafHi ⟨33, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8042 (main, cell 48 pos 34): `deltaX > 0` on the leaf box. -/
theorem dxp_8042 (x : Fin 6 → ℝ)
    (hx : (CT755Cell48.leafB ⟨34, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell48.leafLo ⟨34, by decide⟩ i)
      (CT755Cell48.leafHi ⟨34, by decide⟩ i))
    (fun i => halfQ (CT755Cell48.leafLo ⟨34, by decide⟩ i)
      (CT755Cell48.leafHi ⟨34, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8043 (main, cell 48 pos 35): `deltaX > 0` on the leaf box. -/
theorem dxp_8043 (x : Fin 6 → ℝ)
    (hx : (CT755Cell48.leafB ⟨35, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell48.leafLo ⟨35, by decide⟩ i)
      (CT755Cell48.leafHi ⟨35, by decide⟩ i))
    (fun i => halfQ (CT755Cell48.leafLo ⟨35, by decide⟩ i)
      (CT755Cell48.leafHi ⟨35, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8044 (main, cell 48 pos 36): `deltaX > 0` on the leaf box. -/
theorem dxp_8044 (x : Fin 6 → ℝ)
    (hx : (CT755Cell48.leafB ⟨36, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell48.leafLo ⟨36, by decide⟩ i)
      (CT755Cell48.leafHi ⟨36, by decide⟩ i))
    (fun i => halfQ (CT755Cell48.leafLo ⟨36, by decide⟩ i)
      (CT755Cell48.leafHi ⟨36, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8045 (main, cell 48 pos 37): `deltaX > 0` on the leaf box. -/
theorem dxp_8045 (x : Fin 6 → ℝ)
    (hx : (CT755Cell48.leafB ⟨37, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell48.leafLo ⟨37, by decide⟩ i)
      (CT755Cell48.leafHi ⟨37, by decide⟩ i))
    (fun i => halfQ (CT755Cell48.leafLo ⟨37, by decide⟩ i)
      (CT755Cell48.leafHi ⟨37, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8046 (main, cell 48 pos 38): `deltaX > 0` on the leaf box. -/
theorem dxp_8046 (x : Fin 6 → ℝ)
    (hx : (CT755Cell48.leafB ⟨38, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell48.leafLo ⟨38, by decide⟩ i)
      (CT755Cell48.leafHi ⟨38, by decide⟩ i))
    (fun i => halfQ (CT755Cell48.leafLo ⟨38, by decide⟩ i)
      (CT755Cell48.leafHi ⟨38, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8047 (main, cell 48 pos 39): `deltaX > 0` on the leaf box. -/
theorem dxp_8047 (x : Fin 6 → ℝ)
    (hx : (CT755Cell48.leafB ⟨39, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell48.leafLo ⟨39, by decide⟩ i)
      (CT755Cell48.leafHi ⟨39, by decide⟩ i))
    (fun i => halfQ (CT755Cell48.leafLo ⟨39, by decide⟩ i)
      (CT755Cell48.leafHi ⟨39, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8048 (main, cell 48 pos 40): `deltaX > 0` on the leaf box. -/
theorem dxp_8048 (x : Fin 6 → ℝ)
    (hx : (CT755Cell48.leafB ⟨40, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell48.leafLo ⟨40, by decide⟩ i)
      (CT755Cell48.leafHi ⟨40, by decide⟩ i))
    (fun i => halfQ (CT755Cell48.leafLo ⟨40, by decide⟩ i)
      (CT755Cell48.leafHi ⟨40, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8049 (main, cell 48 pos 41): `deltaX > 0` on the leaf box. -/
theorem dxp_8049 (x : Fin 6 → ℝ)
    (hx : (CT755Cell48.leafB ⟨41, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell48.leafLo ⟨41, by decide⟩ i)
      (CT755Cell48.leafHi ⟨41, by decide⟩ i))
    (fun i => halfQ (CT755Cell48.leafLo ⟨41, by decide⟩ i)
      (CT755Cell48.leafHi ⟨41, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8050 (main, cell 48 pos 42): `deltaX > 0` on the leaf box. -/
theorem dxp_8050 (x : Fin 6 → ℝ)
    (hx : (CT755Cell48.leafB ⟨42, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell48.leafLo ⟨42, by decide⟩ i)
      (CT755Cell48.leafHi ⟨42, by decide⟩ i))
    (fun i => halfQ (CT755Cell48.leafLo ⟨42, by decide⟩ i)
      (CT755Cell48.leafHi ⟨42, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8051 (main, cell 48 pos 43): `deltaX > 0` on the leaf box. -/
theorem dxp_8051 (x : Fin 6 → ℝ)
    (hx : (CT755Cell48.leafB ⟨43, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell48.leafLo ⟨43, by decide⟩ i)
      (CT755Cell48.leafHi ⟨43, by decide⟩ i))
    (fun i => halfQ (CT755Cell48.leafLo ⟨43, by decide⟩ i)
      (CT755Cell48.leafHi ⟨43, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8052 (main, cell 48 pos 44): `deltaX > 0` on the leaf box. -/
theorem dxp_8052 (x : Fin 6 → ℝ)
    (hx : (CT755Cell48.leafB ⟨44, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell48.leafLo ⟨44, by decide⟩ i)
      (CT755Cell48.leafHi ⟨44, by decide⟩ i))
    (fun i => halfQ (CT755Cell48.leafLo ⟨44, by decide⟩ i)
      (CT755Cell48.leafHi ⟨44, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8053 (main, cell 48 pos 45): `deltaX > 0` on the leaf box. -/
theorem dxp_8053 (x : Fin 6 → ℝ)
    (hx : (CT755Cell48.leafB ⟨45, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell48.leafLo ⟨45, by decide⟩ i)
      (CT755Cell48.leafHi ⟨45, by decide⟩ i))
    (fun i => halfQ (CT755Cell48.leafLo ⟨45, by decide⟩ i)
      (CT755Cell48.leafHi ⟨45, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8054 (main, cell 48 pos 46): `deltaX > 0` on the leaf box. -/
theorem dxp_8054 (x : Fin 6 → ℝ)
    (hx : (CT755Cell48.leafB ⟨46, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell48.leafLo ⟨46, by decide⟩ i)
      (CT755Cell48.leafHi ⟨46, by decide⟩ i))
    (fun i => halfQ (CT755Cell48.leafLo ⟨46, by decide⟩ i)
      (CT755Cell48.leafHi ⟨46, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8055 (main, cell 48 pos 47): `deltaX > 0` on the leaf box. -/
theorem dxp_8055 (x : Fin 6 → ℝ)
    (hx : (CT755Cell48.leafB ⟨47, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell48.leafLo ⟨47, by decide⟩ i)
      (CT755Cell48.leafHi ⟨47, by decide⟩ i))
    (fun i => halfQ (CT755Cell48.leafLo ⟨47, by decide⟩ i)
      (CT755Cell48.leafHi ⟨47, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8056 (main, cell 48 pos 48): `deltaX > 0` on the leaf box. -/
theorem dxp_8056 (x : Fin 6 → ℝ)
    (hx : (CT755Cell48.leafB ⟨48, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell48.leafLo ⟨48, by decide⟩ i)
      (CT755Cell48.leafHi ⟨48, by decide⟩ i))
    (fun i => halfQ (CT755Cell48.leafLo ⟨48, by decide⟩ i)
      (CT755Cell48.leafHi ⟨48, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8057 (main, cell 48 pos 49): `deltaX > 0` on the leaf box. -/
theorem dxp_8057 (x : Fin 6 → ℝ)
    (hx : (CT755Cell48.leafB ⟨49, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell48.leafLo ⟨49, by decide⟩ i)
      (CT755Cell48.leafHi ⟨49, by decide⟩ i))
    (fun i => halfQ (CT755Cell48.leafLo ⟨49, by decide⟩ i)
      (CT755Cell48.leafHi ⟨49, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8059 (main, cell 48 pos 51): `deltaX > 0` on the leaf box. -/
theorem dxp_8059 (x : Fin 6 → ℝ)
    (hx : (CT755Cell48.leafB ⟨51, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell48.leafLo ⟨51, by decide⟩ i)
      (CT755Cell48.leafHi ⟨51, by decide⟩ i))
    (fun i => halfQ (CT755Cell48.leafLo ⟨51, by decide⟩ i)
      (CT755Cell48.leafHi ⟨51, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8060 (main, cell 48 pos 52): `deltaX > 0` on the leaf box. -/
theorem dxp_8060 (x : Fin 6 → ℝ)
    (hx : (CT755Cell48.leafB ⟨52, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell48.leafLo ⟨52, by decide⟩ i)
      (CT755Cell48.leafHi ⟨52, by decide⟩ i))
    (fun i => halfQ (CT755Cell48.leafLo ⟨52, by decide⟩ i)
      (CT755Cell48.leafHi ⟨52, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8061 (main, cell 48 pos 53): `deltaX > 0` on the leaf box. -/
theorem dxp_8061 (x : Fin 6 → ℝ)
    (hx : (CT755Cell48.leafB ⟨53, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell48.leafLo ⟨53, by decide⟩ i)
      (CT755Cell48.leafHi ⟨53, by decide⟩ i))
    (fun i => halfQ (CT755Cell48.leafLo ⟨53, by decide⟩ i)
      (CT755Cell48.leafHi ⟨53, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8062 (main, cell 48 pos 54): `deltaX > 0` on the leaf box. -/
theorem dxp_8062 (x : Fin 6 → ℝ)
    (hx : (CT755Cell48.leafB ⟨54, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell48.leafLo ⟨54, by decide⟩ i)
      (CT755Cell48.leafHi ⟨54, by decide⟩ i))
    (fun i => halfQ (CT755Cell48.leafLo ⟨54, by decide⟩ i)
      (CT755Cell48.leafHi ⟨54, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8063 (main, cell 48 pos 55): `deltaX > 0` on the leaf box. -/
theorem dxp_8063 (x : Fin 6 → ℝ)
    (hx : (CT755Cell48.leafB ⟨55, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell48.leafLo ⟨55, by decide⟩ i)
      (CT755Cell48.leafHi ⟨55, by decide⟩ i))
    (fun i => halfQ (CT755Cell48.leafLo ⟨55, by decide⟩ i)
      (CT755Cell48.leafHi ⟨55, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8064 (main, cell 48 pos 56): `deltaX > 0` on the leaf box. -/
theorem dxp_8064 (x : Fin 6 → ℝ)
    (hx : (CT755Cell48.leafB ⟨56, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell48.leafLo ⟨56, by decide⟩ i)
      (CT755Cell48.leafHi ⟨56, by decide⟩ i))
    (fun i => halfQ (CT755Cell48.leafLo ⟨56, by decide⟩ i)
      (CT755Cell48.leafHi ⟨56, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8065 (main, cell 48 pos 57): `deltaX > 0` on the leaf box. -/
theorem dxp_8065 (x : Fin 6 → ℝ)
    (hx : (CT755Cell48.leafB ⟨57, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell48.leafLo ⟨57, by decide⟩ i)
      (CT755Cell48.leafHi ⟨57, by decide⟩ i))
    (fun i => halfQ (CT755Cell48.leafLo ⟨57, by decide⟩ i)
      (CT755Cell48.leafHi ⟨57, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8066 (main, cell 48 pos 58): `deltaX > 0` on the leaf box. -/
theorem dxp_8066 (x : Fin 6 → ℝ)
    (hx : (CT755Cell48.leafB ⟨58, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell48.leafLo ⟨58, by decide⟩ i)
      (CT755Cell48.leafHi ⟨58, by decide⟩ i))
    (fun i => halfQ (CT755Cell48.leafLo ⟨58, by decide⟩ i)
      (CT755Cell48.leafHi ⟨58, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8067 (main, cell 48 pos 59): `deltaX > 0` on the leaf box. -/
theorem dxp_8067 (x : Fin 6 → ℝ)
    (hx : (CT755Cell48.leafB ⟨59, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell48.leafLo ⟨59, by decide⟩ i)
      (CT755Cell48.leafHi ⟨59, by decide⟩ i))
    (fun i => halfQ (CT755Cell48.leafLo ⟨59, by decide⟩ i)
      (CT755Cell48.leafHi ⟨59, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8068 (main, cell 48 pos 60): `deltaX > 0` on the leaf box. -/
theorem dxp_8068 (x : Fin 6 → ℝ)
    (hx : (CT755Cell48.leafB ⟨60, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell48.leafLo ⟨60, by decide⟩ i)
      (CT755Cell48.leafHi ⟨60, by decide⟩ i))
    (fun i => halfQ (CT755Cell48.leafLo ⟨60, by decide⟩ i)
      (CT755Cell48.leafHi ⟨60, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8069 (main, cell 48 pos 61): `deltaX > 0` on the leaf box. -/
theorem dxp_8069 (x : Fin 6 → ℝ)
    (hx : (CT755Cell48.leafB ⟨61, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell48.leafLo ⟨61, by decide⟩ i)
      (CT755Cell48.leafHi ⟨61, by decide⟩ i))
    (fun i => halfQ (CT755Cell48.leafLo ⟨61, by decide⟩ i)
      (CT755Cell48.leafHi ⟨61, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8070 (main, cell 48 pos 62): `deltaX > 0` on the leaf box. -/
theorem dxp_8070 (x : Fin 6 → ℝ)
    (hx : (CT755Cell48.leafB ⟨62, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell48.leafLo ⟨62, by decide⟩ i)
      (CT755Cell48.leafHi ⟨62, by decide⟩ i))
    (fun i => halfQ (CT755Cell48.leafLo ⟨62, by decide⟩ i)
      (CT755Cell48.leafHi ⟨62, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8071 (main, cell 48 pos 63): `deltaX > 0` on the leaf box. -/
theorem dxp_8071 (x : Fin 6 → ℝ)
    (hx : (CT755Cell48.leafB ⟨63, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell48.leafLo ⟨63, by decide⟩ i)
      (CT755Cell48.leafHi ⟨63, by decide⟩ i))
    (fun i => halfQ (CT755Cell48.leafLo ⟨63, by decide⟩ i)
      (CT755Cell48.leafHi ⟨63, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8072 (main, cell 48 pos 64): `deltaX > 0` on the leaf box. -/
theorem dxp_8072 (x : Fin 6 → ℝ)
    (hx : (CT755Cell48.leafB ⟨64, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell48.leafLo ⟨64, by decide⟩ i)
      (CT755Cell48.leafHi ⟨64, by decide⟩ i))
    (fun i => halfQ (CT755Cell48.leafLo ⟨64, by decide⟩ i)
      (CT755Cell48.leafHi ⟨64, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8073 (main, cell 48 pos 65): `deltaX > 0` on the leaf box. -/
theorem dxp_8073 (x : Fin 6 → ℝ)
    (hx : (CT755Cell48.leafB ⟨65, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell48.leafLo ⟨65, by decide⟩ i)
      (CT755Cell48.leafHi ⟨65, by decide⟩ i))
    (fun i => halfQ (CT755Cell48.leafLo ⟨65, by decide⟩ i)
      (CT755Cell48.leafHi ⟨65, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8074 (main, cell 48 pos 66): `deltaX > 0` on the leaf box. -/
theorem dxp_8074 (x : Fin 6 → ℝ)
    (hx : (CT755Cell48.leafB ⟨66, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell48.leafLo ⟨66, by decide⟩ i)
      (CT755Cell48.leafHi ⟨66, by decide⟩ i))
    (fun i => halfQ (CT755Cell48.leafLo ⟨66, by decide⟩ i)
      (CT755Cell48.leafHi ⟨66, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8075 (main, cell 48 pos 67): `deltaX > 0` on the leaf box. -/
theorem dxp_8075 (x : Fin 6 → ℝ)
    (hx : (CT755Cell48.leafB ⟨67, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell48.leafLo ⟨67, by decide⟩ i)
      (CT755Cell48.leafHi ⟨67, by decide⟩ i))
    (fun i => halfQ (CT755Cell48.leafLo ⟨67, by decide⟩ i)
      (CT755Cell48.leafHi ⟨67, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- The cell leaves as one dispatch. -/
theorem all_leaves (j : Fin 68) : ∀ x : Fin 6 → ℝ,
    (CT755Cell48.leafB j).mem x → SB755.P x := by
  intro x hx
  fin_cases j
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell48.leafLo ⟨0, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨0, by decide⟩ i)
        (hx i).1)
      (dxp_8008 x hx)
      (P2LmainB177.L8008.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell48.leafLo ⟨1, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨1, by decide⟩ i)
        (hx i).1)
      (dxp_8009 x hx)
      (P2LmainB177.L8009.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell48.leafLo ⟨2, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨2, by decide⟩ i)
        (hx i).1)
      (dxp_8010 x hx)
      (P2LmainB177.L8010.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell48.leafLo ⟨3, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨3, by decide⟩ i)
        (hx i).1)
      (dxp_8011 x hx)
      (P2LmainB177.L8011.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell48.leafLo ⟨4, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨4, by decide⟩ i)
        (hx i).1)
      (dxp_8012 x hx)
      (P2LmainB177.L8012.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell48.leafLo ⟨5, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨5, by decide⟩ i)
        (hx i).1)
      (dxp_8013 x hx)
      (P2LmainB177.L8013.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell48.leafLo ⟨6, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨6, by decide⟩ i)
        (hx i).1)
      (dxp_8014 x hx)
      (P2LmainB177.L8014.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell48.leafLo ⟨7, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨7, by decide⟩ i)
        (hx i).1)
      (dxp_8015 x hx)
      (P2LmainB177.L8015.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell48.leafLo ⟨8, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨8, by decide⟩ i)
        (hx i).1)
      (dxp_8016 x hx)
      (P2LmainB177.L8016.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell48.leafLo ⟨9, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨9, by decide⟩ i)
        (hx i).1)
      (dxp_8017 x hx)
      (P2LmainB177.L8017.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell48.leafLo ⟨10, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨10, by decide⟩ i)
        (hx i).1)
      (dxp_8018 x hx)
      (P2LmainB177.L8018.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell48.leafLo ⟨11, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨11, by decide⟩ i)
        (hx i).1)
      (dxp_8019 x hx)
      (P2LmainB177.L8019.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell48.leafLo ⟨12, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨12, by decide⟩ i)
        (hx i).1)
      (dxp_8020 x hx)
      (P2LmainB177.L8020.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell48.leafLo ⟨13, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨13, by decide⟩ i)
        (hx i).1)
      (dxp_8021 x hx)
      (P2LmainB177.L8021.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell48.leafLo ⟨14, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨14, by decide⟩ i)
        (hx i).1)
      (dxp_8022 x hx)
      (P2LmainB177.L8022.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell48.leafLo ⟨15, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨15, by decide⟩ i)
        (hx i).1)
      (dxp_8023 x hx)
      (P2LmainB177.L8023.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell48.leafLo ⟨16, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨16, by decide⟩ i)
        (hx i).1)
      (dxp_8024 x hx)
      (P2LmainB177.L8024.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell48.leafLo ⟨17, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨17, by decide⟩ i)
        (hx i).1)
      (dxp_8025 x hx)
      (P2LmainB177.L8025.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell48.leafLo ⟨18, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨18, by decide⟩ i)
        (hx i).1)
      (dxp_8026 x hx)
      (P2LmainB177.L8026.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell48.leafLo ⟨19, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨19, by decide⟩ i)
        (hx i).1)
      (dxp_8027 x hx)
      (P2LmainB177.L8027.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell48.leafLo ⟨20, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨20, by decide⟩ i)
        (hx i).1)
      (dxp_8028 x hx)
      (P2LmainB177.L8028.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell48.leafLo ⟨21, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨21, by decide⟩ i)
        (hx i).1)
      (dxp_8029 x hx)
      (P2LmainB177.L8029.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell48.leafLo ⟨22, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨22, by decide⟩ i)
        (hx i).1)
      (dxp_8030 x hx)
      (P2LmainB177.L8030.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell48.leafLo ⟨23, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨23, by decide⟩ i)
        (hx i).1)
      (dxp_8031 x hx)
      (P2LmainB178.L8031.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell48.leafLo ⟨24, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨24, by decide⟩ i)
        (hx i).1)
      (dxp_8032 x hx)
      (P2LmainB178.L8032.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell48.leafLo ⟨25, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨25, by decide⟩ i)
        (hx i).1)
      (dxp_8033 x hx)
      (P2LmainB178.L8033.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell48.leafLo ⟨26, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨26, by decide⟩ i)
        (hx i).1)
      (dxp_8034 x hx)
      (P2LmainB178.L8034.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell48.leafLo ⟨27, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨27, by decide⟩ i)
        (hx i).1)
      (dxp_8035 x hx)
      (P2LmainB178.L8035.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell48.leafLo ⟨28, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨28, by decide⟩ i)
        (hx i).1)
      (dxp_8036 x hx)
      (P2LmainB178.L8036.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell48.leafLo ⟨29, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨29, by decide⟩ i)
        (hx i).1)
      (dxp_8037 x hx)
      (P2LmainB178.L8037.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell48.leafLo ⟨30, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨30, by decide⟩ i)
        (hx i).1)
      (dxp_8038 x hx)
      (P2LmainB178.L8038.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell48.leafLo ⟨31, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨31, by decide⟩ i)
        (hx i).1)
      (dxp_8039 x hx)
      (P2LmainB178.L8039.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell48.leafLo ⟨32, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨32, by decide⟩ i)
        (hx i).1)
      (dxp_8040 x hx)
      (P2LmainB178.L8040.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell48.leafLo ⟨33, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨33, by decide⟩ i)
        (hx i).1)
      (dxp_8041 x hx)
      (P2LmainB178.L8041.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell48.leafLo ⟨34, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨34, by decide⟩ i)
        (hx i).1)
      (dxp_8042 x hx)
      (P2LmainB178.L8042.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell48.leafLo ⟨35, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨35, by decide⟩ i)
        (hx i).1)
      (dxp_8043 x hx)
      (P2LmainB178.L8043.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell48.leafLo ⟨36, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨36, by decide⟩ i)
        (hx i).1)
      (dxp_8044 x hx)
      (P2LmainB178.L8044.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell48.leafLo ⟨37, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨37, by decide⟩ i)
        (hx i).1)
      (dxp_8045 x hx)
      (P2LmainB178.L8045.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell48.leafLo ⟨38, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨38, by decide⟩ i)
        (hx i).1)
      (dxp_8046 x hx)
      (P2LmainB178.L8046.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell48.leafLo ⟨39, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨39, by decide⟩ i)
        (hx i).1)
      (dxp_8047 x hx)
      (P2LmainB178.L8047.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell48.leafLo ⟨40, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨40, by decide⟩ i)
        (hx i).1)
      (dxp_8048 x hx)
      (P2LmainB178.L8048.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell48.leafLo ⟨41, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨41, by decide⟩ i)
        (hx i).1)
      (dxp_8049 x hx)
      (P2LmainB178.L8049.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell48.leafLo ⟨42, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨42, by decide⟩ i)
        (hx i).1)
      (dxp_8050 x hx)
      (P2LmainB178.L8050.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell48.leafLo ⟨43, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨43, by decide⟩ i)
        (hx i).1)
      (dxp_8051 x hx)
      (P2LmainB178.L8051.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell48.leafLo ⟨44, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨44, by decide⟩ i)
        (hx i).1)
      (dxp_8052 x hx)
      (P2LmainB178.L8052.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell48.leafLo ⟨45, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨45, by decide⟩ i)
        (hx i).1)
      (dxp_8053 x hx)
      (P2LmainB178.L8053.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell48.leafLo ⟨46, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨46, by decide⟩ i)
        (hx i).1)
      (dxp_8054 x hx)
      (P2LmainB178.L8054.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell48.leafLo ⟨47, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨47, by decide⟩ i)
        (hx i).1)
      (dxp_8055 x hx)
      (P2LmainB178.L8055.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell48.leafLo ⟨48, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨48, by decide⟩ i)
        (hx i).1)
      (dxp_8056 x hx)
      (P2LmainB179.L8056.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell48.leafLo ⟨49, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨49, by decide⟩ i)
        (hx i).1)
      (dxp_8057 x hx)
      (P2LmainB179.L8057.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B3.L8058.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell48.leafLo ⟨51, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨51, by decide⟩ i)
        (hx i).1)
      (dxp_8059 x hx)
      (P2LmainB179.L8059.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell48.leafLo ⟨52, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨52, by decide⟩ i)
        (hx i).1)
      (dxp_8060 x hx)
      (P2LmainB179.L8060.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell48.leafLo ⟨53, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨53, by decide⟩ i)
        (hx i).1)
      (dxp_8061 x hx)
      (P2LmainB179.L8061.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell48.leafLo ⟨54, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨54, by decide⟩ i)
        (hx i).1)
      (dxp_8062 x hx)
      (P2LmainB179.L8062.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell48.leafLo ⟨55, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨55, by decide⟩ i)
        (hx i).1)
      (dxp_8063 x hx)
      (P2LmainB179.L8063.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell48.leafLo ⟨56, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨56, by decide⟩ i)
        (hx i).1)
      (dxp_8064 x hx)
      (P2LmainB179.L8064.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell48.leafLo ⟨57, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨57, by decide⟩ i)
        (hx i).1)
      (dxp_8065 x hx)
      (P2LmainB179.L8065.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell48.leafLo ⟨58, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨58, by decide⟩ i)
        (hx i).1)
      (dxp_8066 x hx)
      (P2LmainB179.L8066.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell48.leafLo ⟨59, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨59, by decide⟩ i)
        (hx i).1)
      (dxp_8067 x hx)
      (P2LmainB179.L8067.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell48.leafLo ⟨60, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨60, by decide⟩ i)
        (hx i).1)
      (dxp_8068 x hx)
      (P2LmainB179.L8068.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell48.leafLo ⟨61, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨61, by decide⟩ i)
        (hx i).1)
      (dxp_8069 x hx)
      (P2LmainB179.L8069.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell48.leafLo ⟨62, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨62, by decide⟩ i)
        (hx i).1)
      (dxp_8070 x hx)
      (P2LmainB179.L8070.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell48.leafLo ⟨63, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨63, by decide⟩ i)
        (hx i).1)
      (dxp_8071 x hx)
      (P2LmainB179.L8071.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell48.leafLo ⟨64, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨64, by decide⟩ i)
        (hx i).1)
      (dxp_8072 x hx)
      (P2LmainB179.L8072.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell48.leafLo ⟨65, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨65, by decide⟩ i)
        (hx i).1)
      (dxp_8073 x hx)
      (P2LmainB179.L8073.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell48.leafLo ⟨66, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨66, by decide⟩ i)
        (hx i).1)
      (dxp_8074 x hx)
      (P2LmainB179.L8074.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell48.leafLo ⟨67, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨67, by decide⟩ i)
        (hx i).1)
      (dxp_8075 x hx)
      (P2LmainB179.L8075.target_pos x hx)

/-- **Cell cover**: the whole cell box satisfies the cover predicate. -/
theorem cell_cover (x : Fin 6 → ℝ) (hx : (SB755.cellBox 48).mem x) :
    SB755.P x :=
  CT755Cell48.coverTree_covers (fun j => all_leaves j) x hx

end

#print axioms cell_cover

end RT755Cell48
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
