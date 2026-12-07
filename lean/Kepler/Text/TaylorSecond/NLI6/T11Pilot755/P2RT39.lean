/-
P2RT39 — lane `t11-222-land-w1` (2026-12-06).

Cell 39: 108 leaves (main:98, c135:5, s45:5).
Per-leaf disjunct dispatch + the cell cover through `CT755Cell39.coverTree`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.DeltaXTaylor
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Disj
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc135B11
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB145
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB146
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB147
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB148
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB149
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Ls45B3

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot755
namespace RT755Cell39

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero toQ_lt toQ_dZero)

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section

/-- Every cell leaf box has a strictly positive lower corner. -/
theorem leafLo_pos (j : Fin 108) (i : Fin 6) :
    (0 : ℚ) < ((CT755Cell39.leafLo j i).toQ) := by
  have h : (dZero.lt (CT755Cell39.leafLo j i)) = true := by
    revert j i
    decide +kernel
  have h2 := (toQ_lt dZero (CT755Cell39.leafLo j i)).mp h
  rwa [toQ_dZero] at h2

/-- Leaf 6900 (main, cell 39 pos 0): `deltaX > 0` on the leaf box. -/
theorem dxp_6900 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨0, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨0, by decide⟩ i)
      (CT755Cell39.leafHi ⟨0, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨0, by decide⟩ i)
      (CT755Cell39.leafHi ⟨0, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6901 (main, cell 39 pos 1): `deltaX > 0` on the leaf box. -/
theorem dxp_6901 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨1, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨1, by decide⟩ i)
      (CT755Cell39.leafHi ⟨1, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨1, by decide⟩ i)
      (CT755Cell39.leafHi ⟨1, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6902 (main, cell 39 pos 2): `deltaX > 0` on the leaf box. -/
theorem dxp_6902 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨2, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨2, by decide⟩ i)
      (CT755Cell39.leafHi ⟨2, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨2, by decide⟩ i)
      (CT755Cell39.leafHi ⟨2, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6903 (main, cell 39 pos 3): `deltaX > 0` on the leaf box. -/
theorem dxp_6903 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨3, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨3, by decide⟩ i)
      (CT755Cell39.leafHi ⟨3, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨3, by decide⟩ i)
      (CT755Cell39.leafHi ⟨3, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6904 (main, cell 39 pos 4): `deltaX > 0` on the leaf box. -/
theorem dxp_6904 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨4, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨4, by decide⟩ i)
      (CT755Cell39.leafHi ⟨4, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨4, by decide⟩ i)
      (CT755Cell39.leafHi ⟨4, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6905 (main, cell 39 pos 5): `deltaX > 0` on the leaf box. -/
theorem dxp_6905 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨5, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨5, by decide⟩ i)
      (CT755Cell39.leafHi ⟨5, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨5, by decide⟩ i)
      (CT755Cell39.leafHi ⟨5, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6906 (main, cell 39 pos 6): `deltaX > 0` on the leaf box. -/
theorem dxp_6906 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨6, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨6, by decide⟩ i)
      (CT755Cell39.leafHi ⟨6, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨6, by decide⟩ i)
      (CT755Cell39.leafHi ⟨6, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6907 (main, cell 39 pos 7): `deltaX > 0` on the leaf box. -/
theorem dxp_6907 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨7, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨7, by decide⟩ i)
      (CT755Cell39.leafHi ⟨7, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨7, by decide⟩ i)
      (CT755Cell39.leafHi ⟨7, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6908 (main, cell 39 pos 8): `deltaX > 0` on the leaf box. -/
theorem dxp_6908 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨8, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨8, by decide⟩ i)
      (CT755Cell39.leafHi ⟨8, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨8, by decide⟩ i)
      (CT755Cell39.leafHi ⟨8, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6909 (main, cell 39 pos 9): `deltaX > 0` on the leaf box. -/
theorem dxp_6909 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨9, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨9, by decide⟩ i)
      (CT755Cell39.leafHi ⟨9, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨9, by decide⟩ i)
      (CT755Cell39.leafHi ⟨9, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6910 (main, cell 39 pos 10): `deltaX > 0` on the leaf box. -/
theorem dxp_6910 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨10, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨10, by decide⟩ i)
      (CT755Cell39.leafHi ⟨10, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨10, by decide⟩ i)
      (CT755Cell39.leafHi ⟨10, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6911 (main, cell 39 pos 11): `deltaX > 0` on the leaf box. -/
theorem dxp_6911 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨11, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨11, by decide⟩ i)
      (CT755Cell39.leafHi ⟨11, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨11, by decide⟩ i)
      (CT755Cell39.leafHi ⟨11, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6912 (main, cell 39 pos 12): `deltaX > 0` on the leaf box. -/
theorem dxp_6912 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨12, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨12, by decide⟩ i)
      (CT755Cell39.leafHi ⟨12, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨12, by decide⟩ i)
      (CT755Cell39.leafHi ⟨12, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6913 (main, cell 39 pos 13): `deltaX > 0` on the leaf box. -/
theorem dxp_6913 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨13, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨13, by decide⟩ i)
      (CT755Cell39.leafHi ⟨13, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨13, by decide⟩ i)
      (CT755Cell39.leafHi ⟨13, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6914 (main, cell 39 pos 14): `deltaX > 0` on the leaf box. -/
theorem dxp_6914 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨14, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨14, by decide⟩ i)
      (CT755Cell39.leafHi ⟨14, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨14, by decide⟩ i)
      (CT755Cell39.leafHi ⟨14, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6915 (main, cell 39 pos 15): `deltaX > 0` on the leaf box. -/
theorem dxp_6915 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨15, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨15, by decide⟩ i)
      (CT755Cell39.leafHi ⟨15, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨15, by decide⟩ i)
      (CT755Cell39.leafHi ⟨15, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6916 (main, cell 39 pos 16): `deltaX > 0` on the leaf box. -/
theorem dxp_6916 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨16, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨16, by decide⟩ i)
      (CT755Cell39.leafHi ⟨16, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨16, by decide⟩ i)
      (CT755Cell39.leafHi ⟨16, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6917 (main, cell 39 pos 17): `deltaX > 0` on the leaf box. -/
theorem dxp_6917 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨17, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨17, by decide⟩ i)
      (CT755Cell39.leafHi ⟨17, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨17, by decide⟩ i)
      (CT755Cell39.leafHi ⟨17, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6918 (main, cell 39 pos 18): `deltaX > 0` on the leaf box. -/
theorem dxp_6918 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨18, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨18, by decide⟩ i)
      (CT755Cell39.leafHi ⟨18, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨18, by decide⟩ i)
      (CT755Cell39.leafHi ⟨18, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6919 (main, cell 39 pos 19): `deltaX > 0` on the leaf box. -/
theorem dxp_6919 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨19, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨19, by decide⟩ i)
      (CT755Cell39.leafHi ⟨19, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨19, by decide⟩ i)
      (CT755Cell39.leafHi ⟨19, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6920 (main, cell 39 pos 20): `deltaX > 0` on the leaf box. -/
theorem dxp_6920 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨20, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨20, by decide⟩ i)
      (CT755Cell39.leafHi ⟨20, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨20, by decide⟩ i)
      (CT755Cell39.leafHi ⟨20, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6921 (main, cell 39 pos 21): `deltaX > 0` on the leaf box. -/
theorem dxp_6921 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨21, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨21, by decide⟩ i)
      (CT755Cell39.leafHi ⟨21, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨21, by decide⟩ i)
      (CT755Cell39.leafHi ⟨21, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6922 (main, cell 39 pos 22): `deltaX > 0` on the leaf box. -/
theorem dxp_6922 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨22, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨22, by decide⟩ i)
      (CT755Cell39.leafHi ⟨22, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨22, by decide⟩ i)
      (CT755Cell39.leafHi ⟨22, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6923 (main, cell 39 pos 23): `deltaX > 0` on the leaf box. -/
theorem dxp_6923 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨23, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨23, by decide⟩ i)
      (CT755Cell39.leafHi ⟨23, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨23, by decide⟩ i)
      (CT755Cell39.leafHi ⟨23, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6924 (main, cell 39 pos 24): `deltaX > 0` on the leaf box. -/
theorem dxp_6924 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨24, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨24, by decide⟩ i)
      (CT755Cell39.leafHi ⟨24, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨24, by decide⟩ i)
      (CT755Cell39.leafHi ⟨24, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6925 (main, cell 39 pos 25): `deltaX > 0` on the leaf box. -/
theorem dxp_6925 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨25, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨25, by decide⟩ i)
      (CT755Cell39.leafHi ⟨25, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨25, by decide⟩ i)
      (CT755Cell39.leafHi ⟨25, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6926 (main, cell 39 pos 26): `deltaX > 0` on the leaf box. -/
theorem dxp_6926 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨26, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨26, by decide⟩ i)
      (CT755Cell39.leafHi ⟨26, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨26, by decide⟩ i)
      (CT755Cell39.leafHi ⟨26, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6927 (main, cell 39 pos 27): `deltaX > 0` on the leaf box. -/
theorem dxp_6927 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨27, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨27, by decide⟩ i)
      (CT755Cell39.leafHi ⟨27, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨27, by decide⟩ i)
      (CT755Cell39.leafHi ⟨27, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6928 (main, cell 39 pos 28): `deltaX > 0` on the leaf box. -/
theorem dxp_6928 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨28, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨28, by decide⟩ i)
      (CT755Cell39.leafHi ⟨28, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨28, by decide⟩ i)
      (CT755Cell39.leafHi ⟨28, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6929 (main, cell 39 pos 29): `deltaX > 0` on the leaf box. -/
theorem dxp_6929 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨29, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨29, by decide⟩ i)
      (CT755Cell39.leafHi ⟨29, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨29, by decide⟩ i)
      (CT755Cell39.leafHi ⟨29, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6930 (main, cell 39 pos 30): `deltaX > 0` on the leaf box. -/
theorem dxp_6930 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨30, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨30, by decide⟩ i)
      (CT755Cell39.leafHi ⟨30, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨30, by decide⟩ i)
      (CT755Cell39.leafHi ⟨30, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6931 (main, cell 39 pos 31): `deltaX > 0` on the leaf box. -/
theorem dxp_6931 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨31, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨31, by decide⟩ i)
      (CT755Cell39.leafHi ⟨31, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨31, by decide⟩ i)
      (CT755Cell39.leafHi ⟨31, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6932 (main, cell 39 pos 32): `deltaX > 0` on the leaf box. -/
theorem dxp_6932 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨32, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨32, by decide⟩ i)
      (CT755Cell39.leafHi ⟨32, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨32, by decide⟩ i)
      (CT755Cell39.leafHi ⟨32, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6933 (main, cell 39 pos 33): `deltaX > 0` on the leaf box. -/
theorem dxp_6933 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨33, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨33, by decide⟩ i)
      (CT755Cell39.leafHi ⟨33, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨33, by decide⟩ i)
      (CT755Cell39.leafHi ⟨33, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6934 (main, cell 39 pos 34): `deltaX > 0` on the leaf box. -/
theorem dxp_6934 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨34, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨34, by decide⟩ i)
      (CT755Cell39.leafHi ⟨34, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨34, by decide⟩ i)
      (CT755Cell39.leafHi ⟨34, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6935 (main, cell 39 pos 35): `deltaX > 0` on the leaf box. -/
theorem dxp_6935 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨35, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨35, by decide⟩ i)
      (CT755Cell39.leafHi ⟨35, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨35, by decide⟩ i)
      (CT755Cell39.leafHi ⟨35, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6937 (main, cell 39 pos 37): `deltaX > 0` on the leaf box. -/
theorem dxp_6937 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨37, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨37, by decide⟩ i)
      (CT755Cell39.leafHi ⟨37, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨37, by decide⟩ i)
      (CT755Cell39.leafHi ⟨37, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6938 (main, cell 39 pos 38): `deltaX > 0` on the leaf box. -/
theorem dxp_6938 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨38, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨38, by decide⟩ i)
      (CT755Cell39.leafHi ⟨38, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨38, by decide⟩ i)
      (CT755Cell39.leafHi ⟨38, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6939 (main, cell 39 pos 39): `deltaX > 0` on the leaf box. -/
theorem dxp_6939 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨39, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨39, by decide⟩ i)
      (CT755Cell39.leafHi ⟨39, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨39, by decide⟩ i)
      (CT755Cell39.leafHi ⟨39, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6940 (main, cell 39 pos 40): `deltaX > 0` on the leaf box. -/
theorem dxp_6940 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨40, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨40, by decide⟩ i)
      (CT755Cell39.leafHi ⟨40, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨40, by decide⟩ i)
      (CT755Cell39.leafHi ⟨40, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6941 (main, cell 39 pos 41): `deltaX > 0` on the leaf box. -/
theorem dxp_6941 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨41, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨41, by decide⟩ i)
      (CT755Cell39.leafHi ⟨41, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨41, by decide⟩ i)
      (CT755Cell39.leafHi ⟨41, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6942 (main, cell 39 pos 42): `deltaX > 0` on the leaf box. -/
theorem dxp_6942 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨42, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨42, by decide⟩ i)
      (CT755Cell39.leafHi ⟨42, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨42, by decide⟩ i)
      (CT755Cell39.leafHi ⟨42, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6943 (main, cell 39 pos 43): `deltaX > 0` on the leaf box. -/
theorem dxp_6943 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨43, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨43, by decide⟩ i)
      (CT755Cell39.leafHi ⟨43, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨43, by decide⟩ i)
      (CT755Cell39.leafHi ⟨43, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6944 (main, cell 39 pos 44): `deltaX > 0` on the leaf box. -/
theorem dxp_6944 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨44, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨44, by decide⟩ i)
      (CT755Cell39.leafHi ⟨44, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨44, by decide⟩ i)
      (CT755Cell39.leafHi ⟨44, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6945 (main, cell 39 pos 45): `deltaX > 0` on the leaf box. -/
theorem dxp_6945 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨45, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨45, by decide⟩ i)
      (CT755Cell39.leafHi ⟨45, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨45, by decide⟩ i)
      (CT755Cell39.leafHi ⟨45, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6947 (main, cell 39 pos 47): `deltaX > 0` on the leaf box. -/
theorem dxp_6947 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨47, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨47, by decide⟩ i)
      (CT755Cell39.leafHi ⟨47, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨47, by decide⟩ i)
      (CT755Cell39.leafHi ⟨47, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6948 (main, cell 39 pos 48): `deltaX > 0` on the leaf box. -/
theorem dxp_6948 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨48, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨48, by decide⟩ i)
      (CT755Cell39.leafHi ⟨48, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨48, by decide⟩ i)
      (CT755Cell39.leafHi ⟨48, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6949 (main, cell 39 pos 49): `deltaX > 0` on the leaf box. -/
theorem dxp_6949 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨49, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨49, by decide⟩ i)
      (CT755Cell39.leafHi ⟨49, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨49, by decide⟩ i)
      (CT755Cell39.leafHi ⟨49, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6950 (main, cell 39 pos 50): `deltaX > 0` on the leaf box. -/
theorem dxp_6950 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨50, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨50, by decide⟩ i)
      (CT755Cell39.leafHi ⟨50, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨50, by decide⟩ i)
      (CT755Cell39.leafHi ⟨50, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6951 (main, cell 39 pos 51): `deltaX > 0` on the leaf box. -/
theorem dxp_6951 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨51, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨51, by decide⟩ i)
      (CT755Cell39.leafHi ⟨51, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨51, by decide⟩ i)
      (CT755Cell39.leafHi ⟨51, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6952 (main, cell 39 pos 52): `deltaX > 0` on the leaf box. -/
theorem dxp_6952 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨52, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨52, by decide⟩ i)
      (CT755Cell39.leafHi ⟨52, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨52, by decide⟩ i)
      (CT755Cell39.leafHi ⟨52, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6953 (main, cell 39 pos 53): `deltaX > 0` on the leaf box. -/
theorem dxp_6953 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨53, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨53, by decide⟩ i)
      (CT755Cell39.leafHi ⟨53, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨53, by decide⟩ i)
      (CT755Cell39.leafHi ⟨53, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6954 (main, cell 39 pos 54): `deltaX > 0` on the leaf box. -/
theorem dxp_6954 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨54, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨54, by decide⟩ i)
      (CT755Cell39.leafHi ⟨54, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨54, by decide⟩ i)
      (CT755Cell39.leafHi ⟨54, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6955 (main, cell 39 pos 55): `deltaX > 0` on the leaf box. -/
theorem dxp_6955 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨55, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨55, by decide⟩ i)
      (CT755Cell39.leafHi ⟨55, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨55, by decide⟩ i)
      (CT755Cell39.leafHi ⟨55, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6956 (main, cell 39 pos 56): `deltaX > 0` on the leaf box. -/
theorem dxp_6956 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨56, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨56, by decide⟩ i)
      (CT755Cell39.leafHi ⟨56, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨56, by decide⟩ i)
      (CT755Cell39.leafHi ⟨56, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6957 (main, cell 39 pos 57): `deltaX > 0` on the leaf box. -/
theorem dxp_6957 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨57, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨57, by decide⟩ i)
      (CT755Cell39.leafHi ⟨57, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨57, by decide⟩ i)
      (CT755Cell39.leafHi ⟨57, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6958 (main, cell 39 pos 58): `deltaX > 0` on the leaf box. -/
theorem dxp_6958 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨58, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨58, by decide⟩ i)
      (CT755Cell39.leafHi ⟨58, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨58, by decide⟩ i)
      (CT755Cell39.leafHi ⟨58, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6959 (main, cell 39 pos 59): `deltaX > 0` on the leaf box. -/
theorem dxp_6959 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨59, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨59, by decide⟩ i)
      (CT755Cell39.leafHi ⟨59, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨59, by decide⟩ i)
      (CT755Cell39.leafHi ⟨59, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6960 (main, cell 39 pos 60): `deltaX > 0` on the leaf box. -/
theorem dxp_6960 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨60, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨60, by decide⟩ i)
      (CT755Cell39.leafHi ⟨60, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨60, by decide⟩ i)
      (CT755Cell39.leafHi ⟨60, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6961 (main, cell 39 pos 61): `deltaX > 0` on the leaf box. -/
theorem dxp_6961 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨61, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨61, by decide⟩ i)
      (CT755Cell39.leafHi ⟨61, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨61, by decide⟩ i)
      (CT755Cell39.leafHi ⟨61, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6962 (main, cell 39 pos 62): `deltaX > 0` on the leaf box. -/
theorem dxp_6962 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨62, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨62, by decide⟩ i)
      (CT755Cell39.leafHi ⟨62, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨62, by decide⟩ i)
      (CT755Cell39.leafHi ⟨62, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6963 (main, cell 39 pos 63): `deltaX > 0` on the leaf box. -/
theorem dxp_6963 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨63, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨63, by decide⟩ i)
      (CT755Cell39.leafHi ⟨63, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨63, by decide⟩ i)
      (CT755Cell39.leafHi ⟨63, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6964 (main, cell 39 pos 64): `deltaX > 0` on the leaf box. -/
theorem dxp_6964 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨64, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨64, by decide⟩ i)
      (CT755Cell39.leafHi ⟨64, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨64, by decide⟩ i)
      (CT755Cell39.leafHi ⟨64, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6965 (main, cell 39 pos 65): `deltaX > 0` on the leaf box. -/
theorem dxp_6965 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨65, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨65, by decide⟩ i)
      (CT755Cell39.leafHi ⟨65, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨65, by decide⟩ i)
      (CT755Cell39.leafHi ⟨65, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6966 (main, cell 39 pos 66): `deltaX > 0` on the leaf box. -/
theorem dxp_6966 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨66, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨66, by decide⟩ i)
      (CT755Cell39.leafHi ⟨66, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨66, by decide⟩ i)
      (CT755Cell39.leafHi ⟨66, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6967 (main, cell 39 pos 67): `deltaX > 0` on the leaf box. -/
theorem dxp_6967 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨67, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨67, by decide⟩ i)
      (CT755Cell39.leafHi ⟨67, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨67, by decide⟩ i)
      (CT755Cell39.leafHi ⟨67, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6968 (main, cell 39 pos 68): `deltaX > 0` on the leaf box. -/
theorem dxp_6968 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨68, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨68, by decide⟩ i)
      (CT755Cell39.leafHi ⟨68, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨68, by decide⟩ i)
      (CT755Cell39.leafHi ⟨68, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6969 (main, cell 39 pos 69): `deltaX > 0` on the leaf box. -/
theorem dxp_6969 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨69, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨69, by decide⟩ i)
      (CT755Cell39.leafHi ⟨69, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨69, by decide⟩ i)
      (CT755Cell39.leafHi ⟨69, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6971 (main, cell 39 pos 71): `deltaX > 0` on the leaf box. -/
theorem dxp_6971 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨71, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨71, by decide⟩ i)
      (CT755Cell39.leafHi ⟨71, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨71, by decide⟩ i)
      (CT755Cell39.leafHi ⟨71, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6973 (main, cell 39 pos 73): `deltaX > 0` on the leaf box. -/
theorem dxp_6973 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨73, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨73, by decide⟩ i)
      (CT755Cell39.leafHi ⟨73, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨73, by decide⟩ i)
      (CT755Cell39.leafHi ⟨73, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6974 (main, cell 39 pos 74): `deltaX > 0` on the leaf box. -/
theorem dxp_6974 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨74, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨74, by decide⟩ i)
      (CT755Cell39.leafHi ⟨74, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨74, by decide⟩ i)
      (CT755Cell39.leafHi ⟨74, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6976 (main, cell 39 pos 76): `deltaX > 0` on the leaf box. -/
theorem dxp_6976 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨76, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨76, by decide⟩ i)
      (CT755Cell39.leafHi ⟨76, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨76, by decide⟩ i)
      (CT755Cell39.leafHi ⟨76, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6977 (main, cell 39 pos 77): `deltaX > 0` on the leaf box. -/
theorem dxp_6977 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨77, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨77, by decide⟩ i)
      (CT755Cell39.leafHi ⟨77, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨77, by decide⟩ i)
      (CT755Cell39.leafHi ⟨77, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6979 (main, cell 39 pos 79): `deltaX > 0` on the leaf box. -/
theorem dxp_6979 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨79, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨79, by decide⟩ i)
      (CT755Cell39.leafHi ⟨79, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨79, by decide⟩ i)
      (CT755Cell39.leafHi ⟨79, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6980 (main, cell 39 pos 80): `deltaX > 0` on the leaf box. -/
theorem dxp_6980 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨80, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨80, by decide⟩ i)
      (CT755Cell39.leafHi ⟨80, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨80, by decide⟩ i)
      (CT755Cell39.leafHi ⟨80, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6981 (main, cell 39 pos 81): `deltaX > 0` on the leaf box. -/
theorem dxp_6981 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨81, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨81, by decide⟩ i)
      (CT755Cell39.leafHi ⟨81, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨81, by decide⟩ i)
      (CT755Cell39.leafHi ⟨81, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6982 (main, cell 39 pos 82): `deltaX > 0` on the leaf box. -/
theorem dxp_6982 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨82, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨82, by decide⟩ i)
      (CT755Cell39.leafHi ⟨82, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨82, by decide⟩ i)
      (CT755Cell39.leafHi ⟨82, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6983 (main, cell 39 pos 83): `deltaX > 0` on the leaf box. -/
theorem dxp_6983 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨83, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨83, by decide⟩ i)
      (CT755Cell39.leafHi ⟨83, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨83, by decide⟩ i)
      (CT755Cell39.leafHi ⟨83, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6984 (main, cell 39 pos 84): `deltaX > 0` on the leaf box. -/
theorem dxp_6984 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨84, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨84, by decide⟩ i)
      (CT755Cell39.leafHi ⟨84, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨84, by decide⟩ i)
      (CT755Cell39.leafHi ⟨84, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6986 (main, cell 39 pos 86): `deltaX > 0` on the leaf box. -/
theorem dxp_6986 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨86, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨86, by decide⟩ i)
      (CT755Cell39.leafHi ⟨86, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨86, by decide⟩ i)
      (CT755Cell39.leafHi ⟨86, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6988 (main, cell 39 pos 88): `deltaX > 0` on the leaf box. -/
theorem dxp_6988 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨88, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨88, by decide⟩ i)
      (CT755Cell39.leafHi ⟨88, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨88, by decide⟩ i)
      (CT755Cell39.leafHi ⟨88, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6989 (main, cell 39 pos 89): `deltaX > 0` on the leaf box. -/
theorem dxp_6989 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨89, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨89, by decide⟩ i)
      (CT755Cell39.leafHi ⟨89, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨89, by decide⟩ i)
      (CT755Cell39.leafHi ⟨89, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6990 (main, cell 39 pos 90): `deltaX > 0` on the leaf box. -/
theorem dxp_6990 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨90, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨90, by decide⟩ i)
      (CT755Cell39.leafHi ⟨90, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨90, by decide⟩ i)
      (CT755Cell39.leafHi ⟨90, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6991 (main, cell 39 pos 91): `deltaX > 0` on the leaf box. -/
theorem dxp_6991 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨91, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨91, by decide⟩ i)
      (CT755Cell39.leafHi ⟨91, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨91, by decide⟩ i)
      (CT755Cell39.leafHi ⟨91, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6992 (main, cell 39 pos 92): `deltaX > 0` on the leaf box. -/
theorem dxp_6992 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨92, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨92, by decide⟩ i)
      (CT755Cell39.leafHi ⟨92, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨92, by decide⟩ i)
      (CT755Cell39.leafHi ⟨92, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6994 (main, cell 39 pos 94): `deltaX > 0` on the leaf box. -/
theorem dxp_6994 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨94, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨94, by decide⟩ i)
      (CT755Cell39.leafHi ⟨94, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨94, by decide⟩ i)
      (CT755Cell39.leafHi ⟨94, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6996 (main, cell 39 pos 96): `deltaX > 0` on the leaf box. -/
theorem dxp_6996 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨96, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨96, by decide⟩ i)
      (CT755Cell39.leafHi ⟨96, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨96, by decide⟩ i)
      (CT755Cell39.leafHi ⟨96, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6997 (main, cell 39 pos 97): `deltaX > 0` on the leaf box. -/
theorem dxp_6997 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨97, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨97, by decide⟩ i)
      (CT755Cell39.leafHi ⟨97, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨97, by decide⟩ i)
      (CT755Cell39.leafHi ⟨97, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6998 (main, cell 39 pos 98): `deltaX > 0` on the leaf box. -/
theorem dxp_6998 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨98, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨98, by decide⟩ i)
      (CT755Cell39.leafHi ⟨98, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨98, by decide⟩ i)
      (CT755Cell39.leafHi ⟨98, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6999 (main, cell 39 pos 99): `deltaX > 0` on the leaf box. -/
theorem dxp_6999 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨99, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨99, by decide⟩ i)
      (CT755Cell39.leafHi ⟨99, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨99, by decide⟩ i)
      (CT755Cell39.leafHi ⟨99, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7000 (main, cell 39 pos 100): `deltaX > 0` on the leaf box. -/
theorem dxp_7000 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨100, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨100, by decide⟩ i)
      (CT755Cell39.leafHi ⟨100, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨100, by decide⟩ i)
      (CT755Cell39.leafHi ⟨100, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7001 (main, cell 39 pos 101): `deltaX > 0` on the leaf box. -/
theorem dxp_7001 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨101, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨101, by decide⟩ i)
      (CT755Cell39.leafHi ⟨101, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨101, by decide⟩ i)
      (CT755Cell39.leafHi ⟨101, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7002 (main, cell 39 pos 102): `deltaX > 0` on the leaf box. -/
theorem dxp_7002 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨102, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨102, by decide⟩ i)
      (CT755Cell39.leafHi ⟨102, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨102, by decide⟩ i)
      (CT755Cell39.leafHi ⟨102, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7003 (main, cell 39 pos 103): `deltaX > 0` on the leaf box. -/
theorem dxp_7003 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨103, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨103, by decide⟩ i)
      (CT755Cell39.leafHi ⟨103, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨103, by decide⟩ i)
      (CT755Cell39.leafHi ⟨103, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7004 (main, cell 39 pos 104): `deltaX > 0` on the leaf box. -/
theorem dxp_7004 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨104, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨104, by decide⟩ i)
      (CT755Cell39.leafHi ⟨104, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨104, by decide⟩ i)
      (CT755Cell39.leafHi ⟨104, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7005 (main, cell 39 pos 105): `deltaX > 0` on the leaf box. -/
theorem dxp_7005 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨105, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨105, by decide⟩ i)
      (CT755Cell39.leafHi ⟨105, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨105, by decide⟩ i)
      (CT755Cell39.leafHi ⟨105, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7006 (main, cell 39 pos 106): `deltaX > 0` on the leaf box. -/
theorem dxp_7006 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨106, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨106, by decide⟩ i)
      (CT755Cell39.leafHi ⟨106, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨106, by decide⟩ i)
      (CT755Cell39.leafHi ⟨106, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7007 (main, cell 39 pos 107): `deltaX > 0` on the leaf box. -/
theorem dxp_7007 (x : Fin 6 → ℝ)
    (hx : (CT755Cell39.leafB ⟨107, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell39.leafLo ⟨107, by decide⟩ i)
      (CT755Cell39.leafHi ⟨107, by decide⟩ i))
    (fun i => halfQ (CT755Cell39.leafLo ⟨107, by decide⟩ i)
      (CT755Cell39.leafHi ⟨107, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- The cell leaves as one dispatch. -/
theorem all_leaves (j : Fin 108) : ∀ x : Fin 6 → ℝ,
    (CT755Cell39.leafB j).mem x → SB755.P x := by
  intro x hx
  fin_cases j
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨0, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨0, by decide⟩ i)
        (hx i).1)
      (dxp_6900 x hx)
      (P2LmainB145.L6900.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨1, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨1, by decide⟩ i)
        (hx i).1)
      (dxp_6901 x hx)
      (P2LmainB145.L6901.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨2, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨2, by decide⟩ i)
        (hx i).1)
      (dxp_6902 x hx)
      (P2LmainB145.L6902.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨3, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨3, by decide⟩ i)
        (hx i).1)
      (dxp_6903 x hx)
      (P2LmainB145.L6903.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨4, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨4, by decide⟩ i)
        (hx i).1)
      (dxp_6904 x hx)
      (P2LmainB145.L6904.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨5, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨5, by decide⟩ i)
        (hx i).1)
      (dxp_6905 x hx)
      (P2LmainB145.L6905.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨6, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨6, by decide⟩ i)
        (hx i).1)
      (dxp_6906 x hx)
      (P2LmainB145.L6906.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨7, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨7, by decide⟩ i)
        (hx i).1)
      (dxp_6907 x hx)
      (P2LmainB145.L6907.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨8, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨8, by decide⟩ i)
        (hx i).1)
      (dxp_6908 x hx)
      (P2LmainB145.L6908.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨9, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨9, by decide⟩ i)
        (hx i).1)
      (dxp_6909 x hx)
      (P2LmainB145.L6909.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨10, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨10, by decide⟩ i)
        (hx i).1)
      (dxp_6910 x hx)
      (P2LmainB145.L6910.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨11, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨11, by decide⟩ i)
        (hx i).1)
      (dxp_6911 x hx)
      (P2LmainB145.L6911.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨12, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨12, by decide⟩ i)
        (hx i).1)
      (dxp_6912 x hx)
      (P2LmainB145.L6912.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨13, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨13, by decide⟩ i)
        (hx i).1)
      (dxp_6913 x hx)
      (P2LmainB145.L6913.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨14, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨14, by decide⟩ i)
        (hx i).1)
      (dxp_6914 x hx)
      (P2LmainB145.L6914.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨15, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨15, by decide⟩ i)
        (hx i).1)
      (dxp_6915 x hx)
      (P2LmainB145.L6915.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨16, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨16, by decide⟩ i)
        (hx i).1)
      (dxp_6916 x hx)
      (P2LmainB145.L6916.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨17, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨17, by decide⟩ i)
        (hx i).1)
      (dxp_6917 x hx)
      (P2LmainB145.L6917.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨18, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨18, by decide⟩ i)
        (hx i).1)
      (dxp_6918 x hx)
      (P2LmainB145.L6918.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨19, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨19, by decide⟩ i)
        (hx i).1)
      (dxp_6919 x hx)
      (P2LmainB146.L6919.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨20, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨20, by decide⟩ i)
        (hx i).1)
      (dxp_6920 x hx)
      (P2LmainB146.L6920.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨21, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨21, by decide⟩ i)
        (hx i).1)
      (dxp_6921 x hx)
      (P2LmainB146.L6921.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨22, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨22, by decide⟩ i)
        (hx i).1)
      (dxp_6922 x hx)
      (P2LmainB146.L6922.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨23, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨23, by decide⟩ i)
        (hx i).1)
      (dxp_6923 x hx)
      (P2LmainB146.L6923.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨24, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨24, by decide⟩ i)
        (hx i).1)
      (dxp_6924 x hx)
      (P2LmainB146.L6924.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨25, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨25, by decide⟩ i)
        (hx i).1)
      (dxp_6925 x hx)
      (P2LmainB146.L6925.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨26, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨26, by decide⟩ i)
        (hx i).1)
      (dxp_6926 x hx)
      (P2LmainB146.L6926.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨27, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨27, by decide⟩ i)
        (hx i).1)
      (dxp_6927 x hx)
      (P2LmainB146.L6927.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨28, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨28, by decide⟩ i)
        (hx i).1)
      (dxp_6928 x hx)
      (P2LmainB146.L6928.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨29, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨29, by decide⟩ i)
        (hx i).1)
      (dxp_6929 x hx)
      (P2LmainB146.L6929.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨30, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨30, by decide⟩ i)
        (hx i).1)
      (dxp_6930 x hx)
      (P2LmainB146.L6930.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨31, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨31, by decide⟩ i)
        (hx i).1)
      (dxp_6931 x hx)
      (P2LmainB146.L6931.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨32, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨32, by decide⟩ i)
        (hx i).1)
      (dxp_6932 x hx)
      (P2LmainB146.L6932.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨33, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨33, by decide⟩ i)
        (hx i).1)
      (dxp_6933 x hx)
      (P2LmainB146.L6933.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨34, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨34, by decide⟩ i)
        (hx i).1)
      (dxp_6934 x hx)
      (P2LmainB146.L6934.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨35, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨35, by decide⟩ i)
        (hx i).1)
      (dxp_6935 x hx)
      (P2LmainB146.L6935.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨36, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨36, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B11.L6936.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨37, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨37, by decide⟩ i)
        (hx i).1)
      (dxp_6937 x hx)
      (P2LmainB146.L6937.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨38, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨38, by decide⟩ i)
        (hx i).1)
      (dxp_6938 x hx)
      (P2LmainB146.L6938.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨39, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨39, by decide⟩ i)
        (hx i).1)
      (dxp_6939 x hx)
      (P2LmainB146.L6939.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨40, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨40, by decide⟩ i)
        (hx i).1)
      (dxp_6940 x hx)
      (P2LmainB146.L6940.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨41, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨41, by decide⟩ i)
        (hx i).1)
      (dxp_6941 x hx)
      (P2LmainB146.L6941.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨42, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨42, by decide⟩ i)
        (hx i).1)
      (dxp_6942 x hx)
      (P2LmainB146.L6942.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨43, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨43, by decide⟩ i)
        (hx i).1)
      (dxp_6943 x hx)
      (P2LmainB146.L6943.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨44, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨44, by decide⟩ i)
        (hx i).1)
      (dxp_6944 x hx)
      (P2LmainB146.L6944.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨45, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨45, by decide⟩ i)
        (hx i).1)
      (dxp_6945 x hx)
      (P2LmainB147.L6945.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B3.L6946.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨47, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨47, by decide⟩ i)
        (hx i).1)
      (dxp_6947 x hx)
      (P2LmainB147.L6947.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨48, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨48, by decide⟩ i)
        (hx i).1)
      (dxp_6948 x hx)
      (P2LmainB147.L6948.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨49, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨49, by decide⟩ i)
        (hx i).1)
      (dxp_6949 x hx)
      (P2LmainB147.L6949.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨50, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨50, by decide⟩ i)
        (hx i).1)
      (dxp_6950 x hx)
      (P2LmainB147.L6950.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨51, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨51, by decide⟩ i)
        (hx i).1)
      (dxp_6951 x hx)
      (P2LmainB147.L6951.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨52, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨52, by decide⟩ i)
        (hx i).1)
      (dxp_6952 x hx)
      (P2LmainB147.L6952.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨53, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨53, by decide⟩ i)
        (hx i).1)
      (dxp_6953 x hx)
      (P2LmainB147.L6953.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨54, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨54, by decide⟩ i)
        (hx i).1)
      (dxp_6954 x hx)
      (P2LmainB147.L6954.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨55, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨55, by decide⟩ i)
        (hx i).1)
      (dxp_6955 x hx)
      (P2LmainB147.L6955.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨56, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨56, by decide⟩ i)
        (hx i).1)
      (dxp_6956 x hx)
      (P2LmainB147.L6956.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨57, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨57, by decide⟩ i)
        (hx i).1)
      (dxp_6957 x hx)
      (P2LmainB147.L6957.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨58, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨58, by decide⟩ i)
        (hx i).1)
      (dxp_6958 x hx)
      (P2LmainB147.L6958.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨59, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨59, by decide⟩ i)
        (hx i).1)
      (dxp_6959 x hx)
      (P2LmainB147.L6959.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨60, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨60, by decide⟩ i)
        (hx i).1)
      (dxp_6960 x hx)
      (P2LmainB147.L6960.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨61, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨61, by decide⟩ i)
        (hx i).1)
      (dxp_6961 x hx)
      (P2LmainB147.L6961.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨62, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨62, by decide⟩ i)
        (hx i).1)
      (dxp_6962 x hx)
      (P2LmainB147.L6962.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨63, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨63, by decide⟩ i)
        (hx i).1)
      (dxp_6963 x hx)
      (P2LmainB147.L6963.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨64, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨64, by decide⟩ i)
        (hx i).1)
      (dxp_6964 x hx)
      (P2LmainB147.L6964.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨65, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨65, by decide⟩ i)
        (hx i).1)
      (dxp_6965 x hx)
      (P2LmainB147.L6965.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨66, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨66, by decide⟩ i)
        (hx i).1)
      (dxp_6966 x hx)
      (P2LmainB147.L6966.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨67, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨67, by decide⟩ i)
        (hx i).1)
      (dxp_6967 x hx)
      (P2LmainB147.L6967.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨68, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨68, by decide⟩ i)
        (hx i).1)
      (dxp_6968 x hx)
      (P2LmainB147.L6968.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨69, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨69, by decide⟩ i)
        (hx i).1)
      (dxp_6969 x hx)
      (P2LmainB147.L6969.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B3.L6970.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨71, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨71, by decide⟩ i)
        (hx i).1)
      (dxp_6971 x hx)
      (P2LmainB147.L6971.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B3.L6972.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨73, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨73, by decide⟩ i)
        (hx i).1)
      (dxp_6973 x hx)
      (P2LmainB148.L6973.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨74, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨74, by decide⟩ i)
        (hx i).1)
      (dxp_6974 x hx)
      (P2LmainB148.L6974.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B3.L6975.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨76, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨76, by decide⟩ i)
        (hx i).1)
      (dxp_6976 x hx)
      (P2LmainB148.L6976.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨77, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨77, by decide⟩ i)
        (hx i).1)
      (dxp_6977 x hx)
      (P2LmainB148.L6977.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B3.L6978.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨79, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨79, by decide⟩ i)
        (hx i).1)
      (dxp_6979 x hx)
      (P2LmainB148.L6979.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨80, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨80, by decide⟩ i)
        (hx i).1)
      (dxp_6980 x hx)
      (P2LmainB148.L6980.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨81, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨81, by decide⟩ i)
        (hx i).1)
      (dxp_6981 x hx)
      (P2LmainB148.L6981.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨82, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨82, by decide⟩ i)
        (hx i).1)
      (dxp_6982 x hx)
      (P2LmainB148.L6982.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨83, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨83, by decide⟩ i)
        (hx i).1)
      (dxp_6983 x hx)
      (P2LmainB148.L6983.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨84, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨84, by decide⟩ i)
        (hx i).1)
      (dxp_6984 x hx)
      (P2LmainB148.L6984.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨85, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨85, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B11.L6985.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨86, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨86, by decide⟩ i)
        (hx i).1)
      (dxp_6986 x hx)
      (P2LmainB148.L6986.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨87, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨87, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B11.L6987.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨88, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨88, by decide⟩ i)
        (hx i).1)
      (dxp_6988 x hx)
      (P2LmainB148.L6988.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨89, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨89, by decide⟩ i)
        (hx i).1)
      (dxp_6989 x hx)
      (P2LmainB148.L6989.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨90, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨90, by decide⟩ i)
        (hx i).1)
      (dxp_6990 x hx)
      (P2LmainB148.L6990.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨91, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨91, by decide⟩ i)
        (hx i).1)
      (dxp_6991 x hx)
      (P2LmainB148.L6991.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨92, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨92, by decide⟩ i)
        (hx i).1)
      (dxp_6992 x hx)
      (P2LmainB148.L6992.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨93, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨93, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B11.L6993.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨94, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨94, by decide⟩ i)
        (hx i).1)
      (dxp_6994 x hx)
      (P2LmainB148.L6994.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨95, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨95, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B11.L6995.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨96, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨96, by decide⟩ i)
        (hx i).1)
      (dxp_6996 x hx)
      (P2LmainB148.L6996.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨97, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨97, by decide⟩ i)
        (hx i).1)
      (dxp_6997 x hx)
      (P2LmainB148.L6997.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨98, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨98, by decide⟩ i)
        (hx i).1)
      (dxp_6998 x hx)
      (P2LmainB148.L6998.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨99, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨99, by decide⟩ i)
        (hx i).1)
      (dxp_6999 x hx)
      (P2LmainB148.L6999.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨100, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨100, by decide⟩ i)
        (hx i).1)
      (dxp_7000 x hx)
      (P2LmainB148.L7000.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨101, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨101, by decide⟩ i)
        (hx i).1)
      (dxp_7001 x hx)
      (P2LmainB148.L7001.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨102, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨102, by decide⟩ i)
        (hx i).1)
      (dxp_7002 x hx)
      (P2LmainB148.L7002.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨103, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨103, by decide⟩ i)
        (hx i).1)
      (dxp_7003 x hx)
      (P2LmainB148.L7003.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨104, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨104, by decide⟩ i)
        (hx i).1)
      (dxp_7004 x hx)
      (P2LmainB149.L7004.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨105, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨105, by decide⟩ i)
        (hx i).1)
      (dxp_7005 x hx)
      (P2LmainB149.L7005.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨106, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨106, by decide⟩ i)
        (hx i).1)
      (dxp_7006 x hx)
      (P2LmainB149.L7006.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell39.leafLo ⟨107, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨107, by decide⟩ i)
        (hx i).1)
      (dxp_7007 x hx)
      (P2LmainB149.L7007.target_pos x hx)

/-- **Cell cover**: the whole cell box satisfies the cover predicate. -/
theorem cell_cover (x : Fin 6 → ℝ) (hx : (SB755.cellBox 39).mem x) :
    SB755.P x :=
  CT755Cell39.coverTree_covers (fun j => all_leaves j) x hx

end

#print axioms cell_cover

end RT755Cell39
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
