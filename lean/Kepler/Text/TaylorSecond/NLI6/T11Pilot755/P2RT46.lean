/-
P2RT46 — lane `t11-222-land-w1` (2026-12-06).

Cell 46: 73 leaves (main:73).
Per-leaf disjunct dispatch + the cell cover through `CT755Cell46.coverTree`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.DeltaXTaylor
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Disj
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB172
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB173
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB174
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB175

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot755
namespace RT755Cell46

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero toQ_lt toQ_dZero)

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section

/-- Every cell leaf box has a strictly positive lower corner. -/
theorem leafLo_pos (j : Fin 73) (i : Fin 6) :
    (0 : ℚ) < ((CT755Cell46.leafLo j i).toQ) := by
  have h : (dZero.lt (CT755Cell46.leafLo j i)) = true := by
    revert j i
    decide +kernel
  have h2 := (toQ_lt dZero (CT755Cell46.leafLo j i)).mp h
  rwa [toQ_dZero] at h2

/-- Leaf 7902 (main, cell 46 pos 0): `deltaX > 0` on the leaf box. -/
theorem dxp_7902 (x : Fin 6 → ℝ)
    (hx : (CT755Cell46.leafB ⟨0, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell46.leafLo ⟨0, by decide⟩ i)
      (CT755Cell46.leafHi ⟨0, by decide⟩ i))
    (fun i => halfQ (CT755Cell46.leafLo ⟨0, by decide⟩ i)
      (CT755Cell46.leafHi ⟨0, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7903 (main, cell 46 pos 1): `deltaX > 0` on the leaf box. -/
theorem dxp_7903 (x : Fin 6 → ℝ)
    (hx : (CT755Cell46.leafB ⟨1, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell46.leafLo ⟨1, by decide⟩ i)
      (CT755Cell46.leafHi ⟨1, by decide⟩ i))
    (fun i => halfQ (CT755Cell46.leafLo ⟨1, by decide⟩ i)
      (CT755Cell46.leafHi ⟨1, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7904 (main, cell 46 pos 2): `deltaX > 0` on the leaf box. -/
theorem dxp_7904 (x : Fin 6 → ℝ)
    (hx : (CT755Cell46.leafB ⟨2, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell46.leafLo ⟨2, by decide⟩ i)
      (CT755Cell46.leafHi ⟨2, by decide⟩ i))
    (fun i => halfQ (CT755Cell46.leafLo ⟨2, by decide⟩ i)
      (CT755Cell46.leafHi ⟨2, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7905 (main, cell 46 pos 3): `deltaX > 0` on the leaf box. -/
theorem dxp_7905 (x : Fin 6 → ℝ)
    (hx : (CT755Cell46.leafB ⟨3, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell46.leafLo ⟨3, by decide⟩ i)
      (CT755Cell46.leafHi ⟨3, by decide⟩ i))
    (fun i => halfQ (CT755Cell46.leafLo ⟨3, by decide⟩ i)
      (CT755Cell46.leafHi ⟨3, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7906 (main, cell 46 pos 4): `deltaX > 0` on the leaf box. -/
theorem dxp_7906 (x : Fin 6 → ℝ)
    (hx : (CT755Cell46.leafB ⟨4, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell46.leafLo ⟨4, by decide⟩ i)
      (CT755Cell46.leafHi ⟨4, by decide⟩ i))
    (fun i => halfQ (CT755Cell46.leafLo ⟨4, by decide⟩ i)
      (CT755Cell46.leafHi ⟨4, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7907 (main, cell 46 pos 5): `deltaX > 0` on the leaf box. -/
theorem dxp_7907 (x : Fin 6 → ℝ)
    (hx : (CT755Cell46.leafB ⟨5, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell46.leafLo ⟨5, by decide⟩ i)
      (CT755Cell46.leafHi ⟨5, by decide⟩ i))
    (fun i => halfQ (CT755Cell46.leafLo ⟨5, by decide⟩ i)
      (CT755Cell46.leafHi ⟨5, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7908 (main, cell 46 pos 6): `deltaX > 0` on the leaf box. -/
theorem dxp_7908 (x : Fin 6 → ℝ)
    (hx : (CT755Cell46.leafB ⟨6, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell46.leafLo ⟨6, by decide⟩ i)
      (CT755Cell46.leafHi ⟨6, by decide⟩ i))
    (fun i => halfQ (CT755Cell46.leafLo ⟨6, by decide⟩ i)
      (CT755Cell46.leafHi ⟨6, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7909 (main, cell 46 pos 7): `deltaX > 0` on the leaf box. -/
theorem dxp_7909 (x : Fin 6 → ℝ)
    (hx : (CT755Cell46.leafB ⟨7, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell46.leafLo ⟨7, by decide⟩ i)
      (CT755Cell46.leafHi ⟨7, by decide⟩ i))
    (fun i => halfQ (CT755Cell46.leafLo ⟨7, by decide⟩ i)
      (CT755Cell46.leafHi ⟨7, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7910 (main, cell 46 pos 8): `deltaX > 0` on the leaf box. -/
theorem dxp_7910 (x : Fin 6 → ℝ)
    (hx : (CT755Cell46.leafB ⟨8, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell46.leafLo ⟨8, by decide⟩ i)
      (CT755Cell46.leafHi ⟨8, by decide⟩ i))
    (fun i => halfQ (CT755Cell46.leafLo ⟨8, by decide⟩ i)
      (CT755Cell46.leafHi ⟨8, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7911 (main, cell 46 pos 9): `deltaX > 0` on the leaf box. -/
theorem dxp_7911 (x : Fin 6 → ℝ)
    (hx : (CT755Cell46.leafB ⟨9, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell46.leafLo ⟨9, by decide⟩ i)
      (CT755Cell46.leafHi ⟨9, by decide⟩ i))
    (fun i => halfQ (CT755Cell46.leafLo ⟨9, by decide⟩ i)
      (CT755Cell46.leafHi ⟨9, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7912 (main, cell 46 pos 10): `deltaX > 0` on the leaf box. -/
theorem dxp_7912 (x : Fin 6 → ℝ)
    (hx : (CT755Cell46.leafB ⟨10, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell46.leafLo ⟨10, by decide⟩ i)
      (CT755Cell46.leafHi ⟨10, by decide⟩ i))
    (fun i => halfQ (CT755Cell46.leafLo ⟨10, by decide⟩ i)
      (CT755Cell46.leafHi ⟨10, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7913 (main, cell 46 pos 11): `deltaX > 0` on the leaf box. -/
theorem dxp_7913 (x : Fin 6 → ℝ)
    (hx : (CT755Cell46.leafB ⟨11, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell46.leafLo ⟨11, by decide⟩ i)
      (CT755Cell46.leafHi ⟨11, by decide⟩ i))
    (fun i => halfQ (CT755Cell46.leafLo ⟨11, by decide⟩ i)
      (CT755Cell46.leafHi ⟨11, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7914 (main, cell 46 pos 12): `deltaX > 0` on the leaf box. -/
theorem dxp_7914 (x : Fin 6 → ℝ)
    (hx : (CT755Cell46.leafB ⟨12, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell46.leafLo ⟨12, by decide⟩ i)
      (CT755Cell46.leafHi ⟨12, by decide⟩ i))
    (fun i => halfQ (CT755Cell46.leafLo ⟨12, by decide⟩ i)
      (CT755Cell46.leafHi ⟨12, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7915 (main, cell 46 pos 13): `deltaX > 0` on the leaf box. -/
theorem dxp_7915 (x : Fin 6 → ℝ)
    (hx : (CT755Cell46.leafB ⟨13, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell46.leafLo ⟨13, by decide⟩ i)
      (CT755Cell46.leafHi ⟨13, by decide⟩ i))
    (fun i => halfQ (CT755Cell46.leafLo ⟨13, by decide⟩ i)
      (CT755Cell46.leafHi ⟨13, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7916 (main, cell 46 pos 14): `deltaX > 0` on the leaf box. -/
theorem dxp_7916 (x : Fin 6 → ℝ)
    (hx : (CT755Cell46.leafB ⟨14, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell46.leafLo ⟨14, by decide⟩ i)
      (CT755Cell46.leafHi ⟨14, by decide⟩ i))
    (fun i => halfQ (CT755Cell46.leafLo ⟨14, by decide⟩ i)
      (CT755Cell46.leafHi ⟨14, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7917 (main, cell 46 pos 15): `deltaX > 0` on the leaf box. -/
theorem dxp_7917 (x : Fin 6 → ℝ)
    (hx : (CT755Cell46.leafB ⟨15, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell46.leafLo ⟨15, by decide⟩ i)
      (CT755Cell46.leafHi ⟨15, by decide⟩ i))
    (fun i => halfQ (CT755Cell46.leafLo ⟨15, by decide⟩ i)
      (CT755Cell46.leafHi ⟨15, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7918 (main, cell 46 pos 16): `deltaX > 0` on the leaf box. -/
theorem dxp_7918 (x : Fin 6 → ℝ)
    (hx : (CT755Cell46.leafB ⟨16, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell46.leafLo ⟨16, by decide⟩ i)
      (CT755Cell46.leafHi ⟨16, by decide⟩ i))
    (fun i => halfQ (CT755Cell46.leafLo ⟨16, by decide⟩ i)
      (CT755Cell46.leafHi ⟨16, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7919 (main, cell 46 pos 17): `deltaX > 0` on the leaf box. -/
theorem dxp_7919 (x : Fin 6 → ℝ)
    (hx : (CT755Cell46.leafB ⟨17, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell46.leafLo ⟨17, by decide⟩ i)
      (CT755Cell46.leafHi ⟨17, by decide⟩ i))
    (fun i => halfQ (CT755Cell46.leafLo ⟨17, by decide⟩ i)
      (CT755Cell46.leafHi ⟨17, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7920 (main, cell 46 pos 18): `deltaX > 0` on the leaf box. -/
theorem dxp_7920 (x : Fin 6 → ℝ)
    (hx : (CT755Cell46.leafB ⟨18, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell46.leafLo ⟨18, by decide⟩ i)
      (CT755Cell46.leafHi ⟨18, by decide⟩ i))
    (fun i => halfQ (CT755Cell46.leafLo ⟨18, by decide⟩ i)
      (CT755Cell46.leafHi ⟨18, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7921 (main, cell 46 pos 19): `deltaX > 0` on the leaf box. -/
theorem dxp_7921 (x : Fin 6 → ℝ)
    (hx : (CT755Cell46.leafB ⟨19, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell46.leafLo ⟨19, by decide⟩ i)
      (CT755Cell46.leafHi ⟨19, by decide⟩ i))
    (fun i => halfQ (CT755Cell46.leafLo ⟨19, by decide⟩ i)
      (CT755Cell46.leafHi ⟨19, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7922 (main, cell 46 pos 20): `deltaX > 0` on the leaf box. -/
theorem dxp_7922 (x : Fin 6 → ℝ)
    (hx : (CT755Cell46.leafB ⟨20, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell46.leafLo ⟨20, by decide⟩ i)
      (CT755Cell46.leafHi ⟨20, by decide⟩ i))
    (fun i => halfQ (CT755Cell46.leafLo ⟨20, by decide⟩ i)
      (CT755Cell46.leafHi ⟨20, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7923 (main, cell 46 pos 21): `deltaX > 0` on the leaf box. -/
theorem dxp_7923 (x : Fin 6 → ℝ)
    (hx : (CT755Cell46.leafB ⟨21, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell46.leafLo ⟨21, by decide⟩ i)
      (CT755Cell46.leafHi ⟨21, by decide⟩ i))
    (fun i => halfQ (CT755Cell46.leafLo ⟨21, by decide⟩ i)
      (CT755Cell46.leafHi ⟨21, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7924 (main, cell 46 pos 22): `deltaX > 0` on the leaf box. -/
theorem dxp_7924 (x : Fin 6 → ℝ)
    (hx : (CT755Cell46.leafB ⟨22, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell46.leafLo ⟨22, by decide⟩ i)
      (CT755Cell46.leafHi ⟨22, by decide⟩ i))
    (fun i => halfQ (CT755Cell46.leafLo ⟨22, by decide⟩ i)
      (CT755Cell46.leafHi ⟨22, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7925 (main, cell 46 pos 23): `deltaX > 0` on the leaf box. -/
theorem dxp_7925 (x : Fin 6 → ℝ)
    (hx : (CT755Cell46.leafB ⟨23, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell46.leafLo ⟨23, by decide⟩ i)
      (CT755Cell46.leafHi ⟨23, by decide⟩ i))
    (fun i => halfQ (CT755Cell46.leafLo ⟨23, by decide⟩ i)
      (CT755Cell46.leafHi ⟨23, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7926 (main, cell 46 pos 24): `deltaX > 0` on the leaf box. -/
theorem dxp_7926 (x : Fin 6 → ℝ)
    (hx : (CT755Cell46.leafB ⟨24, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell46.leafLo ⟨24, by decide⟩ i)
      (CT755Cell46.leafHi ⟨24, by decide⟩ i))
    (fun i => halfQ (CT755Cell46.leafLo ⟨24, by decide⟩ i)
      (CT755Cell46.leafHi ⟨24, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7927 (main, cell 46 pos 25): `deltaX > 0` on the leaf box. -/
theorem dxp_7927 (x : Fin 6 → ℝ)
    (hx : (CT755Cell46.leafB ⟨25, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell46.leafLo ⟨25, by decide⟩ i)
      (CT755Cell46.leafHi ⟨25, by decide⟩ i))
    (fun i => halfQ (CT755Cell46.leafLo ⟨25, by decide⟩ i)
      (CT755Cell46.leafHi ⟨25, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7928 (main, cell 46 pos 26): `deltaX > 0` on the leaf box. -/
theorem dxp_7928 (x : Fin 6 → ℝ)
    (hx : (CT755Cell46.leafB ⟨26, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell46.leafLo ⟨26, by decide⟩ i)
      (CT755Cell46.leafHi ⟨26, by decide⟩ i))
    (fun i => halfQ (CT755Cell46.leafLo ⟨26, by decide⟩ i)
      (CT755Cell46.leafHi ⟨26, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7929 (main, cell 46 pos 27): `deltaX > 0` on the leaf box. -/
theorem dxp_7929 (x : Fin 6 → ℝ)
    (hx : (CT755Cell46.leafB ⟨27, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell46.leafLo ⟨27, by decide⟩ i)
      (CT755Cell46.leafHi ⟨27, by decide⟩ i))
    (fun i => halfQ (CT755Cell46.leafLo ⟨27, by decide⟩ i)
      (CT755Cell46.leafHi ⟨27, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7930 (main, cell 46 pos 28): `deltaX > 0` on the leaf box. -/
theorem dxp_7930 (x : Fin 6 → ℝ)
    (hx : (CT755Cell46.leafB ⟨28, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell46.leafLo ⟨28, by decide⟩ i)
      (CT755Cell46.leafHi ⟨28, by decide⟩ i))
    (fun i => halfQ (CT755Cell46.leafLo ⟨28, by decide⟩ i)
      (CT755Cell46.leafHi ⟨28, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7931 (main, cell 46 pos 29): `deltaX > 0` on the leaf box. -/
theorem dxp_7931 (x : Fin 6 → ℝ)
    (hx : (CT755Cell46.leafB ⟨29, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell46.leafLo ⟨29, by decide⟩ i)
      (CT755Cell46.leafHi ⟨29, by decide⟩ i))
    (fun i => halfQ (CT755Cell46.leafLo ⟨29, by decide⟩ i)
      (CT755Cell46.leafHi ⟨29, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7932 (main, cell 46 pos 30): `deltaX > 0` on the leaf box. -/
theorem dxp_7932 (x : Fin 6 → ℝ)
    (hx : (CT755Cell46.leafB ⟨30, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell46.leafLo ⟨30, by decide⟩ i)
      (CT755Cell46.leafHi ⟨30, by decide⟩ i))
    (fun i => halfQ (CT755Cell46.leafLo ⟨30, by decide⟩ i)
      (CT755Cell46.leafHi ⟨30, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7933 (main, cell 46 pos 31): `deltaX > 0` on the leaf box. -/
theorem dxp_7933 (x : Fin 6 → ℝ)
    (hx : (CT755Cell46.leafB ⟨31, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell46.leafLo ⟨31, by decide⟩ i)
      (CT755Cell46.leafHi ⟨31, by decide⟩ i))
    (fun i => halfQ (CT755Cell46.leafLo ⟨31, by decide⟩ i)
      (CT755Cell46.leafHi ⟨31, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7934 (main, cell 46 pos 32): `deltaX > 0` on the leaf box. -/
theorem dxp_7934 (x : Fin 6 → ℝ)
    (hx : (CT755Cell46.leafB ⟨32, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell46.leafLo ⟨32, by decide⟩ i)
      (CT755Cell46.leafHi ⟨32, by decide⟩ i))
    (fun i => halfQ (CT755Cell46.leafLo ⟨32, by decide⟩ i)
      (CT755Cell46.leafHi ⟨32, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7935 (main, cell 46 pos 33): `deltaX > 0` on the leaf box. -/
theorem dxp_7935 (x : Fin 6 → ℝ)
    (hx : (CT755Cell46.leafB ⟨33, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell46.leafLo ⟨33, by decide⟩ i)
      (CT755Cell46.leafHi ⟨33, by decide⟩ i))
    (fun i => halfQ (CT755Cell46.leafLo ⟨33, by decide⟩ i)
      (CT755Cell46.leafHi ⟨33, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7936 (main, cell 46 pos 34): `deltaX > 0` on the leaf box. -/
theorem dxp_7936 (x : Fin 6 → ℝ)
    (hx : (CT755Cell46.leafB ⟨34, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell46.leafLo ⟨34, by decide⟩ i)
      (CT755Cell46.leafHi ⟨34, by decide⟩ i))
    (fun i => halfQ (CT755Cell46.leafLo ⟨34, by decide⟩ i)
      (CT755Cell46.leafHi ⟨34, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7937 (main, cell 46 pos 35): `deltaX > 0` on the leaf box. -/
theorem dxp_7937 (x : Fin 6 → ℝ)
    (hx : (CT755Cell46.leafB ⟨35, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell46.leafLo ⟨35, by decide⟩ i)
      (CT755Cell46.leafHi ⟨35, by decide⟩ i))
    (fun i => halfQ (CT755Cell46.leafLo ⟨35, by decide⟩ i)
      (CT755Cell46.leafHi ⟨35, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7938 (main, cell 46 pos 36): `deltaX > 0` on the leaf box. -/
theorem dxp_7938 (x : Fin 6 → ℝ)
    (hx : (CT755Cell46.leafB ⟨36, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell46.leafLo ⟨36, by decide⟩ i)
      (CT755Cell46.leafHi ⟨36, by decide⟩ i))
    (fun i => halfQ (CT755Cell46.leafLo ⟨36, by decide⟩ i)
      (CT755Cell46.leafHi ⟨36, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7939 (main, cell 46 pos 37): `deltaX > 0` on the leaf box. -/
theorem dxp_7939 (x : Fin 6 → ℝ)
    (hx : (CT755Cell46.leafB ⟨37, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell46.leafLo ⟨37, by decide⟩ i)
      (CT755Cell46.leafHi ⟨37, by decide⟩ i))
    (fun i => halfQ (CT755Cell46.leafLo ⟨37, by decide⟩ i)
      (CT755Cell46.leafHi ⟨37, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7940 (main, cell 46 pos 38): `deltaX > 0` on the leaf box. -/
theorem dxp_7940 (x : Fin 6 → ℝ)
    (hx : (CT755Cell46.leafB ⟨38, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell46.leafLo ⟨38, by decide⟩ i)
      (CT755Cell46.leafHi ⟨38, by decide⟩ i))
    (fun i => halfQ (CT755Cell46.leafLo ⟨38, by decide⟩ i)
      (CT755Cell46.leafHi ⟨38, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7941 (main, cell 46 pos 39): `deltaX > 0` on the leaf box. -/
theorem dxp_7941 (x : Fin 6 → ℝ)
    (hx : (CT755Cell46.leafB ⟨39, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell46.leafLo ⟨39, by decide⟩ i)
      (CT755Cell46.leafHi ⟨39, by decide⟩ i))
    (fun i => halfQ (CT755Cell46.leafLo ⟨39, by decide⟩ i)
      (CT755Cell46.leafHi ⟨39, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7942 (main, cell 46 pos 40): `deltaX > 0` on the leaf box. -/
theorem dxp_7942 (x : Fin 6 → ℝ)
    (hx : (CT755Cell46.leafB ⟨40, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell46.leafLo ⟨40, by decide⟩ i)
      (CT755Cell46.leafHi ⟨40, by decide⟩ i))
    (fun i => halfQ (CT755Cell46.leafLo ⟨40, by decide⟩ i)
      (CT755Cell46.leafHi ⟨40, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7943 (main, cell 46 pos 41): `deltaX > 0` on the leaf box. -/
theorem dxp_7943 (x : Fin 6 → ℝ)
    (hx : (CT755Cell46.leafB ⟨41, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell46.leafLo ⟨41, by decide⟩ i)
      (CT755Cell46.leafHi ⟨41, by decide⟩ i))
    (fun i => halfQ (CT755Cell46.leafLo ⟨41, by decide⟩ i)
      (CT755Cell46.leafHi ⟨41, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7944 (main, cell 46 pos 42): `deltaX > 0` on the leaf box. -/
theorem dxp_7944 (x : Fin 6 → ℝ)
    (hx : (CT755Cell46.leafB ⟨42, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell46.leafLo ⟨42, by decide⟩ i)
      (CT755Cell46.leafHi ⟨42, by decide⟩ i))
    (fun i => halfQ (CT755Cell46.leafLo ⟨42, by decide⟩ i)
      (CT755Cell46.leafHi ⟨42, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7945 (main, cell 46 pos 43): `deltaX > 0` on the leaf box. -/
theorem dxp_7945 (x : Fin 6 → ℝ)
    (hx : (CT755Cell46.leafB ⟨43, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell46.leafLo ⟨43, by decide⟩ i)
      (CT755Cell46.leafHi ⟨43, by decide⟩ i))
    (fun i => halfQ (CT755Cell46.leafLo ⟨43, by decide⟩ i)
      (CT755Cell46.leafHi ⟨43, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7946 (main, cell 46 pos 44): `deltaX > 0` on the leaf box. -/
theorem dxp_7946 (x : Fin 6 → ℝ)
    (hx : (CT755Cell46.leafB ⟨44, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell46.leafLo ⟨44, by decide⟩ i)
      (CT755Cell46.leafHi ⟨44, by decide⟩ i))
    (fun i => halfQ (CT755Cell46.leafLo ⟨44, by decide⟩ i)
      (CT755Cell46.leafHi ⟨44, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7947 (main, cell 46 pos 45): `deltaX > 0` on the leaf box. -/
theorem dxp_7947 (x : Fin 6 → ℝ)
    (hx : (CT755Cell46.leafB ⟨45, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell46.leafLo ⟨45, by decide⟩ i)
      (CT755Cell46.leafHi ⟨45, by decide⟩ i))
    (fun i => halfQ (CT755Cell46.leafLo ⟨45, by decide⟩ i)
      (CT755Cell46.leafHi ⟨45, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7948 (main, cell 46 pos 46): `deltaX > 0` on the leaf box. -/
theorem dxp_7948 (x : Fin 6 → ℝ)
    (hx : (CT755Cell46.leafB ⟨46, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell46.leafLo ⟨46, by decide⟩ i)
      (CT755Cell46.leafHi ⟨46, by decide⟩ i))
    (fun i => halfQ (CT755Cell46.leafLo ⟨46, by decide⟩ i)
      (CT755Cell46.leafHi ⟨46, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7949 (main, cell 46 pos 47): `deltaX > 0` on the leaf box. -/
theorem dxp_7949 (x : Fin 6 → ℝ)
    (hx : (CT755Cell46.leafB ⟨47, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell46.leafLo ⟨47, by decide⟩ i)
      (CT755Cell46.leafHi ⟨47, by decide⟩ i))
    (fun i => halfQ (CT755Cell46.leafLo ⟨47, by decide⟩ i)
      (CT755Cell46.leafHi ⟨47, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7950 (main, cell 46 pos 48): `deltaX > 0` on the leaf box. -/
theorem dxp_7950 (x : Fin 6 → ℝ)
    (hx : (CT755Cell46.leafB ⟨48, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell46.leafLo ⟨48, by decide⟩ i)
      (CT755Cell46.leafHi ⟨48, by decide⟩ i))
    (fun i => halfQ (CT755Cell46.leafLo ⟨48, by decide⟩ i)
      (CT755Cell46.leafHi ⟨48, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7951 (main, cell 46 pos 49): `deltaX > 0` on the leaf box. -/
theorem dxp_7951 (x : Fin 6 → ℝ)
    (hx : (CT755Cell46.leafB ⟨49, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell46.leafLo ⟨49, by decide⟩ i)
      (CT755Cell46.leafHi ⟨49, by decide⟩ i))
    (fun i => halfQ (CT755Cell46.leafLo ⟨49, by decide⟩ i)
      (CT755Cell46.leafHi ⟨49, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7952 (main, cell 46 pos 50): `deltaX > 0` on the leaf box. -/
theorem dxp_7952 (x : Fin 6 → ℝ)
    (hx : (CT755Cell46.leafB ⟨50, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell46.leafLo ⟨50, by decide⟩ i)
      (CT755Cell46.leafHi ⟨50, by decide⟩ i))
    (fun i => halfQ (CT755Cell46.leafLo ⟨50, by decide⟩ i)
      (CT755Cell46.leafHi ⟨50, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7953 (main, cell 46 pos 51): `deltaX > 0` on the leaf box. -/
theorem dxp_7953 (x : Fin 6 → ℝ)
    (hx : (CT755Cell46.leafB ⟨51, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell46.leafLo ⟨51, by decide⟩ i)
      (CT755Cell46.leafHi ⟨51, by decide⟩ i))
    (fun i => halfQ (CT755Cell46.leafLo ⟨51, by decide⟩ i)
      (CT755Cell46.leafHi ⟨51, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7954 (main, cell 46 pos 52): `deltaX > 0` on the leaf box. -/
theorem dxp_7954 (x : Fin 6 → ℝ)
    (hx : (CT755Cell46.leafB ⟨52, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell46.leafLo ⟨52, by decide⟩ i)
      (CT755Cell46.leafHi ⟨52, by decide⟩ i))
    (fun i => halfQ (CT755Cell46.leafLo ⟨52, by decide⟩ i)
      (CT755Cell46.leafHi ⟨52, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7955 (main, cell 46 pos 53): `deltaX > 0` on the leaf box. -/
theorem dxp_7955 (x : Fin 6 → ℝ)
    (hx : (CT755Cell46.leafB ⟨53, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell46.leafLo ⟨53, by decide⟩ i)
      (CT755Cell46.leafHi ⟨53, by decide⟩ i))
    (fun i => halfQ (CT755Cell46.leafLo ⟨53, by decide⟩ i)
      (CT755Cell46.leafHi ⟨53, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7956 (main, cell 46 pos 54): `deltaX > 0` on the leaf box. -/
theorem dxp_7956 (x : Fin 6 → ℝ)
    (hx : (CT755Cell46.leafB ⟨54, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell46.leafLo ⟨54, by decide⟩ i)
      (CT755Cell46.leafHi ⟨54, by decide⟩ i))
    (fun i => halfQ (CT755Cell46.leafLo ⟨54, by decide⟩ i)
      (CT755Cell46.leafHi ⟨54, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7957 (main, cell 46 pos 55): `deltaX > 0` on the leaf box. -/
theorem dxp_7957 (x : Fin 6 → ℝ)
    (hx : (CT755Cell46.leafB ⟨55, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell46.leafLo ⟨55, by decide⟩ i)
      (CT755Cell46.leafHi ⟨55, by decide⟩ i))
    (fun i => halfQ (CT755Cell46.leafLo ⟨55, by decide⟩ i)
      (CT755Cell46.leafHi ⟨55, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7958 (main, cell 46 pos 56): `deltaX > 0` on the leaf box. -/
theorem dxp_7958 (x : Fin 6 → ℝ)
    (hx : (CT755Cell46.leafB ⟨56, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell46.leafLo ⟨56, by decide⟩ i)
      (CT755Cell46.leafHi ⟨56, by decide⟩ i))
    (fun i => halfQ (CT755Cell46.leafLo ⟨56, by decide⟩ i)
      (CT755Cell46.leafHi ⟨56, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7959 (main, cell 46 pos 57): `deltaX > 0` on the leaf box. -/
theorem dxp_7959 (x : Fin 6 → ℝ)
    (hx : (CT755Cell46.leafB ⟨57, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell46.leafLo ⟨57, by decide⟩ i)
      (CT755Cell46.leafHi ⟨57, by decide⟩ i))
    (fun i => halfQ (CT755Cell46.leafLo ⟨57, by decide⟩ i)
      (CT755Cell46.leafHi ⟨57, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7960 (main, cell 46 pos 58): `deltaX > 0` on the leaf box. -/
theorem dxp_7960 (x : Fin 6 → ℝ)
    (hx : (CT755Cell46.leafB ⟨58, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell46.leafLo ⟨58, by decide⟩ i)
      (CT755Cell46.leafHi ⟨58, by decide⟩ i))
    (fun i => halfQ (CT755Cell46.leafLo ⟨58, by decide⟩ i)
      (CT755Cell46.leafHi ⟨58, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7961 (main, cell 46 pos 59): `deltaX > 0` on the leaf box. -/
theorem dxp_7961 (x : Fin 6 → ℝ)
    (hx : (CT755Cell46.leafB ⟨59, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell46.leafLo ⟨59, by decide⟩ i)
      (CT755Cell46.leafHi ⟨59, by decide⟩ i))
    (fun i => halfQ (CT755Cell46.leafLo ⟨59, by decide⟩ i)
      (CT755Cell46.leafHi ⟨59, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7962 (main, cell 46 pos 60): `deltaX > 0` on the leaf box. -/
theorem dxp_7962 (x : Fin 6 → ℝ)
    (hx : (CT755Cell46.leafB ⟨60, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell46.leafLo ⟨60, by decide⟩ i)
      (CT755Cell46.leafHi ⟨60, by decide⟩ i))
    (fun i => halfQ (CT755Cell46.leafLo ⟨60, by decide⟩ i)
      (CT755Cell46.leafHi ⟨60, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7963 (main, cell 46 pos 61): `deltaX > 0` on the leaf box. -/
theorem dxp_7963 (x : Fin 6 → ℝ)
    (hx : (CT755Cell46.leafB ⟨61, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell46.leafLo ⟨61, by decide⟩ i)
      (CT755Cell46.leafHi ⟨61, by decide⟩ i))
    (fun i => halfQ (CT755Cell46.leafLo ⟨61, by decide⟩ i)
      (CT755Cell46.leafHi ⟨61, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7964 (main, cell 46 pos 62): `deltaX > 0` on the leaf box. -/
theorem dxp_7964 (x : Fin 6 → ℝ)
    (hx : (CT755Cell46.leafB ⟨62, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell46.leafLo ⟨62, by decide⟩ i)
      (CT755Cell46.leafHi ⟨62, by decide⟩ i))
    (fun i => halfQ (CT755Cell46.leafLo ⟨62, by decide⟩ i)
      (CT755Cell46.leafHi ⟨62, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7965 (main, cell 46 pos 63): `deltaX > 0` on the leaf box. -/
theorem dxp_7965 (x : Fin 6 → ℝ)
    (hx : (CT755Cell46.leafB ⟨63, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell46.leafLo ⟨63, by decide⟩ i)
      (CT755Cell46.leafHi ⟨63, by decide⟩ i))
    (fun i => halfQ (CT755Cell46.leafLo ⟨63, by decide⟩ i)
      (CT755Cell46.leafHi ⟨63, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7966 (main, cell 46 pos 64): `deltaX > 0` on the leaf box. -/
theorem dxp_7966 (x : Fin 6 → ℝ)
    (hx : (CT755Cell46.leafB ⟨64, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell46.leafLo ⟨64, by decide⟩ i)
      (CT755Cell46.leafHi ⟨64, by decide⟩ i))
    (fun i => halfQ (CT755Cell46.leafLo ⟨64, by decide⟩ i)
      (CT755Cell46.leafHi ⟨64, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7967 (main, cell 46 pos 65): `deltaX > 0` on the leaf box. -/
theorem dxp_7967 (x : Fin 6 → ℝ)
    (hx : (CT755Cell46.leafB ⟨65, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell46.leafLo ⟨65, by decide⟩ i)
      (CT755Cell46.leafHi ⟨65, by decide⟩ i))
    (fun i => halfQ (CT755Cell46.leafLo ⟨65, by decide⟩ i)
      (CT755Cell46.leafHi ⟨65, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7968 (main, cell 46 pos 66): `deltaX > 0` on the leaf box. -/
theorem dxp_7968 (x : Fin 6 → ℝ)
    (hx : (CT755Cell46.leafB ⟨66, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell46.leafLo ⟨66, by decide⟩ i)
      (CT755Cell46.leafHi ⟨66, by decide⟩ i))
    (fun i => halfQ (CT755Cell46.leafLo ⟨66, by decide⟩ i)
      (CT755Cell46.leafHi ⟨66, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7969 (main, cell 46 pos 67): `deltaX > 0` on the leaf box. -/
theorem dxp_7969 (x : Fin 6 → ℝ)
    (hx : (CT755Cell46.leafB ⟨67, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell46.leafLo ⟨67, by decide⟩ i)
      (CT755Cell46.leafHi ⟨67, by decide⟩ i))
    (fun i => halfQ (CT755Cell46.leafLo ⟨67, by decide⟩ i)
      (CT755Cell46.leafHi ⟨67, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7970 (main, cell 46 pos 68): `deltaX > 0` on the leaf box. -/
theorem dxp_7970 (x : Fin 6 → ℝ)
    (hx : (CT755Cell46.leafB ⟨68, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell46.leafLo ⟨68, by decide⟩ i)
      (CT755Cell46.leafHi ⟨68, by decide⟩ i))
    (fun i => halfQ (CT755Cell46.leafLo ⟨68, by decide⟩ i)
      (CT755Cell46.leafHi ⟨68, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7971 (main, cell 46 pos 69): `deltaX > 0` on the leaf box. -/
theorem dxp_7971 (x : Fin 6 → ℝ)
    (hx : (CT755Cell46.leafB ⟨69, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell46.leafLo ⟨69, by decide⟩ i)
      (CT755Cell46.leafHi ⟨69, by decide⟩ i))
    (fun i => halfQ (CT755Cell46.leafLo ⟨69, by decide⟩ i)
      (CT755Cell46.leafHi ⟨69, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7972 (main, cell 46 pos 70): `deltaX > 0` on the leaf box. -/
theorem dxp_7972 (x : Fin 6 → ℝ)
    (hx : (CT755Cell46.leafB ⟨70, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell46.leafLo ⟨70, by decide⟩ i)
      (CT755Cell46.leafHi ⟨70, by decide⟩ i))
    (fun i => halfQ (CT755Cell46.leafLo ⟨70, by decide⟩ i)
      (CT755Cell46.leafHi ⟨70, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7973 (main, cell 46 pos 71): `deltaX > 0` on the leaf box. -/
theorem dxp_7973 (x : Fin 6 → ℝ)
    (hx : (CT755Cell46.leafB ⟨71, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell46.leafLo ⟨71, by decide⟩ i)
      (CT755Cell46.leafHi ⟨71, by decide⟩ i))
    (fun i => halfQ (CT755Cell46.leafLo ⟨71, by decide⟩ i)
      (CT755Cell46.leafHi ⟨71, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7974 (main, cell 46 pos 72): `deltaX > 0` on the leaf box. -/
theorem dxp_7974 (x : Fin 6 → ℝ)
    (hx : (CT755Cell46.leafB ⟨72, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell46.leafLo ⟨72, by decide⟩ i)
      (CT755Cell46.leafHi ⟨72, by decide⟩ i))
    (fun i => halfQ (CT755Cell46.leafLo ⟨72, by decide⟩ i)
      (CT755Cell46.leafHi ⟨72, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- The cell leaves as one dispatch. -/
theorem all_leaves (j : Fin 73) : ∀ x : Fin 6 → ℝ,
    (CT755Cell46.leafB j).mem x → SB755.P x := by
  intro x hx
  fin_cases j
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell46.leafLo ⟨0, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨0, by decide⟩ i)
        (hx i).1)
      (dxp_7902 x hx)
      (P2LmainB172.L7902.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell46.leafLo ⟨1, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨1, by decide⟩ i)
        (hx i).1)
      (dxp_7903 x hx)
      (P2LmainB172.L7903.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell46.leafLo ⟨2, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨2, by decide⟩ i)
        (hx i).1)
      (dxp_7904 x hx)
      (P2LmainB172.L7904.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell46.leafLo ⟨3, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨3, by decide⟩ i)
        (hx i).1)
      (dxp_7905 x hx)
      (P2LmainB172.L7905.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell46.leafLo ⟨4, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨4, by decide⟩ i)
        (hx i).1)
      (dxp_7906 x hx)
      (P2LmainB173.L7906.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell46.leafLo ⟨5, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨5, by decide⟩ i)
        (hx i).1)
      (dxp_7907 x hx)
      (P2LmainB173.L7907.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell46.leafLo ⟨6, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨6, by decide⟩ i)
        (hx i).1)
      (dxp_7908 x hx)
      (P2LmainB173.L7908.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell46.leafLo ⟨7, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨7, by decide⟩ i)
        (hx i).1)
      (dxp_7909 x hx)
      (P2LmainB173.L7909.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell46.leafLo ⟨8, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨8, by decide⟩ i)
        (hx i).1)
      (dxp_7910 x hx)
      (P2LmainB173.L7910.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell46.leafLo ⟨9, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨9, by decide⟩ i)
        (hx i).1)
      (dxp_7911 x hx)
      (P2LmainB173.L7911.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell46.leafLo ⟨10, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨10, by decide⟩ i)
        (hx i).1)
      (dxp_7912 x hx)
      (P2LmainB173.L7912.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell46.leafLo ⟨11, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨11, by decide⟩ i)
        (hx i).1)
      (dxp_7913 x hx)
      (P2LmainB173.L7913.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell46.leafLo ⟨12, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨12, by decide⟩ i)
        (hx i).1)
      (dxp_7914 x hx)
      (P2LmainB173.L7914.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell46.leafLo ⟨13, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨13, by decide⟩ i)
        (hx i).1)
      (dxp_7915 x hx)
      (P2LmainB173.L7915.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell46.leafLo ⟨14, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨14, by decide⟩ i)
        (hx i).1)
      (dxp_7916 x hx)
      (P2LmainB173.L7916.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell46.leafLo ⟨15, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨15, by decide⟩ i)
        (hx i).1)
      (dxp_7917 x hx)
      (P2LmainB173.L7917.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell46.leafLo ⟨16, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨16, by decide⟩ i)
        (hx i).1)
      (dxp_7918 x hx)
      (P2LmainB173.L7918.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell46.leafLo ⟨17, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨17, by decide⟩ i)
        (hx i).1)
      (dxp_7919 x hx)
      (P2LmainB173.L7919.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell46.leafLo ⟨18, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨18, by decide⟩ i)
        (hx i).1)
      (dxp_7920 x hx)
      (P2LmainB173.L7920.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell46.leafLo ⟨19, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨19, by decide⟩ i)
        (hx i).1)
      (dxp_7921 x hx)
      (P2LmainB173.L7921.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell46.leafLo ⟨20, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨20, by decide⟩ i)
        (hx i).1)
      (dxp_7922 x hx)
      (P2LmainB173.L7922.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell46.leafLo ⟨21, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨21, by decide⟩ i)
        (hx i).1)
      (dxp_7923 x hx)
      (P2LmainB173.L7923.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell46.leafLo ⟨22, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨22, by decide⟩ i)
        (hx i).1)
      (dxp_7924 x hx)
      (P2LmainB173.L7924.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell46.leafLo ⟨23, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨23, by decide⟩ i)
        (hx i).1)
      (dxp_7925 x hx)
      (P2LmainB173.L7925.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell46.leafLo ⟨24, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨24, by decide⟩ i)
        (hx i).1)
      (dxp_7926 x hx)
      (P2LmainB173.L7926.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell46.leafLo ⟨25, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨25, by decide⟩ i)
        (hx i).1)
      (dxp_7927 x hx)
      (P2LmainB173.L7927.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell46.leafLo ⟨26, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨26, by decide⟩ i)
        (hx i).1)
      (dxp_7928 x hx)
      (P2LmainB173.L7928.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell46.leafLo ⟨27, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨27, by decide⟩ i)
        (hx i).1)
      (dxp_7929 x hx)
      (P2LmainB173.L7929.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell46.leafLo ⟨28, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨28, by decide⟩ i)
        (hx i).1)
      (dxp_7930 x hx)
      (P2LmainB173.L7930.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell46.leafLo ⟨29, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨29, by decide⟩ i)
        (hx i).1)
      (dxp_7931 x hx)
      (P2LmainB174.L7931.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell46.leafLo ⟨30, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨30, by decide⟩ i)
        (hx i).1)
      (dxp_7932 x hx)
      (P2LmainB174.L7932.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell46.leafLo ⟨31, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨31, by decide⟩ i)
        (hx i).1)
      (dxp_7933 x hx)
      (P2LmainB174.L7933.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell46.leafLo ⟨32, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨32, by decide⟩ i)
        (hx i).1)
      (dxp_7934 x hx)
      (P2LmainB174.L7934.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell46.leafLo ⟨33, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨33, by decide⟩ i)
        (hx i).1)
      (dxp_7935 x hx)
      (P2LmainB174.L7935.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell46.leafLo ⟨34, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨34, by decide⟩ i)
        (hx i).1)
      (dxp_7936 x hx)
      (P2LmainB174.L7936.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell46.leafLo ⟨35, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨35, by decide⟩ i)
        (hx i).1)
      (dxp_7937 x hx)
      (P2LmainB174.L7937.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell46.leafLo ⟨36, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨36, by decide⟩ i)
        (hx i).1)
      (dxp_7938 x hx)
      (P2LmainB174.L7938.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell46.leafLo ⟨37, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨37, by decide⟩ i)
        (hx i).1)
      (dxp_7939 x hx)
      (P2LmainB174.L7939.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell46.leafLo ⟨38, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨38, by decide⟩ i)
        (hx i).1)
      (dxp_7940 x hx)
      (P2LmainB174.L7940.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell46.leafLo ⟨39, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨39, by decide⟩ i)
        (hx i).1)
      (dxp_7941 x hx)
      (P2LmainB174.L7941.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell46.leafLo ⟨40, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨40, by decide⟩ i)
        (hx i).1)
      (dxp_7942 x hx)
      (P2LmainB174.L7942.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell46.leafLo ⟨41, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨41, by decide⟩ i)
        (hx i).1)
      (dxp_7943 x hx)
      (P2LmainB174.L7943.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell46.leafLo ⟨42, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨42, by decide⟩ i)
        (hx i).1)
      (dxp_7944 x hx)
      (P2LmainB174.L7944.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell46.leafLo ⟨43, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨43, by decide⟩ i)
        (hx i).1)
      (dxp_7945 x hx)
      (P2LmainB174.L7945.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell46.leafLo ⟨44, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨44, by decide⟩ i)
        (hx i).1)
      (dxp_7946 x hx)
      (P2LmainB174.L7946.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell46.leafLo ⟨45, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨45, by decide⟩ i)
        (hx i).1)
      (dxp_7947 x hx)
      (P2LmainB174.L7947.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell46.leafLo ⟨46, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨46, by decide⟩ i)
        (hx i).1)
      (dxp_7948 x hx)
      (P2LmainB174.L7948.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell46.leafLo ⟨47, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨47, by decide⟩ i)
        (hx i).1)
      (dxp_7949 x hx)
      (P2LmainB174.L7949.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell46.leafLo ⟨48, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨48, by decide⟩ i)
        (hx i).1)
      (dxp_7950 x hx)
      (P2LmainB174.L7950.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell46.leafLo ⟨49, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨49, by decide⟩ i)
        (hx i).1)
      (dxp_7951 x hx)
      (P2LmainB174.L7951.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell46.leafLo ⟨50, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨50, by decide⟩ i)
        (hx i).1)
      (dxp_7952 x hx)
      (P2LmainB174.L7952.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell46.leafLo ⟨51, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨51, by decide⟩ i)
        (hx i).1)
      (dxp_7953 x hx)
      (P2LmainB174.L7953.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell46.leafLo ⟨52, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨52, by decide⟩ i)
        (hx i).1)
      (dxp_7954 x hx)
      (P2LmainB174.L7954.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell46.leafLo ⟨53, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨53, by decide⟩ i)
        (hx i).1)
      (dxp_7955 x hx)
      (P2LmainB174.L7955.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell46.leafLo ⟨54, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨54, by decide⟩ i)
        (hx i).1)
      (dxp_7956 x hx)
      (P2LmainB175.L7956.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell46.leafLo ⟨55, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨55, by decide⟩ i)
        (hx i).1)
      (dxp_7957 x hx)
      (P2LmainB175.L7957.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell46.leafLo ⟨56, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨56, by decide⟩ i)
        (hx i).1)
      (dxp_7958 x hx)
      (P2LmainB175.L7958.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell46.leafLo ⟨57, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨57, by decide⟩ i)
        (hx i).1)
      (dxp_7959 x hx)
      (P2LmainB175.L7959.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell46.leafLo ⟨58, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨58, by decide⟩ i)
        (hx i).1)
      (dxp_7960 x hx)
      (P2LmainB175.L7960.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell46.leafLo ⟨59, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨59, by decide⟩ i)
        (hx i).1)
      (dxp_7961 x hx)
      (P2LmainB175.L7961.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell46.leafLo ⟨60, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨60, by decide⟩ i)
        (hx i).1)
      (dxp_7962 x hx)
      (P2LmainB175.L7962.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell46.leafLo ⟨61, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨61, by decide⟩ i)
        (hx i).1)
      (dxp_7963 x hx)
      (P2LmainB175.L7963.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell46.leafLo ⟨62, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨62, by decide⟩ i)
        (hx i).1)
      (dxp_7964 x hx)
      (P2LmainB175.L7964.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell46.leafLo ⟨63, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨63, by decide⟩ i)
        (hx i).1)
      (dxp_7965 x hx)
      (P2LmainB175.L7965.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell46.leafLo ⟨64, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨64, by decide⟩ i)
        (hx i).1)
      (dxp_7966 x hx)
      (P2LmainB175.L7966.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell46.leafLo ⟨65, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨65, by decide⟩ i)
        (hx i).1)
      (dxp_7967 x hx)
      (P2LmainB175.L7967.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell46.leafLo ⟨66, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨66, by decide⟩ i)
        (hx i).1)
      (dxp_7968 x hx)
      (P2LmainB175.L7968.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell46.leafLo ⟨67, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨67, by decide⟩ i)
        (hx i).1)
      (dxp_7969 x hx)
      (P2LmainB175.L7969.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell46.leafLo ⟨68, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨68, by decide⟩ i)
        (hx i).1)
      (dxp_7970 x hx)
      (P2LmainB175.L7970.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell46.leafLo ⟨69, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨69, by decide⟩ i)
        (hx i).1)
      (dxp_7971 x hx)
      (P2LmainB175.L7971.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell46.leafLo ⟨70, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨70, by decide⟩ i)
        (hx i).1)
      (dxp_7972 x hx)
      (P2LmainB175.L7972.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell46.leafLo ⟨71, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨71, by decide⟩ i)
        (hx i).1)
      (dxp_7973 x hx)
      (P2LmainB175.L7973.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell46.leafLo ⟨72, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨72, by decide⟩ i)
        (hx i).1)
      (dxp_7974 x hx)
      (P2LmainB175.L7974.target_pos x hx)

/-- **Cell cover**: the whole cell box satisfies the cover predicate. -/
theorem cell_cover (x : Fin 6 → ℝ) (hx : (SB755.cellBox 46).mem x) :
    SB755.P x :=
  CT755Cell46.coverTree_covers (fun j => all_leaves j) x hx

end

#print axioms cell_cover

end RT755Cell46
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
