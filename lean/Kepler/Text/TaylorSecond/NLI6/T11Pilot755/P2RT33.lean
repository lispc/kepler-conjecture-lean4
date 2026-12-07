/-
P2RT33 — lane `t11-222-land-w1` (2026-12-06).

Cell 33: 214 leaves (main:146, c126:2, c135:49, s56:17).
Per-leaf disjunct dispatch + the cell cover through `CT755Cell33.coverTree`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.DeltaXTaylor
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Disj
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc126B5
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc135B10
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB119
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB120
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB121
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB122
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB123
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB124
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB125
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Ls56B4

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot755
namespace RT755Cell33

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero toQ_lt toQ_dZero)

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section

/-- Every cell leaf box has a strictly positive lower corner. -/
theorem leafLo_pos (j : Fin 214) (i : Fin 6) :
    (0 : ℚ) < ((CT755Cell33.leafLo j i).toQ) := by
  have h : (dZero.lt (CT755Cell33.leafLo j i)) = true := by
    revert j i
    decide +kernel
  have h2 := (toQ_lt dZero (CT755Cell33.leafLo j i)).mp h
  rwa [toQ_dZero] at h2

/-- Leaf 5881 (main, cell 33 pos 0): `deltaX > 0` on the leaf box. -/
theorem dxp_5881 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨0, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨0, by decide⟩ i)
      (CT755Cell33.leafHi ⟨0, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨0, by decide⟩ i)
      (CT755Cell33.leafHi ⟨0, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5882 (main, cell 33 pos 1): `deltaX > 0` on the leaf box. -/
theorem dxp_5882 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨1, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨1, by decide⟩ i)
      (CT755Cell33.leafHi ⟨1, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨1, by decide⟩ i)
      (CT755Cell33.leafHi ⟨1, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5884 (main, cell 33 pos 3): `deltaX > 0` on the leaf box. -/
theorem dxp_5884 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨3, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨3, by decide⟩ i)
      (CT755Cell33.leafHi ⟨3, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨3, by decide⟩ i)
      (CT755Cell33.leafHi ⟨3, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5885 (main, cell 33 pos 4): `deltaX > 0` on the leaf box. -/
theorem dxp_5885 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨4, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨4, by decide⟩ i)
      (CT755Cell33.leafHi ⟨4, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨4, by decide⟩ i)
      (CT755Cell33.leafHi ⟨4, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5887 (main, cell 33 pos 6): `deltaX > 0` on the leaf box. -/
theorem dxp_5887 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨6, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨6, by decide⟩ i)
      (CT755Cell33.leafHi ⟨6, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨6, by decide⟩ i)
      (CT755Cell33.leafHi ⟨6, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5888 (main, cell 33 pos 7): `deltaX > 0` on the leaf box. -/
theorem dxp_5888 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨7, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨7, by decide⟩ i)
      (CT755Cell33.leafHi ⟨7, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨7, by decide⟩ i)
      (CT755Cell33.leafHi ⟨7, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5889 (main, cell 33 pos 8): `deltaX > 0` on the leaf box. -/
theorem dxp_5889 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨8, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨8, by decide⟩ i)
      (CT755Cell33.leafHi ⟨8, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨8, by decide⟩ i)
      (CT755Cell33.leafHi ⟨8, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5891 (main, cell 33 pos 10): `deltaX > 0` on the leaf box. -/
theorem dxp_5891 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨10, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨10, by decide⟩ i)
      (CT755Cell33.leafHi ⟨10, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨10, by decide⟩ i)
      (CT755Cell33.leafHi ⟨10, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5893 (main, cell 33 pos 12): `deltaX > 0` on the leaf box. -/
theorem dxp_5893 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨12, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨12, by decide⟩ i)
      (CT755Cell33.leafHi ⟨12, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨12, by decide⟩ i)
      (CT755Cell33.leafHi ⟨12, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5894 (main, cell 33 pos 13): `deltaX > 0` on the leaf box. -/
theorem dxp_5894 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨13, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨13, by decide⟩ i)
      (CT755Cell33.leafHi ⟨13, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨13, by decide⟩ i)
      (CT755Cell33.leafHi ⟨13, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5895 (main, cell 33 pos 14): `deltaX > 0` on the leaf box. -/
theorem dxp_5895 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨14, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨14, by decide⟩ i)
      (CT755Cell33.leafHi ⟨14, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨14, by decide⟩ i)
      (CT755Cell33.leafHi ⟨14, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5896 (main, cell 33 pos 15): `deltaX > 0` on the leaf box. -/
theorem dxp_5896 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨15, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨15, by decide⟩ i)
      (CT755Cell33.leafHi ⟨15, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨15, by decide⟩ i)
      (CT755Cell33.leafHi ⟨15, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5897 (main, cell 33 pos 16): `deltaX > 0` on the leaf box. -/
theorem dxp_5897 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨16, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨16, by decide⟩ i)
      (CT755Cell33.leafHi ⟨16, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨16, by decide⟩ i)
      (CT755Cell33.leafHi ⟨16, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5903 (main, cell 33 pos 22): `deltaX > 0` on the leaf box. -/
theorem dxp_5903 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨22, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨22, by decide⟩ i)
      (CT755Cell33.leafHi ⟨22, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨22, by decide⟩ i)
      (CT755Cell33.leafHi ⟨22, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5905 (main, cell 33 pos 24): `deltaX > 0` on the leaf box. -/
theorem dxp_5905 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨24, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨24, by decide⟩ i)
      (CT755Cell33.leafHi ⟨24, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨24, by decide⟩ i)
      (CT755Cell33.leafHi ⟨24, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5910 (main, cell 33 pos 29): `deltaX > 0` on the leaf box. -/
theorem dxp_5910 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨29, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨29, by decide⟩ i)
      (CT755Cell33.leafHi ⟨29, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨29, by decide⟩ i)
      (CT755Cell33.leafHi ⟨29, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5911 (main, cell 33 pos 30): `deltaX > 0` on the leaf box. -/
theorem dxp_5911 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨30, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨30, by decide⟩ i)
      (CT755Cell33.leafHi ⟨30, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨30, by decide⟩ i)
      (CT755Cell33.leafHi ⟨30, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5912 (main, cell 33 pos 31): `deltaX > 0` on the leaf box. -/
theorem dxp_5912 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨31, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨31, by decide⟩ i)
      (CT755Cell33.leafHi ⟨31, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨31, by decide⟩ i)
      (CT755Cell33.leafHi ⟨31, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5913 (main, cell 33 pos 32): `deltaX > 0` on the leaf box. -/
theorem dxp_5913 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨32, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨32, by decide⟩ i)
      (CT755Cell33.leafHi ⟨32, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨32, by decide⟩ i)
      (CT755Cell33.leafHi ⟨32, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5914 (main, cell 33 pos 33): `deltaX > 0` on the leaf box. -/
theorem dxp_5914 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨33, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨33, by decide⟩ i)
      (CT755Cell33.leafHi ⟨33, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨33, by decide⟩ i)
      (CT755Cell33.leafHi ⟨33, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5915 (main, cell 33 pos 34): `deltaX > 0` on the leaf box. -/
theorem dxp_5915 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨34, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨34, by decide⟩ i)
      (CT755Cell33.leafHi ⟨34, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨34, by decide⟩ i)
      (CT755Cell33.leafHi ⟨34, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5917 (main, cell 33 pos 36): `deltaX > 0` on the leaf box. -/
theorem dxp_5917 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨36, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨36, by decide⟩ i)
      (CT755Cell33.leafHi ⟨36, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨36, by decide⟩ i)
      (CT755Cell33.leafHi ⟨36, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5919 (main, cell 33 pos 38): `deltaX > 0` on the leaf box. -/
theorem dxp_5919 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨38, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨38, by decide⟩ i)
      (CT755Cell33.leafHi ⟨38, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨38, by decide⟩ i)
      (CT755Cell33.leafHi ⟨38, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5922 (main, cell 33 pos 41): `deltaX > 0` on the leaf box. -/
theorem dxp_5922 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨41, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨41, by decide⟩ i)
      (CT755Cell33.leafHi ⟨41, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨41, by decide⟩ i)
      (CT755Cell33.leafHi ⟨41, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5923 (main, cell 33 pos 42): `deltaX > 0` on the leaf box. -/
theorem dxp_5923 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨42, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨42, by decide⟩ i)
      (CT755Cell33.leafHi ⟨42, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨42, by decide⟩ i)
      (CT755Cell33.leafHi ⟨42, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5924 (main, cell 33 pos 43): `deltaX > 0` on the leaf box. -/
theorem dxp_5924 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨43, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨43, by decide⟩ i)
      (CT755Cell33.leafHi ⟨43, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨43, by decide⟩ i)
      (CT755Cell33.leafHi ⟨43, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5926 (main, cell 33 pos 45): `deltaX > 0` on the leaf box. -/
theorem dxp_5926 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨45, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨45, by decide⟩ i)
      (CT755Cell33.leafHi ⟨45, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨45, by decide⟩ i)
      (CT755Cell33.leafHi ⟨45, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5928 (main, cell 33 pos 47): `deltaX > 0` on the leaf box. -/
theorem dxp_5928 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨47, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨47, by decide⟩ i)
      (CT755Cell33.leafHi ⟨47, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨47, by decide⟩ i)
      (CT755Cell33.leafHi ⟨47, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5929 (main, cell 33 pos 48): `deltaX > 0` on the leaf box. -/
theorem dxp_5929 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨48, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨48, by decide⟩ i)
      (CT755Cell33.leafHi ⟨48, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨48, by decide⟩ i)
      (CT755Cell33.leafHi ⟨48, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5930 (main, cell 33 pos 49): `deltaX > 0` on the leaf box. -/
theorem dxp_5930 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨49, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨49, by decide⟩ i)
      (CT755Cell33.leafHi ⟨49, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨49, by decide⟩ i)
      (CT755Cell33.leafHi ⟨49, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5931 (main, cell 33 pos 50): `deltaX > 0` on the leaf box. -/
theorem dxp_5931 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨50, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨50, by decide⟩ i)
      (CT755Cell33.leafHi ⟨50, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨50, by decide⟩ i)
      (CT755Cell33.leafHi ⟨50, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5933 (main, cell 33 pos 52): `deltaX > 0` on the leaf box. -/
theorem dxp_5933 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨52, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨52, by decide⟩ i)
      (CT755Cell33.leafHi ⟨52, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨52, by decide⟩ i)
      (CT755Cell33.leafHi ⟨52, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5934 (main, cell 33 pos 53): `deltaX > 0` on the leaf box. -/
theorem dxp_5934 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨53, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨53, by decide⟩ i)
      (CT755Cell33.leafHi ⟨53, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨53, by decide⟩ i)
      (CT755Cell33.leafHi ⟨53, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5936 (main, cell 33 pos 55): `deltaX > 0` on the leaf box. -/
theorem dxp_5936 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨55, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨55, by decide⟩ i)
      (CT755Cell33.leafHi ⟨55, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨55, by decide⟩ i)
      (CT755Cell33.leafHi ⟨55, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5937 (main, cell 33 pos 56): `deltaX > 0` on the leaf box. -/
theorem dxp_5937 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨56, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨56, by decide⟩ i)
      (CT755Cell33.leafHi ⟨56, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨56, by decide⟩ i)
      (CT755Cell33.leafHi ⟨56, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5940 (main, cell 33 pos 59): `deltaX > 0` on the leaf box. -/
theorem dxp_5940 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨59, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨59, by decide⟩ i)
      (CT755Cell33.leafHi ⟨59, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨59, by decide⟩ i)
      (CT755Cell33.leafHi ⟨59, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5942 (main, cell 33 pos 61): `deltaX > 0` on the leaf box. -/
theorem dxp_5942 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨61, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨61, by decide⟩ i)
      (CT755Cell33.leafHi ⟨61, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨61, by decide⟩ i)
      (CT755Cell33.leafHi ⟨61, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5944 (main, cell 33 pos 63): `deltaX > 0` on the leaf box. -/
theorem dxp_5944 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨63, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨63, by decide⟩ i)
      (CT755Cell33.leafHi ⟨63, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨63, by decide⟩ i)
      (CT755Cell33.leafHi ⟨63, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5946 (main, cell 33 pos 65): `deltaX > 0` on the leaf box. -/
theorem dxp_5946 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨65, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨65, by decide⟩ i)
      (CT755Cell33.leafHi ⟨65, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨65, by decide⟩ i)
      (CT755Cell33.leafHi ⟨65, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5948 (main, cell 33 pos 67): `deltaX > 0` on the leaf box. -/
theorem dxp_5948 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨67, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨67, by decide⟩ i)
      (CT755Cell33.leafHi ⟨67, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨67, by decide⟩ i)
      (CT755Cell33.leafHi ⟨67, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5949 (main, cell 33 pos 68): `deltaX > 0` on the leaf box. -/
theorem dxp_5949 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨68, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨68, by decide⟩ i)
      (CT755Cell33.leafHi ⟨68, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨68, by decide⟩ i)
      (CT755Cell33.leafHi ⟨68, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5950 (main, cell 33 pos 69): `deltaX > 0` on the leaf box. -/
theorem dxp_5950 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨69, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨69, by decide⟩ i)
      (CT755Cell33.leafHi ⟨69, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨69, by decide⟩ i)
      (CT755Cell33.leafHi ⟨69, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5951 (main, cell 33 pos 70): `deltaX > 0` on the leaf box. -/
theorem dxp_5951 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨70, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨70, by decide⟩ i)
      (CT755Cell33.leafHi ⟨70, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨70, by decide⟩ i)
      (CT755Cell33.leafHi ⟨70, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5952 (main, cell 33 pos 71): `deltaX > 0` on the leaf box. -/
theorem dxp_5952 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨71, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨71, by decide⟩ i)
      (CT755Cell33.leafHi ⟨71, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨71, by decide⟩ i)
      (CT755Cell33.leafHi ⟨71, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5954 (main, cell 33 pos 73): `deltaX > 0` on the leaf box. -/
theorem dxp_5954 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨73, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨73, by decide⟩ i)
      (CT755Cell33.leafHi ⟨73, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨73, by decide⟩ i)
      (CT755Cell33.leafHi ⟨73, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5957 (main, cell 33 pos 76): `deltaX > 0` on the leaf box. -/
theorem dxp_5957 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨76, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨76, by decide⟩ i)
      (CT755Cell33.leafHi ⟨76, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨76, by decide⟩ i)
      (CT755Cell33.leafHi ⟨76, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5959 (main, cell 33 pos 78): `deltaX > 0` on the leaf box. -/
theorem dxp_5959 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨78, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨78, by decide⟩ i)
      (CT755Cell33.leafHi ⟨78, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨78, by decide⟩ i)
      (CT755Cell33.leafHi ⟨78, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5961 (main, cell 33 pos 80): `deltaX > 0` on the leaf box. -/
theorem dxp_5961 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨80, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨80, by decide⟩ i)
      (CT755Cell33.leafHi ⟨80, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨80, by decide⟩ i)
      (CT755Cell33.leafHi ⟨80, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5962 (main, cell 33 pos 81): `deltaX > 0` on the leaf box. -/
theorem dxp_5962 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨81, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨81, by decide⟩ i)
      (CT755Cell33.leafHi ⟨81, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨81, by decide⟩ i)
      (CT755Cell33.leafHi ⟨81, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5963 (main, cell 33 pos 82): `deltaX > 0` on the leaf box. -/
theorem dxp_5963 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨82, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨82, by decide⟩ i)
      (CT755Cell33.leafHi ⟨82, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨82, by decide⟩ i)
      (CT755Cell33.leafHi ⟨82, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5965 (main, cell 33 pos 84): `deltaX > 0` on the leaf box. -/
theorem dxp_5965 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨84, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨84, by decide⟩ i)
      (CT755Cell33.leafHi ⟨84, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨84, by decide⟩ i)
      (CT755Cell33.leafHi ⟨84, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5967 (main, cell 33 pos 86): `deltaX > 0` on the leaf box. -/
theorem dxp_5967 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨86, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨86, by decide⟩ i)
      (CT755Cell33.leafHi ⟨86, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨86, by decide⟩ i)
      (CT755Cell33.leafHi ⟨86, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5968 (main, cell 33 pos 87): `deltaX > 0` on the leaf box. -/
theorem dxp_5968 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨87, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨87, by decide⟩ i)
      (CT755Cell33.leafHi ⟨87, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨87, by decide⟩ i)
      (CT755Cell33.leafHi ⟨87, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5969 (main, cell 33 pos 88): `deltaX > 0` on the leaf box. -/
theorem dxp_5969 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨88, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨88, by decide⟩ i)
      (CT755Cell33.leafHi ⟨88, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨88, by decide⟩ i)
      (CT755Cell33.leafHi ⟨88, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5970 (main, cell 33 pos 89): `deltaX > 0` on the leaf box. -/
theorem dxp_5970 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨89, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨89, by decide⟩ i)
      (CT755Cell33.leafHi ⟨89, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨89, by decide⟩ i)
      (CT755Cell33.leafHi ⟨89, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5971 (main, cell 33 pos 90): `deltaX > 0` on the leaf box. -/
theorem dxp_5971 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨90, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨90, by decide⟩ i)
      (CT755Cell33.leafHi ⟨90, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨90, by decide⟩ i)
      (CT755Cell33.leafHi ⟨90, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5972 (main, cell 33 pos 91): `deltaX > 0` on the leaf box. -/
theorem dxp_5972 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨91, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨91, by decide⟩ i)
      (CT755Cell33.leafHi ⟨91, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨91, by decide⟩ i)
      (CT755Cell33.leafHi ⟨91, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5978 (main, cell 33 pos 97): `deltaX > 0` on the leaf box. -/
theorem dxp_5978 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨97, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨97, by decide⟩ i)
      (CT755Cell33.leafHi ⟨97, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨97, by decide⟩ i)
      (CT755Cell33.leafHi ⟨97, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5981 (main, cell 33 pos 100): `deltaX > 0` on the leaf box. -/
theorem dxp_5981 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨100, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨100, by decide⟩ i)
      (CT755Cell33.leafHi ⟨100, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨100, by decide⟩ i)
      (CT755Cell33.leafHi ⟨100, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5987 (main, cell 33 pos 106): `deltaX > 0` on the leaf box. -/
theorem dxp_5987 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨106, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨106, by decide⟩ i)
      (CT755Cell33.leafHi ⟨106, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨106, by decide⟩ i)
      (CT755Cell33.leafHi ⟨106, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5989 (main, cell 33 pos 108): `deltaX > 0` on the leaf box. -/
theorem dxp_5989 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨108, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨108, by decide⟩ i)
      (CT755Cell33.leafHi ⟨108, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨108, by decide⟩ i)
      (CT755Cell33.leafHi ⟨108, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5991 (main, cell 33 pos 110): `deltaX > 0` on the leaf box. -/
theorem dxp_5991 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨110, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨110, by decide⟩ i)
      (CT755Cell33.leafHi ⟨110, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨110, by decide⟩ i)
      (CT755Cell33.leafHi ⟨110, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5993 (main, cell 33 pos 112): `deltaX > 0` on the leaf box. -/
theorem dxp_5993 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨112, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨112, by decide⟩ i)
      (CT755Cell33.leafHi ⟨112, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨112, by decide⟩ i)
      (CT755Cell33.leafHi ⟨112, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5994 (main, cell 33 pos 113): `deltaX > 0` on the leaf box. -/
theorem dxp_5994 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨113, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨113, by decide⟩ i)
      (CT755Cell33.leafHi ⟨113, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨113, by decide⟩ i)
      (CT755Cell33.leafHi ⟨113, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5995 (main, cell 33 pos 114): `deltaX > 0` on the leaf box. -/
theorem dxp_5995 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨114, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨114, by decide⟩ i)
      (CT755Cell33.leafHi ⟨114, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨114, by decide⟩ i)
      (CT755Cell33.leafHi ⟨114, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5997 (main, cell 33 pos 116): `deltaX > 0` on the leaf box. -/
theorem dxp_5997 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨116, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨116, by decide⟩ i)
      (CT755Cell33.leafHi ⟨116, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨116, by decide⟩ i)
      (CT755Cell33.leafHi ⟨116, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5999 (main, cell 33 pos 118): `deltaX > 0` on the leaf box. -/
theorem dxp_5999 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨118, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨118, by decide⟩ i)
      (CT755Cell33.leafHi ⟨118, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨118, by decide⟩ i)
      (CT755Cell33.leafHi ⟨118, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6002 (main, cell 33 pos 121): `deltaX > 0` on the leaf box. -/
theorem dxp_6002 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨121, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨121, by decide⟩ i)
      (CT755Cell33.leafHi ⟨121, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨121, by decide⟩ i)
      (CT755Cell33.leafHi ⟨121, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6003 (main, cell 33 pos 122): `deltaX > 0` on the leaf box. -/
theorem dxp_6003 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨122, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨122, by decide⟩ i)
      (CT755Cell33.leafHi ⟨122, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨122, by decide⟩ i)
      (CT755Cell33.leafHi ⟨122, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6004 (main, cell 33 pos 123): `deltaX > 0` on the leaf box. -/
theorem dxp_6004 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨123, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨123, by decide⟩ i)
      (CT755Cell33.leafHi ⟨123, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨123, by decide⟩ i)
      (CT755Cell33.leafHi ⟨123, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6006 (main, cell 33 pos 125): `deltaX > 0` on the leaf box. -/
theorem dxp_6006 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨125, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨125, by decide⟩ i)
      (CT755Cell33.leafHi ⟨125, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨125, by decide⟩ i)
      (CT755Cell33.leafHi ⟨125, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6008 (main, cell 33 pos 127): `deltaX > 0` on the leaf box. -/
theorem dxp_6008 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨127, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨127, by decide⟩ i)
      (CT755Cell33.leafHi ⟨127, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨127, by decide⟩ i)
      (CT755Cell33.leafHi ⟨127, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6009 (main, cell 33 pos 128): `deltaX > 0` on the leaf box. -/
theorem dxp_6009 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨128, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨128, by decide⟩ i)
      (CT755Cell33.leafHi ⟨128, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨128, by decide⟩ i)
      (CT755Cell33.leafHi ⟨128, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6010 (main, cell 33 pos 129): `deltaX > 0` on the leaf box. -/
theorem dxp_6010 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨129, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨129, by decide⟩ i)
      (CT755Cell33.leafHi ⟨129, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨129, by decide⟩ i)
      (CT755Cell33.leafHi ⟨129, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6011 (main, cell 33 pos 130): `deltaX > 0` on the leaf box. -/
theorem dxp_6011 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨130, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨130, by decide⟩ i)
      (CT755Cell33.leafHi ⟨130, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨130, by decide⟩ i)
      (CT755Cell33.leafHi ⟨130, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6013 (main, cell 33 pos 132): `deltaX > 0` on the leaf box. -/
theorem dxp_6013 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨132, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨132, by decide⟩ i)
      (CT755Cell33.leafHi ⟨132, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨132, by decide⟩ i)
      (CT755Cell33.leafHi ⟨132, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6015 (main, cell 33 pos 134): `deltaX > 0` on the leaf box. -/
theorem dxp_6015 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨134, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨134, by decide⟩ i)
      (CT755Cell33.leafHi ⟨134, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨134, by decide⟩ i)
      (CT755Cell33.leafHi ⟨134, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6017 (main, cell 33 pos 136): `deltaX > 0` on the leaf box. -/
theorem dxp_6017 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨136, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨136, by decide⟩ i)
      (CT755Cell33.leafHi ⟨136, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨136, by decide⟩ i)
      (CT755Cell33.leafHi ⟨136, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6019 (main, cell 33 pos 138): `deltaX > 0` on the leaf box. -/
theorem dxp_6019 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨138, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨138, by decide⟩ i)
      (CT755Cell33.leafHi ⟨138, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨138, by decide⟩ i)
      (CT755Cell33.leafHi ⟨138, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6022 (main, cell 33 pos 141): `deltaX > 0` on the leaf box. -/
theorem dxp_6022 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨141, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨141, by decide⟩ i)
      (CT755Cell33.leafHi ⟨141, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨141, by decide⟩ i)
      (CT755Cell33.leafHi ⟨141, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6024 (main, cell 33 pos 143): `deltaX > 0` on the leaf box. -/
theorem dxp_6024 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨143, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨143, by decide⟩ i)
      (CT755Cell33.leafHi ⟨143, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨143, by decide⟩ i)
      (CT755Cell33.leafHi ⟨143, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6026 (main, cell 33 pos 145): `deltaX > 0` on the leaf box. -/
theorem dxp_6026 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨145, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨145, by decide⟩ i)
      (CT755Cell33.leafHi ⟨145, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨145, by decide⟩ i)
      (CT755Cell33.leafHi ⟨145, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6027 (main, cell 33 pos 146): `deltaX > 0` on the leaf box. -/
theorem dxp_6027 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨146, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨146, by decide⟩ i)
      (CT755Cell33.leafHi ⟨146, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨146, by decide⟩ i)
      (CT755Cell33.leafHi ⟨146, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6029 (main, cell 33 pos 148): `deltaX > 0` on the leaf box. -/
theorem dxp_6029 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨148, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨148, by decide⟩ i)
      (CT755Cell33.leafHi ⟨148, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨148, by decide⟩ i)
      (CT755Cell33.leafHi ⟨148, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6031 (main, cell 33 pos 150): `deltaX > 0` on the leaf box. -/
theorem dxp_6031 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨150, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨150, by decide⟩ i)
      (CT755Cell33.leafHi ⟨150, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨150, by decide⟩ i)
      (CT755Cell33.leafHi ⟨150, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6033 (main, cell 33 pos 152): `deltaX > 0` on the leaf box. -/
theorem dxp_6033 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨152, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨152, by decide⟩ i)
      (CT755Cell33.leafHi ⟨152, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨152, by decide⟩ i)
      (CT755Cell33.leafHi ⟨152, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6034 (main, cell 33 pos 153): `deltaX > 0` on the leaf box. -/
theorem dxp_6034 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨153, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨153, by decide⟩ i)
      (CT755Cell33.leafHi ⟨153, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨153, by decide⟩ i)
      (CT755Cell33.leafHi ⟨153, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6035 (main, cell 33 pos 154): `deltaX > 0` on the leaf box. -/
theorem dxp_6035 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨154, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨154, by decide⟩ i)
      (CT755Cell33.leafHi ⟨154, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨154, by decide⟩ i)
      (CT755Cell33.leafHi ⟨154, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6037 (main, cell 33 pos 156): `deltaX > 0` on the leaf box. -/
theorem dxp_6037 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨156, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨156, by decide⟩ i)
      (CT755Cell33.leafHi ⟨156, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨156, by decide⟩ i)
      (CT755Cell33.leafHi ⟨156, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6038 (main, cell 33 pos 157): `deltaX > 0` on the leaf box. -/
theorem dxp_6038 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨157, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨157, by decide⟩ i)
      (CT755Cell33.leafHi ⟨157, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨157, by decide⟩ i)
      (CT755Cell33.leafHi ⟨157, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6039 (main, cell 33 pos 158): `deltaX > 0` on the leaf box. -/
theorem dxp_6039 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨158, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨158, by decide⟩ i)
      (CT755Cell33.leafHi ⟨158, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨158, by decide⟩ i)
      (CT755Cell33.leafHi ⟨158, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6040 (main, cell 33 pos 159): `deltaX > 0` on the leaf box. -/
theorem dxp_6040 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨159, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨159, by decide⟩ i)
      (CT755Cell33.leafHi ⟨159, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨159, by decide⟩ i)
      (CT755Cell33.leafHi ⟨159, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6041 (main, cell 33 pos 160): `deltaX > 0` on the leaf box. -/
theorem dxp_6041 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨160, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨160, by decide⟩ i)
      (CT755Cell33.leafHi ⟨160, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨160, by decide⟩ i)
      (CT755Cell33.leafHi ⟨160, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6042 (main, cell 33 pos 161): `deltaX > 0` on the leaf box. -/
theorem dxp_6042 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨161, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨161, by decide⟩ i)
      (CT755Cell33.leafHi ⟨161, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨161, by decide⟩ i)
      (CT755Cell33.leafHi ⟨161, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6043 (main, cell 33 pos 162): `deltaX > 0` on the leaf box. -/
theorem dxp_6043 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨162, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨162, by decide⟩ i)
      (CT755Cell33.leafHi ⟨162, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨162, by decide⟩ i)
      (CT755Cell33.leafHi ⟨162, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6044 (main, cell 33 pos 163): `deltaX > 0` on the leaf box. -/
theorem dxp_6044 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨163, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨163, by decide⟩ i)
      (CT755Cell33.leafHi ⟨163, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨163, by decide⟩ i)
      (CT755Cell33.leafHi ⟨163, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6045 (main, cell 33 pos 164): `deltaX > 0` on the leaf box. -/
theorem dxp_6045 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨164, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨164, by decide⟩ i)
      (CT755Cell33.leafHi ⟨164, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨164, by decide⟩ i)
      (CT755Cell33.leafHi ⟨164, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6046 (main, cell 33 pos 165): `deltaX > 0` on the leaf box. -/
theorem dxp_6046 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨165, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨165, by decide⟩ i)
      (CT755Cell33.leafHi ⟨165, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨165, by decide⟩ i)
      (CT755Cell33.leafHi ⟨165, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6047 (main, cell 33 pos 166): `deltaX > 0` on the leaf box. -/
theorem dxp_6047 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨166, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨166, by decide⟩ i)
      (CT755Cell33.leafHi ⟨166, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨166, by decide⟩ i)
      (CT755Cell33.leafHi ⟨166, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6048 (main, cell 33 pos 167): `deltaX > 0` on the leaf box. -/
theorem dxp_6048 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨167, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨167, by decide⟩ i)
      (CT755Cell33.leafHi ⟨167, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨167, by decide⟩ i)
      (CT755Cell33.leafHi ⟨167, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6049 (main, cell 33 pos 168): `deltaX > 0` on the leaf box. -/
theorem dxp_6049 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨168, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨168, by decide⟩ i)
      (CT755Cell33.leafHi ⟨168, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨168, by decide⟩ i)
      (CT755Cell33.leafHi ⟨168, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6050 (main, cell 33 pos 169): `deltaX > 0` on the leaf box. -/
theorem dxp_6050 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨169, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨169, by decide⟩ i)
      (CT755Cell33.leafHi ⟨169, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨169, by decide⟩ i)
      (CT755Cell33.leafHi ⟨169, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6051 (main, cell 33 pos 170): `deltaX > 0` on the leaf box. -/
theorem dxp_6051 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨170, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨170, by decide⟩ i)
      (CT755Cell33.leafHi ⟨170, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨170, by decide⟩ i)
      (CT755Cell33.leafHi ⟨170, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6052 (main, cell 33 pos 171): `deltaX > 0` on the leaf box. -/
theorem dxp_6052 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨171, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨171, by decide⟩ i)
      (CT755Cell33.leafHi ⟨171, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨171, by decide⟩ i)
      (CT755Cell33.leafHi ⟨171, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6053 (main, cell 33 pos 172): `deltaX > 0` on the leaf box. -/
theorem dxp_6053 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨172, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨172, by decide⟩ i)
      (CT755Cell33.leafHi ⟨172, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨172, by decide⟩ i)
      (CT755Cell33.leafHi ⟨172, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6054 (main, cell 33 pos 173): `deltaX > 0` on the leaf box. -/
theorem dxp_6054 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨173, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨173, by decide⟩ i)
      (CT755Cell33.leafHi ⟨173, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨173, by decide⟩ i)
      (CT755Cell33.leafHi ⟨173, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6055 (main, cell 33 pos 174): `deltaX > 0` on the leaf box. -/
theorem dxp_6055 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨174, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨174, by decide⟩ i)
      (CT755Cell33.leafHi ⟨174, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨174, by decide⟩ i)
      (CT755Cell33.leafHi ⟨174, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6056 (main, cell 33 pos 175): `deltaX > 0` on the leaf box. -/
theorem dxp_6056 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨175, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨175, by decide⟩ i)
      (CT755Cell33.leafHi ⟨175, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨175, by decide⟩ i)
      (CT755Cell33.leafHi ⟨175, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6057 (main, cell 33 pos 176): `deltaX > 0` on the leaf box. -/
theorem dxp_6057 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨176, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨176, by decide⟩ i)
      (CT755Cell33.leafHi ⟨176, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨176, by decide⟩ i)
      (CT755Cell33.leafHi ⟨176, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6058 (main, cell 33 pos 177): `deltaX > 0` on the leaf box. -/
theorem dxp_6058 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨177, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨177, by decide⟩ i)
      (CT755Cell33.leafHi ⟨177, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨177, by decide⟩ i)
      (CT755Cell33.leafHi ⟨177, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6059 (main, cell 33 pos 178): `deltaX > 0` on the leaf box. -/
theorem dxp_6059 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨178, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨178, by decide⟩ i)
      (CT755Cell33.leafHi ⟨178, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨178, by decide⟩ i)
      (CT755Cell33.leafHi ⟨178, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6060 (main, cell 33 pos 179): `deltaX > 0` on the leaf box. -/
theorem dxp_6060 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨179, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨179, by decide⟩ i)
      (CT755Cell33.leafHi ⟨179, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨179, by decide⟩ i)
      (CT755Cell33.leafHi ⟨179, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6061 (main, cell 33 pos 180): `deltaX > 0` on the leaf box. -/
theorem dxp_6061 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨180, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨180, by decide⟩ i)
      (CT755Cell33.leafHi ⟨180, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨180, by decide⟩ i)
      (CT755Cell33.leafHi ⟨180, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6062 (main, cell 33 pos 181): `deltaX > 0` on the leaf box. -/
theorem dxp_6062 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨181, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨181, by decide⟩ i)
      (CT755Cell33.leafHi ⟨181, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨181, by decide⟩ i)
      (CT755Cell33.leafHi ⟨181, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6063 (main, cell 33 pos 182): `deltaX > 0` on the leaf box. -/
theorem dxp_6063 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨182, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨182, by decide⟩ i)
      (CT755Cell33.leafHi ⟨182, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨182, by decide⟩ i)
      (CT755Cell33.leafHi ⟨182, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6064 (main, cell 33 pos 183): `deltaX > 0` on the leaf box. -/
theorem dxp_6064 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨183, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨183, by decide⟩ i)
      (CT755Cell33.leafHi ⟨183, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨183, by decide⟩ i)
      (CT755Cell33.leafHi ⟨183, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6065 (main, cell 33 pos 184): `deltaX > 0` on the leaf box. -/
theorem dxp_6065 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨184, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨184, by decide⟩ i)
      (CT755Cell33.leafHi ⟨184, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨184, by decide⟩ i)
      (CT755Cell33.leafHi ⟨184, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6066 (main, cell 33 pos 185): `deltaX > 0` on the leaf box. -/
theorem dxp_6066 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨185, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨185, by decide⟩ i)
      (CT755Cell33.leafHi ⟨185, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨185, by decide⟩ i)
      (CT755Cell33.leafHi ⟨185, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6067 (main, cell 33 pos 186): `deltaX > 0` on the leaf box. -/
theorem dxp_6067 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨186, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨186, by decide⟩ i)
      (CT755Cell33.leafHi ⟨186, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨186, by decide⟩ i)
      (CT755Cell33.leafHi ⟨186, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6068 (main, cell 33 pos 187): `deltaX > 0` on the leaf box. -/
theorem dxp_6068 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨187, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨187, by decide⟩ i)
      (CT755Cell33.leafHi ⟨187, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨187, by decide⟩ i)
      (CT755Cell33.leafHi ⟨187, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6069 (main, cell 33 pos 188): `deltaX > 0` on the leaf box. -/
theorem dxp_6069 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨188, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨188, by decide⟩ i)
      (CT755Cell33.leafHi ⟨188, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨188, by decide⟩ i)
      (CT755Cell33.leafHi ⟨188, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6070 (main, cell 33 pos 189): `deltaX > 0` on the leaf box. -/
theorem dxp_6070 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨189, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨189, by decide⟩ i)
      (CT755Cell33.leafHi ⟨189, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨189, by decide⟩ i)
      (CT755Cell33.leafHi ⟨189, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6071 (main, cell 33 pos 190): `deltaX > 0` on the leaf box. -/
theorem dxp_6071 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨190, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨190, by decide⟩ i)
      (CT755Cell33.leafHi ⟨190, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨190, by decide⟩ i)
      (CT755Cell33.leafHi ⟨190, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6072 (main, cell 33 pos 191): `deltaX > 0` on the leaf box. -/
theorem dxp_6072 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨191, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨191, by decide⟩ i)
      (CT755Cell33.leafHi ⟨191, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨191, by decide⟩ i)
      (CT755Cell33.leafHi ⟨191, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6073 (main, cell 33 pos 192): `deltaX > 0` on the leaf box. -/
theorem dxp_6073 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨192, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨192, by decide⟩ i)
      (CT755Cell33.leafHi ⟨192, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨192, by decide⟩ i)
      (CT755Cell33.leafHi ⟨192, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6074 (main, cell 33 pos 193): `deltaX > 0` on the leaf box. -/
theorem dxp_6074 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨193, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨193, by decide⟩ i)
      (CT755Cell33.leafHi ⟨193, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨193, by decide⟩ i)
      (CT755Cell33.leafHi ⟨193, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6075 (main, cell 33 pos 194): `deltaX > 0` on the leaf box. -/
theorem dxp_6075 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨194, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨194, by decide⟩ i)
      (CT755Cell33.leafHi ⟨194, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨194, by decide⟩ i)
      (CT755Cell33.leafHi ⟨194, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6076 (main, cell 33 pos 195): `deltaX > 0` on the leaf box. -/
theorem dxp_6076 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨195, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨195, by decide⟩ i)
      (CT755Cell33.leafHi ⟨195, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨195, by decide⟩ i)
      (CT755Cell33.leafHi ⟨195, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6077 (main, cell 33 pos 196): `deltaX > 0` on the leaf box. -/
theorem dxp_6077 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨196, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨196, by decide⟩ i)
      (CT755Cell33.leafHi ⟨196, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨196, by decide⟩ i)
      (CT755Cell33.leafHi ⟨196, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6078 (main, cell 33 pos 197): `deltaX > 0` on the leaf box. -/
theorem dxp_6078 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨197, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨197, by decide⟩ i)
      (CT755Cell33.leafHi ⟨197, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨197, by decide⟩ i)
      (CT755Cell33.leafHi ⟨197, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6079 (main, cell 33 pos 198): `deltaX > 0` on the leaf box. -/
theorem dxp_6079 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨198, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨198, by decide⟩ i)
      (CT755Cell33.leafHi ⟨198, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨198, by decide⟩ i)
      (CT755Cell33.leafHi ⟨198, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6080 (main, cell 33 pos 199): `deltaX > 0` on the leaf box. -/
theorem dxp_6080 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨199, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨199, by decide⟩ i)
      (CT755Cell33.leafHi ⟨199, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨199, by decide⟩ i)
      (CT755Cell33.leafHi ⟨199, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6081 (main, cell 33 pos 200): `deltaX > 0` on the leaf box. -/
theorem dxp_6081 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨200, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨200, by decide⟩ i)
      (CT755Cell33.leafHi ⟨200, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨200, by decide⟩ i)
      (CT755Cell33.leafHi ⟨200, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6082 (main, cell 33 pos 201): `deltaX > 0` on the leaf box. -/
theorem dxp_6082 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨201, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨201, by decide⟩ i)
      (CT755Cell33.leafHi ⟨201, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨201, by decide⟩ i)
      (CT755Cell33.leafHi ⟨201, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6083 (main, cell 33 pos 202): `deltaX > 0` on the leaf box. -/
theorem dxp_6083 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨202, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨202, by decide⟩ i)
      (CT755Cell33.leafHi ⟨202, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨202, by decide⟩ i)
      (CT755Cell33.leafHi ⟨202, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6084 (main, cell 33 pos 203): `deltaX > 0` on the leaf box. -/
theorem dxp_6084 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨203, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨203, by decide⟩ i)
      (CT755Cell33.leafHi ⟨203, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨203, by decide⟩ i)
      (CT755Cell33.leafHi ⟨203, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6085 (main, cell 33 pos 204): `deltaX > 0` on the leaf box. -/
theorem dxp_6085 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨204, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨204, by decide⟩ i)
      (CT755Cell33.leafHi ⟨204, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨204, by decide⟩ i)
      (CT755Cell33.leafHi ⟨204, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6086 (main, cell 33 pos 205): `deltaX > 0` on the leaf box. -/
theorem dxp_6086 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨205, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨205, by decide⟩ i)
      (CT755Cell33.leafHi ⟨205, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨205, by decide⟩ i)
      (CT755Cell33.leafHi ⟨205, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6087 (main, cell 33 pos 206): `deltaX > 0` on the leaf box. -/
theorem dxp_6087 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨206, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨206, by decide⟩ i)
      (CT755Cell33.leafHi ⟨206, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨206, by decide⟩ i)
      (CT755Cell33.leafHi ⟨206, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6088 (main, cell 33 pos 207): `deltaX > 0` on the leaf box. -/
theorem dxp_6088 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨207, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨207, by decide⟩ i)
      (CT755Cell33.leafHi ⟨207, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨207, by decide⟩ i)
      (CT755Cell33.leafHi ⟨207, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6089 (main, cell 33 pos 208): `deltaX > 0` on the leaf box. -/
theorem dxp_6089 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨208, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨208, by decide⟩ i)
      (CT755Cell33.leafHi ⟨208, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨208, by decide⟩ i)
      (CT755Cell33.leafHi ⟨208, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6090 (main, cell 33 pos 209): `deltaX > 0` on the leaf box. -/
theorem dxp_6090 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨209, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨209, by decide⟩ i)
      (CT755Cell33.leafHi ⟨209, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨209, by decide⟩ i)
      (CT755Cell33.leafHi ⟨209, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6091 (main, cell 33 pos 210): `deltaX > 0` on the leaf box. -/
theorem dxp_6091 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨210, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨210, by decide⟩ i)
      (CT755Cell33.leafHi ⟨210, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨210, by decide⟩ i)
      (CT755Cell33.leafHi ⟨210, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6092 (main, cell 33 pos 211): `deltaX > 0` on the leaf box. -/
theorem dxp_6092 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨211, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨211, by decide⟩ i)
      (CT755Cell33.leafHi ⟨211, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨211, by decide⟩ i)
      (CT755Cell33.leafHi ⟨211, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6093 (main, cell 33 pos 212): `deltaX > 0` on the leaf box. -/
theorem dxp_6093 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨212, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨212, by decide⟩ i)
      (CT755Cell33.leafHi ⟨212, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨212, by decide⟩ i)
      (CT755Cell33.leafHi ⟨212, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6094 (main, cell 33 pos 213): `deltaX > 0` on the leaf box. -/
theorem dxp_6094 (x : Fin 6 → ℝ)
    (hx : (CT755Cell33.leafB ⟨213, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell33.leafLo ⟨213, by decide⟩ i)
      (CT755Cell33.leafHi ⟨213, by decide⟩ i))
    (fun i => halfQ (CT755Cell33.leafLo ⟨213, by decide⟩ i)
      (CT755Cell33.leafHi ⟨213, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- The cell leaves as one dispatch. -/
theorem all_leaves (j : Fin 214) : ∀ x : Fin 6 → ℝ,
    (CT755Cell33.leafB j).mem x → SB755.P x := by
  intro x hx
  fin_cases j
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨0, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨0, by decide⟩ i)
        (hx i).1)
      (dxp_5881 x hx)
      (P2LmainB119.L5881.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨1, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨1, by decide⟩ i)
        (hx i).1)
      (dxp_5882 x hx)
      (P2LmainB119.L5882.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨2, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨2, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L5883.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨3, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨3, by decide⟩ i)
        (hx i).1)
      (dxp_5884 x hx)
      (P2LmainB119.L5884.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨4, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨4, by decide⟩ i)
        (hx i).1)
      (dxp_5885 x hx)
      (P2LmainB119.L5885.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨5, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨5, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L5886.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨6, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨6, by decide⟩ i)
        (hx i).1)
      (dxp_5887 x hx)
      (P2LmainB119.L5887.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨7, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨7, by decide⟩ i)
        (hx i).1)
      (dxp_5888 x hx)
      (P2LmainB120.L5888.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨8, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨8, by decide⟩ i)
        (hx i).1)
      (dxp_5889 x hx)
      (P2LmainB120.L5889.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨9, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨9, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L5890.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨10, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨10, by decide⟩ i)
        (hx i).1)
      (dxp_5891 x hx)
      (P2LmainB120.L5891.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨11, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨11, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L5892.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨12, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨12, by decide⟩ i)
        (hx i).1)
      (dxp_5893 x hx)
      (P2LmainB120.L5893.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨13, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨13, by decide⟩ i)
        (hx i).1)
      (dxp_5894 x hx)
      (P2LmainB120.L5894.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨14, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨14, by decide⟩ i)
        (hx i).1)
      (dxp_5895 x hx)
      (P2LmainB120.L5895.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨15, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨15, by decide⟩ i)
        (hx i).1)
      (dxp_5896 x hx)
      (P2LmainB120.L5896.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨16, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨16, by decide⟩ i)
        (hx i).1)
      (dxp_5897 x hx)
      (P2LmainB120.L5897.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L5898.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨18, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨18, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L5899.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L5900.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨20, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨20, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L5901.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L5902.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨22, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨22, by decide⟩ i)
        (hx i).1)
      (dxp_5903 x hx)
      (P2LmainB120.L5903.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L5904.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨24, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨24, by decide⟩ i)
        (hx i).1)
      (dxp_5905 x hx)
      (P2LmainB120.L5905.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L5906.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨26, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨26, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L5907.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L5908.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨28, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨28, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L5909.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨29, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨29, by decide⟩ i)
        (hx i).1)
      (dxp_5910 x hx)
      (P2LmainB120.L5910.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨30, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨30, by decide⟩ i)
        (hx i).1)
      (dxp_5911 x hx)
      (P2LmainB120.L5911.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨31, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨31, by decide⟩ i)
        (hx i).1)
      (dxp_5912 x hx)
      (P2LmainB120.L5912.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨32, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨32, by decide⟩ i)
        (hx i).1)
      (dxp_5913 x hx)
      (P2LmainB120.L5913.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨33, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨33, by decide⟩ i)
        (hx i).1)
      (dxp_5914 x hx)
      (P2LmainB120.L5914.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨34, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨34, by decide⟩ i)
        (hx i).1)
      (dxp_5915 x hx)
      (P2LmainB120.L5915.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨35, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨35, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L5916.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨36, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨36, by decide⟩ i)
        (hx i).1)
      (dxp_5917 x hx)
      (P2LmainB120.L5917.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨37, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨37, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L5918.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨38, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨38, by decide⟩ i)
        (hx i).1)
      (dxp_5919 x hx)
      (P2LmainB120.L5919.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨39, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨39, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L5920.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨40, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨40, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L5921.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨41, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨41, by decide⟩ i)
        (hx i).1)
      (dxp_5922 x hx)
      (P2LmainB120.L5922.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨42, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨42, by decide⟩ i)
        (hx i).1)
      (dxp_5923 x hx)
      (P2LmainB120.L5923.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨43, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨43, by decide⟩ i)
        (hx i).1)
      (dxp_5924 x hx)
      (P2LmainB120.L5924.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨44, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨44, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L5925.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨45, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨45, by decide⟩ i)
        (hx i).1)
      (dxp_5926 x hx)
      (P2LmainB120.L5926.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨46, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨46, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L5927.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨47, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨47, by decide⟩ i)
        (hx i).1)
      (dxp_5928 x hx)
      (P2LmainB120.L5928.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨48, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨48, by decide⟩ i)
        (hx i).1)
      (dxp_5929 x hx)
      (P2LmainB120.L5929.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨49, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨49, by decide⟩ i)
        (hx i).1)
      (dxp_5930 x hx)
      (P2LmainB120.L5930.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨50, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨50, by decide⟩ i)
        (hx i).1)
      (dxp_5931 x hx)
      (P2LmainB121.L5931.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨51, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨51, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L5932.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨52, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨52, by decide⟩ i)
        (hx i).1)
      (dxp_5933 x hx)
      (P2LmainB121.L5933.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨53, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨53, by decide⟩ i)
        (hx i).1)
      (dxp_5934 x hx)
      (P2LmainB121.L5934.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨54, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨54, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L5935.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨55, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨55, by decide⟩ i)
        (hx i).1)
      (dxp_5936 x hx)
      (P2LmainB121.L5936.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨56, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨56, by decide⟩ i)
        (hx i).1)
      (dxp_5937 x hx)
      (P2LmainB121.L5937.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨57, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨57, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L5938.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨58, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨58, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L5939.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨59, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨59, by decide⟩ i)
        (hx i).1)
      (dxp_5940 x hx)
      (P2LmainB121.L5940.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨60, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨60, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L5941.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨61, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨61, by decide⟩ i)
        (hx i).1)
      (dxp_5942 x hx)
      (P2LmainB121.L5942.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨62, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨62, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L5943.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨63, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨63, by decide⟩ i)
        (hx i).1)
      (dxp_5944 x hx)
      (P2LmainB121.L5944.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨64, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨64, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L5945.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨65, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨65, by decide⟩ i)
        (hx i).1)
      (dxp_5946 x hx)
      (P2LmainB121.L5946.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨66, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨66, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L5947.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨67, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨67, by decide⟩ i)
        (hx i).1)
      (dxp_5948 x hx)
      (P2LmainB121.L5948.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨68, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨68, by decide⟩ i)
        (hx i).1)
      (dxp_5949 x hx)
      (P2LmainB121.L5949.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨69, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨69, by decide⟩ i)
        (hx i).1)
      (dxp_5950 x hx)
      (P2LmainB121.L5950.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨70, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨70, by decide⟩ i)
        (hx i).1)
      (dxp_5951 x hx)
      (P2LmainB121.L5951.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨71, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨71, by decide⟩ i)
        (hx i).1)
      (dxp_5952 x hx)
      (P2LmainB121.L5952.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨72, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨72, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L5953.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨73, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨73, by decide⟩ i)
        (hx i).1)
      (dxp_5954 x hx)
      (P2LmainB121.L5954.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨74, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨74, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L5955.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨75, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨75, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L5956.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨76, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨76, by decide⟩ i)
        (hx i).1)
      (dxp_5957 x hx)
      (P2LmainB121.L5957.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨77, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨77, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L5958.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨78, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨78, by decide⟩ i)
        (hx i).1)
      (dxp_5959 x hx)
      (P2LmainB121.L5959.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨79, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨79, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L5960.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨80, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨80, by decide⟩ i)
        (hx i).1)
      (dxp_5961 x hx)
      (P2LmainB121.L5961.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨81, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨81, by decide⟩ i)
        (hx i).1)
      (dxp_5962 x hx)
      (P2LmainB121.L5962.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨82, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨82, by decide⟩ i)
        (hx i).1)
      (dxp_5963 x hx)
      (P2LmainB121.L5963.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨83, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨83, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L5964.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨84, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨84, by decide⟩ i)
        (hx i).1)
      (dxp_5965 x hx)
      (P2LmainB121.L5965.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨85, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨85, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L5966.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨86, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨86, by decide⟩ i)
        (hx i).1)
      (dxp_5967 x hx)
      (P2LmainB121.L5967.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨87, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨87, by decide⟩ i)
        (hx i).1)
      (dxp_5968 x hx)
      (P2LmainB121.L5968.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨88, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨88, by decide⟩ i)
        (hx i).1)
      (dxp_5969 x hx)
      (P2LmainB121.L5969.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨89, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨89, by decide⟩ i)
        (hx i).1)
      (dxp_5970 x hx)
      (P2LmainB121.L5970.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨90, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨90, by decide⟩ i)
        (hx i).1)
      (dxp_5971 x hx)
      (P2LmainB122.L5971.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨91, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨91, by decide⟩ i)
        (hx i).1)
      (dxp_5972 x hx)
      (P2LmainB122.L5972.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L5973.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨93, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨93, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L5974.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L5975.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨95, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨95, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L5976.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L5977.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨97, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨97, by decide⟩ i)
        (hx i).1)
      (dxp_5978 x hx)
      (P2LmainB122.L5978.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L5979.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L5980.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨100, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨100, by decide⟩ i)
        (hx i).1)
      (dxp_5981 x hx)
      (P2LmainB122.L5981.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L5982.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L5983.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨103, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨103, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L5984.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L5985.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨105, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨105, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L5986.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨106, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨106, by decide⟩ i)
        (hx i).1)
      (dxp_5987 x hx)
      (P2LmainB122.L5987.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L5988.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨108, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨108, by decide⟩ i)
        (hx i).1)
      (dxp_5989 x hx)
      (P2LmainB122.L5989.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L5990.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨110, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨110, by decide⟩ i)
        (hx i).1)
      (dxp_5991 x hx)
      (P2LmainB122.L5991.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L5992.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨112, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨112, by decide⟩ i)
        (hx i).1)
      (dxp_5993 x hx)
      (P2LmainB122.L5993.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨113, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨113, by decide⟩ i)
        (hx i).1)
      (dxp_5994 x hx)
      (P2LmainB122.L5994.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨114, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨114, by decide⟩ i)
        (hx i).1)
      (dxp_5995 x hx)
      (P2LmainB122.L5995.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨115, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨115, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L5996.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨116, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨116, by decide⟩ i)
        (hx i).1)
      (dxp_5997 x hx)
      (P2LmainB122.L5997.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨117, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨117, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L5998.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨118, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨118, by decide⟩ i)
        (hx i).1)
      (dxp_5999 x hx)
      (P2LmainB122.L5999.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨119, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨119, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L6000.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨120, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨120, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L6001.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨121, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨121, by decide⟩ i)
        (hx i).1)
      (dxp_6002 x hx)
      (P2LmainB122.L6002.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨122, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨122, by decide⟩ i)
        (hx i).1)
      (dxp_6003 x hx)
      (P2LmainB122.L6003.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨123, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨123, by decide⟩ i)
        (hx i).1)
      (dxp_6004 x hx)
      (P2LmainB122.L6004.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨124, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨124, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L6005.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨125, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨125, by decide⟩ i)
        (hx i).1)
      (dxp_6006 x hx)
      (P2LmainB122.L6006.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨126, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨126, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L6007.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨127, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨127, by decide⟩ i)
        (hx i).1)
      (dxp_6008 x hx)
      (P2LmainB122.L6008.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨128, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨128, by decide⟩ i)
        (hx i).1)
      (dxp_6009 x hx)
      (P2LmainB122.L6009.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨129, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨129, by decide⟩ i)
        (hx i).1)
      (dxp_6010 x hx)
      (P2LmainB122.L6010.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨130, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨130, by decide⟩ i)
        (hx i).1)
      (dxp_6011 x hx)
      (P2LmainB122.L6011.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨131, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨131, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L6012.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨132, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨132, by decide⟩ i)
        (hx i).1)
      (dxp_6013 x hx)
      (P2LmainB122.L6013.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨133, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨133, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L6014.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨134, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨134, by decide⟩ i)
        (hx i).1)
      (dxp_6015 x hx)
      (P2LmainB122.L6015.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨135, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨135, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L6016.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨136, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨136, by decide⟩ i)
        (hx i).1)
      (dxp_6017 x hx)
      (P2LmainB122.L6017.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨137, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨137, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L6018.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨138, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨138, by decide⟩ i)
        (hx i).1)
      (dxp_6019 x hx)
      (P2LmainB122.L6019.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨139, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨139, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L6020.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨140, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨140, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L6021.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨141, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨141, by decide⟩ i)
        (hx i).1)
      (dxp_6022 x hx)
      (P2LmainB122.L6022.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨142, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨142, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L6023.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨143, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨143, by decide⟩ i)
        (hx i).1)
      (dxp_6024 x hx)
      (P2LmainB123.L6024.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨144, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨144, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L6025.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨145, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨145, by decide⟩ i)
        (hx i).1)
      (dxp_6026 x hx)
      (P2LmainB123.L6026.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨146, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨146, by decide⟩ i)
        (hx i).1)
      (dxp_6027 x hx)
      (P2LmainB123.L6027.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨147, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨147, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L6028.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨148, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨148, by decide⟩ i)
        (hx i).1)
      (dxp_6029 x hx)
      (P2LmainB123.L6029.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨149, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨149, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L6030.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨150, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨150, by decide⟩ i)
        (hx i).1)
      (dxp_6031 x hx)
      (P2LmainB123.L6031.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨151, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨151, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L6032.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨152, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨152, by decide⟩ i)
        (hx i).1)
      (dxp_6033 x hx)
      (P2LmainB123.L6033.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨153, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨153, by decide⟩ i)
        (hx i).1)
      (dxp_6034 x hx)
      (P2LmainB123.L6034.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨154, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨154, by decide⟩ i)
        (hx i).1)
      (dxp_6035 x hx)
      (P2LmainB123.L6035.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨155, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨155, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B10.L6036.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨156, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨156, by decide⟩ i)
        (hx i).1)
      (dxp_6037 x hx)
      (P2LmainB123.L6037.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨157, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨157, by decide⟩ i)
        (hx i).1)
      (dxp_6038 x hx)
      (P2LmainB123.L6038.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨158, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨158, by decide⟩ i)
        (hx i).1)
      (dxp_6039 x hx)
      (P2LmainB123.L6039.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨159, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨159, by decide⟩ i)
        (hx i).1)
      (dxp_6040 x hx)
      (P2LmainB123.L6040.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨160, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨160, by decide⟩ i)
        (hx i).1)
      (dxp_6041 x hx)
      (P2LmainB123.L6041.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨161, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨161, by decide⟩ i)
        (hx i).1)
      (dxp_6042 x hx)
      (P2LmainB123.L6042.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨162, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨162, by decide⟩ i)
        (hx i).1)
      (dxp_6043 x hx)
      (P2LmainB123.L6043.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨163, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨163, by decide⟩ i)
        (hx i).1)
      (dxp_6044 x hx)
      (P2LmainB123.L6044.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨164, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨164, by decide⟩ i)
        (hx i).1)
      (dxp_6045 x hx)
      (P2LmainB123.L6045.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨165, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨165, by decide⟩ i)
        (hx i).1)
      (dxp_6046 x hx)
      (P2LmainB123.L6046.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨166, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨166, by decide⟩ i)
        (hx i).1)
      (dxp_6047 x hx)
      (P2LmainB123.L6047.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨167, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨167, by decide⟩ i)
        (hx i).1)
      (dxp_6048 x hx)
      (P2LmainB123.L6048.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨168, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨168, by decide⟩ i)
        (hx i).1)
      (dxp_6049 x hx)
      (P2LmainB123.L6049.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨169, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨169, by decide⟩ i)
        (hx i).1)
      (dxp_6050 x hx)
      (P2LmainB123.L6050.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨170, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨170, by decide⟩ i)
        (hx i).1)
      (dxp_6051 x hx)
      (P2LmainB123.L6051.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨171, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨171, by decide⟩ i)
        (hx i).1)
      (dxp_6052 x hx)
      (P2LmainB123.L6052.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨172, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨172, by decide⟩ i)
        (hx i).1)
      (dxp_6053 x hx)
      (P2LmainB123.L6053.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨173, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨173, by decide⟩ i)
        (hx i).1)
      (dxp_6054 x hx)
      (P2LmainB124.L6054.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨174, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨174, by decide⟩ i)
        (hx i).1)
      (dxp_6055 x hx)
      (P2LmainB124.L6055.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨175, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨175, by decide⟩ i)
        (hx i).1)
      (dxp_6056 x hx)
      (P2LmainB124.L6056.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨176, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨176, by decide⟩ i)
        (hx i).1)
      (dxp_6057 x hx)
      (P2LmainB124.L6057.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨177, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨177, by decide⟩ i)
        (hx i).1)
      (dxp_6058 x hx)
      (P2LmainB124.L6058.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨178, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨178, by decide⟩ i)
        (hx i).1)
      (dxp_6059 x hx)
      (P2LmainB124.L6059.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨179, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨179, by decide⟩ i)
        (hx i).1)
      (dxp_6060 x hx)
      (P2LmainB124.L6060.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨180, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨180, by decide⟩ i)
        (hx i).1)
      (dxp_6061 x hx)
      (P2LmainB124.L6061.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨181, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨181, by decide⟩ i)
        (hx i).1)
      (dxp_6062 x hx)
      (P2LmainB124.L6062.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨182, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨182, by decide⟩ i)
        (hx i).1)
      (dxp_6063 x hx)
      (P2LmainB124.L6063.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨183, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨183, by decide⟩ i)
        (hx i).1)
      (dxp_6064 x hx)
      (P2LmainB124.L6064.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨184, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨184, by decide⟩ i)
        (hx i).1)
      (dxp_6065 x hx)
      (P2LmainB124.L6065.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨185, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨185, by decide⟩ i)
        (hx i).1)
      (dxp_6066 x hx)
      (P2LmainB124.L6066.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨186, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨186, by decide⟩ i)
        (hx i).1)
      (dxp_6067 x hx)
      (P2LmainB124.L6067.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨187, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨187, by decide⟩ i)
        (hx i).1)
      (dxp_6068 x hx)
      (P2LmainB124.L6068.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨188, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨188, by decide⟩ i)
        (hx i).1)
      (dxp_6069 x hx)
      (P2LmainB124.L6069.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨189, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨189, by decide⟩ i)
        (hx i).1)
      (dxp_6070 x hx)
      (P2LmainB124.L6070.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨190, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨190, by decide⟩ i)
        (hx i).1)
      (dxp_6071 x hx)
      (P2LmainB124.L6071.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨191, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨191, by decide⟩ i)
        (hx i).1)
      (dxp_6072 x hx)
      (P2LmainB124.L6072.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨192, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨192, by decide⟩ i)
        (hx i).1)
      (dxp_6073 x hx)
      (P2LmainB124.L6073.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨193, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨193, by decide⟩ i)
        (hx i).1)
      (dxp_6074 x hx)
      (P2LmainB124.L6074.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨194, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨194, by decide⟩ i)
        (hx i).1)
      (dxp_6075 x hx)
      (P2LmainB124.L6075.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨195, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨195, by decide⟩ i)
        (hx i).1)
      (dxp_6076 x hx)
      (P2LmainB124.L6076.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨196, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨196, by decide⟩ i)
        (hx i).1)
      (dxp_6077 x hx)
      (P2LmainB124.L6077.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨197, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨197, by decide⟩ i)
        (hx i).1)
      (dxp_6078 x hx)
      (P2LmainB124.L6078.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨198, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨198, by decide⟩ i)
        (hx i).1)
      (dxp_6079 x hx)
      (P2LmainB125.L6079.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨199, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨199, by decide⟩ i)
        (hx i).1)
      (dxp_6080 x hx)
      (P2LmainB125.L6080.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨200, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨200, by decide⟩ i)
        (hx i).1)
      (dxp_6081 x hx)
      (P2LmainB125.L6081.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨201, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨201, by decide⟩ i)
        (hx i).1)
      (dxp_6082 x hx)
      (P2LmainB125.L6082.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨202, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨202, by decide⟩ i)
        (hx i).1)
      (dxp_6083 x hx)
      (P2LmainB125.L6083.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨203, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨203, by decide⟩ i)
        (hx i).1)
      (dxp_6084 x hx)
      (P2LmainB125.L6084.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨204, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨204, by decide⟩ i)
        (hx i).1)
      (dxp_6085 x hx)
      (P2LmainB125.L6085.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨205, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨205, by decide⟩ i)
        (hx i).1)
      (dxp_6086 x hx)
      (P2LmainB125.L6086.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨206, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨206, by decide⟩ i)
        (hx i).1)
      (dxp_6087 x hx)
      (P2LmainB125.L6087.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨207, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨207, by decide⟩ i)
        (hx i).1)
      (dxp_6088 x hx)
      (P2LmainB125.L6088.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨208, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨208, by decide⟩ i)
        (hx i).1)
      (dxp_6089 x hx)
      (P2LmainB125.L6089.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨209, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨209, by decide⟩ i)
        (hx i).1)
      (dxp_6090 x hx)
      (P2LmainB125.L6090.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨210, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨210, by decide⟩ i)
        (hx i).1)
      (dxp_6091 x hx)
      (P2LmainB125.L6091.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨211, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨211, by decide⟩ i)
        (hx i).1)
      (dxp_6092 x hx)
      (P2LmainB125.L6092.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨212, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨212, by decide⟩ i)
        (hx i).1)
      (dxp_6093 x hx)
      (P2LmainB125.L6093.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell33.leafLo ⟨213, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨213, by decide⟩ i)
        (hx i).1)
      (dxp_6094 x hx)
      (P2LmainB125.L6094.target_pos x hx)

/-- **Cell cover**: the whole cell box satisfies the cover predicate. -/
theorem cell_cover (x : Fin 6 → ℝ) (hx : (SB755.cellBox 33).mem x) :
    SB755.P x :=
  CT755Cell33.coverTree_covers (fun j => all_leaves j) x hx

end

#print axioms cell_cover

end RT755Cell33
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
