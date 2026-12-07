/-
P2RT38 — lane `t11-222-land-w1` (2026-12-06).

Cell 38: 35 leaves (main:35).
Per-leaf disjunct dispatch + the cell cover through `CT755Cell38.coverTree`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.DeltaXTaylor
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Disj
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB143
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB144
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB145

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot755
namespace RT755Cell38

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero toQ_lt toQ_dZero)

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section

/-- Every cell leaf box has a strictly positive lower corner. -/
theorem leafLo_pos (j : Fin 35) (i : Fin 6) :
    (0 : ℚ) < ((CT755Cell38.leafLo j i).toQ) := by
  have h : (dZero.lt (CT755Cell38.leafLo j i)) = true := by
    revert j i
    decide +kernel
  have h2 := (toQ_lt dZero (CT755Cell38.leafLo j i)).mp h
  rwa [toQ_dZero] at h2

/-- Leaf 6865 (main, cell 38 pos 0): `deltaX > 0` on the leaf box. -/
theorem dxp_6865 (x : Fin 6 → ℝ)
    (hx : (CT755Cell38.leafB ⟨0, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell38.leafLo ⟨0, by decide⟩ i)
      (CT755Cell38.leafHi ⟨0, by decide⟩ i))
    (fun i => halfQ (CT755Cell38.leafLo ⟨0, by decide⟩ i)
      (CT755Cell38.leafHi ⟨0, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6866 (main, cell 38 pos 1): `deltaX > 0` on the leaf box. -/
theorem dxp_6866 (x : Fin 6 → ℝ)
    (hx : (CT755Cell38.leafB ⟨1, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell38.leafLo ⟨1, by decide⟩ i)
      (CT755Cell38.leafHi ⟨1, by decide⟩ i))
    (fun i => halfQ (CT755Cell38.leafLo ⟨1, by decide⟩ i)
      (CT755Cell38.leafHi ⟨1, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6867 (main, cell 38 pos 2): `deltaX > 0` on the leaf box. -/
theorem dxp_6867 (x : Fin 6 → ℝ)
    (hx : (CT755Cell38.leafB ⟨2, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell38.leafLo ⟨2, by decide⟩ i)
      (CT755Cell38.leafHi ⟨2, by decide⟩ i))
    (fun i => halfQ (CT755Cell38.leafLo ⟨2, by decide⟩ i)
      (CT755Cell38.leafHi ⟨2, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6868 (main, cell 38 pos 3): `deltaX > 0` on the leaf box. -/
theorem dxp_6868 (x : Fin 6 → ℝ)
    (hx : (CT755Cell38.leafB ⟨3, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell38.leafLo ⟨3, by decide⟩ i)
      (CT755Cell38.leafHi ⟨3, by decide⟩ i))
    (fun i => halfQ (CT755Cell38.leafLo ⟨3, by decide⟩ i)
      (CT755Cell38.leafHi ⟨3, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6869 (main, cell 38 pos 4): `deltaX > 0` on the leaf box. -/
theorem dxp_6869 (x : Fin 6 → ℝ)
    (hx : (CT755Cell38.leafB ⟨4, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell38.leafLo ⟨4, by decide⟩ i)
      (CT755Cell38.leafHi ⟨4, by decide⟩ i))
    (fun i => halfQ (CT755Cell38.leafLo ⟨4, by decide⟩ i)
      (CT755Cell38.leafHi ⟨4, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6870 (main, cell 38 pos 5): `deltaX > 0` on the leaf box. -/
theorem dxp_6870 (x : Fin 6 → ℝ)
    (hx : (CT755Cell38.leafB ⟨5, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell38.leafLo ⟨5, by decide⟩ i)
      (CT755Cell38.leafHi ⟨5, by decide⟩ i))
    (fun i => halfQ (CT755Cell38.leafLo ⟨5, by decide⟩ i)
      (CT755Cell38.leafHi ⟨5, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6871 (main, cell 38 pos 6): `deltaX > 0` on the leaf box. -/
theorem dxp_6871 (x : Fin 6 → ℝ)
    (hx : (CT755Cell38.leafB ⟨6, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell38.leafLo ⟨6, by decide⟩ i)
      (CT755Cell38.leafHi ⟨6, by decide⟩ i))
    (fun i => halfQ (CT755Cell38.leafLo ⟨6, by decide⟩ i)
      (CT755Cell38.leafHi ⟨6, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6872 (main, cell 38 pos 7): `deltaX > 0` on the leaf box. -/
theorem dxp_6872 (x : Fin 6 → ℝ)
    (hx : (CT755Cell38.leafB ⟨7, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell38.leafLo ⟨7, by decide⟩ i)
      (CT755Cell38.leafHi ⟨7, by decide⟩ i))
    (fun i => halfQ (CT755Cell38.leafLo ⟨7, by decide⟩ i)
      (CT755Cell38.leafHi ⟨7, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6873 (main, cell 38 pos 8): `deltaX > 0` on the leaf box. -/
theorem dxp_6873 (x : Fin 6 → ℝ)
    (hx : (CT755Cell38.leafB ⟨8, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell38.leafLo ⟨8, by decide⟩ i)
      (CT755Cell38.leafHi ⟨8, by decide⟩ i))
    (fun i => halfQ (CT755Cell38.leafLo ⟨8, by decide⟩ i)
      (CT755Cell38.leafHi ⟨8, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6874 (main, cell 38 pos 9): `deltaX > 0` on the leaf box. -/
theorem dxp_6874 (x : Fin 6 → ℝ)
    (hx : (CT755Cell38.leafB ⟨9, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell38.leafLo ⟨9, by decide⟩ i)
      (CT755Cell38.leafHi ⟨9, by decide⟩ i))
    (fun i => halfQ (CT755Cell38.leafLo ⟨9, by decide⟩ i)
      (CT755Cell38.leafHi ⟨9, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6875 (main, cell 38 pos 10): `deltaX > 0` on the leaf box. -/
theorem dxp_6875 (x : Fin 6 → ℝ)
    (hx : (CT755Cell38.leafB ⟨10, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell38.leafLo ⟨10, by decide⟩ i)
      (CT755Cell38.leafHi ⟨10, by decide⟩ i))
    (fun i => halfQ (CT755Cell38.leafLo ⟨10, by decide⟩ i)
      (CT755Cell38.leafHi ⟨10, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6876 (main, cell 38 pos 11): `deltaX > 0` on the leaf box. -/
theorem dxp_6876 (x : Fin 6 → ℝ)
    (hx : (CT755Cell38.leafB ⟨11, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell38.leafLo ⟨11, by decide⟩ i)
      (CT755Cell38.leafHi ⟨11, by decide⟩ i))
    (fun i => halfQ (CT755Cell38.leafLo ⟨11, by decide⟩ i)
      (CT755Cell38.leafHi ⟨11, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6877 (main, cell 38 pos 12): `deltaX > 0` on the leaf box. -/
theorem dxp_6877 (x : Fin 6 → ℝ)
    (hx : (CT755Cell38.leafB ⟨12, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell38.leafLo ⟨12, by decide⟩ i)
      (CT755Cell38.leafHi ⟨12, by decide⟩ i))
    (fun i => halfQ (CT755Cell38.leafLo ⟨12, by decide⟩ i)
      (CT755Cell38.leafHi ⟨12, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6878 (main, cell 38 pos 13): `deltaX > 0` on the leaf box. -/
theorem dxp_6878 (x : Fin 6 → ℝ)
    (hx : (CT755Cell38.leafB ⟨13, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell38.leafLo ⟨13, by decide⟩ i)
      (CT755Cell38.leafHi ⟨13, by decide⟩ i))
    (fun i => halfQ (CT755Cell38.leafLo ⟨13, by decide⟩ i)
      (CT755Cell38.leafHi ⟨13, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6879 (main, cell 38 pos 14): `deltaX > 0` on the leaf box. -/
theorem dxp_6879 (x : Fin 6 → ℝ)
    (hx : (CT755Cell38.leafB ⟨14, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell38.leafLo ⟨14, by decide⟩ i)
      (CT755Cell38.leafHi ⟨14, by decide⟩ i))
    (fun i => halfQ (CT755Cell38.leafLo ⟨14, by decide⟩ i)
      (CT755Cell38.leafHi ⟨14, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6880 (main, cell 38 pos 15): `deltaX > 0` on the leaf box. -/
theorem dxp_6880 (x : Fin 6 → ℝ)
    (hx : (CT755Cell38.leafB ⟨15, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell38.leafLo ⟨15, by decide⟩ i)
      (CT755Cell38.leafHi ⟨15, by decide⟩ i))
    (fun i => halfQ (CT755Cell38.leafLo ⟨15, by decide⟩ i)
      (CT755Cell38.leafHi ⟨15, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6881 (main, cell 38 pos 16): `deltaX > 0` on the leaf box. -/
theorem dxp_6881 (x : Fin 6 → ℝ)
    (hx : (CT755Cell38.leafB ⟨16, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell38.leafLo ⟨16, by decide⟩ i)
      (CT755Cell38.leafHi ⟨16, by decide⟩ i))
    (fun i => halfQ (CT755Cell38.leafLo ⟨16, by decide⟩ i)
      (CT755Cell38.leafHi ⟨16, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6882 (main, cell 38 pos 17): `deltaX > 0` on the leaf box. -/
theorem dxp_6882 (x : Fin 6 → ℝ)
    (hx : (CT755Cell38.leafB ⟨17, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell38.leafLo ⟨17, by decide⟩ i)
      (CT755Cell38.leafHi ⟨17, by decide⟩ i))
    (fun i => halfQ (CT755Cell38.leafLo ⟨17, by decide⟩ i)
      (CT755Cell38.leafHi ⟨17, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6883 (main, cell 38 pos 18): `deltaX > 0` on the leaf box. -/
theorem dxp_6883 (x : Fin 6 → ℝ)
    (hx : (CT755Cell38.leafB ⟨18, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell38.leafLo ⟨18, by decide⟩ i)
      (CT755Cell38.leafHi ⟨18, by decide⟩ i))
    (fun i => halfQ (CT755Cell38.leafLo ⟨18, by decide⟩ i)
      (CT755Cell38.leafHi ⟨18, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6884 (main, cell 38 pos 19): `deltaX > 0` on the leaf box. -/
theorem dxp_6884 (x : Fin 6 → ℝ)
    (hx : (CT755Cell38.leafB ⟨19, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell38.leafLo ⟨19, by decide⟩ i)
      (CT755Cell38.leafHi ⟨19, by decide⟩ i))
    (fun i => halfQ (CT755Cell38.leafLo ⟨19, by decide⟩ i)
      (CT755Cell38.leafHi ⟨19, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6885 (main, cell 38 pos 20): `deltaX > 0` on the leaf box. -/
theorem dxp_6885 (x : Fin 6 → ℝ)
    (hx : (CT755Cell38.leafB ⟨20, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell38.leafLo ⟨20, by decide⟩ i)
      (CT755Cell38.leafHi ⟨20, by decide⟩ i))
    (fun i => halfQ (CT755Cell38.leafLo ⟨20, by decide⟩ i)
      (CT755Cell38.leafHi ⟨20, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6886 (main, cell 38 pos 21): `deltaX > 0` on the leaf box. -/
theorem dxp_6886 (x : Fin 6 → ℝ)
    (hx : (CT755Cell38.leafB ⟨21, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell38.leafLo ⟨21, by decide⟩ i)
      (CT755Cell38.leafHi ⟨21, by decide⟩ i))
    (fun i => halfQ (CT755Cell38.leafLo ⟨21, by decide⟩ i)
      (CT755Cell38.leafHi ⟨21, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6887 (main, cell 38 pos 22): `deltaX > 0` on the leaf box. -/
theorem dxp_6887 (x : Fin 6 → ℝ)
    (hx : (CT755Cell38.leafB ⟨22, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell38.leafLo ⟨22, by decide⟩ i)
      (CT755Cell38.leafHi ⟨22, by decide⟩ i))
    (fun i => halfQ (CT755Cell38.leafLo ⟨22, by decide⟩ i)
      (CT755Cell38.leafHi ⟨22, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6888 (main, cell 38 pos 23): `deltaX > 0` on the leaf box. -/
theorem dxp_6888 (x : Fin 6 → ℝ)
    (hx : (CT755Cell38.leafB ⟨23, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell38.leafLo ⟨23, by decide⟩ i)
      (CT755Cell38.leafHi ⟨23, by decide⟩ i))
    (fun i => halfQ (CT755Cell38.leafLo ⟨23, by decide⟩ i)
      (CT755Cell38.leafHi ⟨23, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6889 (main, cell 38 pos 24): `deltaX > 0` on the leaf box. -/
theorem dxp_6889 (x : Fin 6 → ℝ)
    (hx : (CT755Cell38.leafB ⟨24, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell38.leafLo ⟨24, by decide⟩ i)
      (CT755Cell38.leafHi ⟨24, by decide⟩ i))
    (fun i => halfQ (CT755Cell38.leafLo ⟨24, by decide⟩ i)
      (CT755Cell38.leafHi ⟨24, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6890 (main, cell 38 pos 25): `deltaX > 0` on the leaf box. -/
theorem dxp_6890 (x : Fin 6 → ℝ)
    (hx : (CT755Cell38.leafB ⟨25, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell38.leafLo ⟨25, by decide⟩ i)
      (CT755Cell38.leafHi ⟨25, by decide⟩ i))
    (fun i => halfQ (CT755Cell38.leafLo ⟨25, by decide⟩ i)
      (CT755Cell38.leafHi ⟨25, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6891 (main, cell 38 pos 26): `deltaX > 0` on the leaf box. -/
theorem dxp_6891 (x : Fin 6 → ℝ)
    (hx : (CT755Cell38.leafB ⟨26, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell38.leafLo ⟨26, by decide⟩ i)
      (CT755Cell38.leafHi ⟨26, by decide⟩ i))
    (fun i => halfQ (CT755Cell38.leafLo ⟨26, by decide⟩ i)
      (CT755Cell38.leafHi ⟨26, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6892 (main, cell 38 pos 27): `deltaX > 0` on the leaf box. -/
theorem dxp_6892 (x : Fin 6 → ℝ)
    (hx : (CT755Cell38.leafB ⟨27, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell38.leafLo ⟨27, by decide⟩ i)
      (CT755Cell38.leafHi ⟨27, by decide⟩ i))
    (fun i => halfQ (CT755Cell38.leafLo ⟨27, by decide⟩ i)
      (CT755Cell38.leafHi ⟨27, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6893 (main, cell 38 pos 28): `deltaX > 0` on the leaf box. -/
theorem dxp_6893 (x : Fin 6 → ℝ)
    (hx : (CT755Cell38.leafB ⟨28, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell38.leafLo ⟨28, by decide⟩ i)
      (CT755Cell38.leafHi ⟨28, by decide⟩ i))
    (fun i => halfQ (CT755Cell38.leafLo ⟨28, by decide⟩ i)
      (CT755Cell38.leafHi ⟨28, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6894 (main, cell 38 pos 29): `deltaX > 0` on the leaf box. -/
theorem dxp_6894 (x : Fin 6 → ℝ)
    (hx : (CT755Cell38.leafB ⟨29, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell38.leafLo ⟨29, by decide⟩ i)
      (CT755Cell38.leafHi ⟨29, by decide⟩ i))
    (fun i => halfQ (CT755Cell38.leafLo ⟨29, by decide⟩ i)
      (CT755Cell38.leafHi ⟨29, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6895 (main, cell 38 pos 30): `deltaX > 0` on the leaf box. -/
theorem dxp_6895 (x : Fin 6 → ℝ)
    (hx : (CT755Cell38.leafB ⟨30, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell38.leafLo ⟨30, by decide⟩ i)
      (CT755Cell38.leafHi ⟨30, by decide⟩ i))
    (fun i => halfQ (CT755Cell38.leafLo ⟨30, by decide⟩ i)
      (CT755Cell38.leafHi ⟨30, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6896 (main, cell 38 pos 31): `deltaX > 0` on the leaf box. -/
theorem dxp_6896 (x : Fin 6 → ℝ)
    (hx : (CT755Cell38.leafB ⟨31, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell38.leafLo ⟨31, by decide⟩ i)
      (CT755Cell38.leafHi ⟨31, by decide⟩ i))
    (fun i => halfQ (CT755Cell38.leafLo ⟨31, by decide⟩ i)
      (CT755Cell38.leafHi ⟨31, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6897 (main, cell 38 pos 32): `deltaX > 0` on the leaf box. -/
theorem dxp_6897 (x : Fin 6 → ℝ)
    (hx : (CT755Cell38.leafB ⟨32, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell38.leafLo ⟨32, by decide⟩ i)
      (CT755Cell38.leafHi ⟨32, by decide⟩ i))
    (fun i => halfQ (CT755Cell38.leafLo ⟨32, by decide⟩ i)
      (CT755Cell38.leafHi ⟨32, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6898 (main, cell 38 pos 33): `deltaX > 0` on the leaf box. -/
theorem dxp_6898 (x : Fin 6 → ℝ)
    (hx : (CT755Cell38.leafB ⟨33, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell38.leafLo ⟨33, by decide⟩ i)
      (CT755Cell38.leafHi ⟨33, by decide⟩ i))
    (fun i => halfQ (CT755Cell38.leafLo ⟨33, by decide⟩ i)
      (CT755Cell38.leafHi ⟨33, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 6899 (main, cell 38 pos 34): `deltaX > 0` on the leaf box. -/
theorem dxp_6899 (x : Fin 6 → ℝ)
    (hx : (CT755Cell38.leafB ⟨34, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell38.leafLo ⟨34, by decide⟩ i)
      (CT755Cell38.leafHi ⟨34, by decide⟩ i))
    (fun i => halfQ (CT755Cell38.leafLo ⟨34, by decide⟩ i)
      (CT755Cell38.leafHi ⟨34, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- The cell leaves as one dispatch. -/
theorem all_leaves (j : Fin 35) : ∀ x : Fin 6 → ℝ,
    (CT755Cell38.leafB j).mem x → SB755.P x := by
  intro x hx
  fin_cases j
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell38.leafLo ⟨0, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨0, by decide⟩ i)
        (hx i).1)
      (dxp_6865 x hx)
      (P2LmainB143.L6865.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell38.leafLo ⟨1, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨1, by decide⟩ i)
        (hx i).1)
      (dxp_6866 x hx)
      (P2LmainB143.L6866.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell38.leafLo ⟨2, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨2, by decide⟩ i)
        (hx i).1)
      (dxp_6867 x hx)
      (P2LmainB143.L6867.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell38.leafLo ⟨3, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨3, by decide⟩ i)
        (hx i).1)
      (dxp_6868 x hx)
      (P2LmainB143.L6868.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell38.leafLo ⟨4, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨4, by decide⟩ i)
        (hx i).1)
      (dxp_6869 x hx)
      (P2LmainB144.L6869.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell38.leafLo ⟨5, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨5, by decide⟩ i)
        (hx i).1)
      (dxp_6870 x hx)
      (P2LmainB144.L6870.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell38.leafLo ⟨6, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨6, by decide⟩ i)
        (hx i).1)
      (dxp_6871 x hx)
      (P2LmainB144.L6871.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell38.leafLo ⟨7, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨7, by decide⟩ i)
        (hx i).1)
      (dxp_6872 x hx)
      (P2LmainB144.L6872.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell38.leafLo ⟨8, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨8, by decide⟩ i)
        (hx i).1)
      (dxp_6873 x hx)
      (P2LmainB144.L6873.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell38.leafLo ⟨9, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨9, by decide⟩ i)
        (hx i).1)
      (dxp_6874 x hx)
      (P2LmainB144.L6874.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell38.leafLo ⟨10, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨10, by decide⟩ i)
        (hx i).1)
      (dxp_6875 x hx)
      (P2LmainB144.L6875.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell38.leafLo ⟨11, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨11, by decide⟩ i)
        (hx i).1)
      (dxp_6876 x hx)
      (P2LmainB144.L6876.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell38.leafLo ⟨12, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨12, by decide⟩ i)
        (hx i).1)
      (dxp_6877 x hx)
      (P2LmainB144.L6877.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell38.leafLo ⟨13, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨13, by decide⟩ i)
        (hx i).1)
      (dxp_6878 x hx)
      (P2LmainB144.L6878.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell38.leafLo ⟨14, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨14, by decide⟩ i)
        (hx i).1)
      (dxp_6879 x hx)
      (P2LmainB144.L6879.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell38.leafLo ⟨15, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨15, by decide⟩ i)
        (hx i).1)
      (dxp_6880 x hx)
      (P2LmainB144.L6880.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell38.leafLo ⟨16, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨16, by decide⟩ i)
        (hx i).1)
      (dxp_6881 x hx)
      (P2LmainB144.L6881.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell38.leafLo ⟨17, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨17, by decide⟩ i)
        (hx i).1)
      (dxp_6882 x hx)
      (P2LmainB144.L6882.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell38.leafLo ⟨18, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨18, by decide⟩ i)
        (hx i).1)
      (dxp_6883 x hx)
      (P2LmainB144.L6883.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell38.leafLo ⟨19, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨19, by decide⟩ i)
        (hx i).1)
      (dxp_6884 x hx)
      (P2LmainB144.L6884.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell38.leafLo ⟨20, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨20, by decide⟩ i)
        (hx i).1)
      (dxp_6885 x hx)
      (P2LmainB144.L6885.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell38.leafLo ⟨21, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨21, by decide⟩ i)
        (hx i).1)
      (dxp_6886 x hx)
      (P2LmainB144.L6886.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell38.leafLo ⟨22, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨22, by decide⟩ i)
        (hx i).1)
      (dxp_6887 x hx)
      (P2LmainB144.L6887.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell38.leafLo ⟨23, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨23, by decide⟩ i)
        (hx i).1)
      (dxp_6888 x hx)
      (P2LmainB144.L6888.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell38.leafLo ⟨24, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨24, by decide⟩ i)
        (hx i).1)
      (dxp_6889 x hx)
      (P2LmainB144.L6889.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell38.leafLo ⟨25, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨25, by decide⟩ i)
        (hx i).1)
      (dxp_6890 x hx)
      (P2LmainB144.L6890.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell38.leafLo ⟨26, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨26, by decide⟩ i)
        (hx i).1)
      (dxp_6891 x hx)
      (P2LmainB144.L6891.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell38.leafLo ⟨27, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨27, by decide⟩ i)
        (hx i).1)
      (dxp_6892 x hx)
      (P2LmainB144.L6892.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell38.leafLo ⟨28, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨28, by decide⟩ i)
        (hx i).1)
      (dxp_6893 x hx)
      (P2LmainB144.L6893.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell38.leafLo ⟨29, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨29, by decide⟩ i)
        (hx i).1)
      (dxp_6894 x hx)
      (P2LmainB145.L6894.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell38.leafLo ⟨30, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨30, by decide⟩ i)
        (hx i).1)
      (dxp_6895 x hx)
      (P2LmainB145.L6895.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell38.leafLo ⟨31, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨31, by decide⟩ i)
        (hx i).1)
      (dxp_6896 x hx)
      (P2LmainB145.L6896.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell38.leafLo ⟨32, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨32, by decide⟩ i)
        (hx i).1)
      (dxp_6897 x hx)
      (P2LmainB145.L6897.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell38.leafLo ⟨33, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨33, by decide⟩ i)
        (hx i).1)
      (dxp_6898 x hx)
      (P2LmainB145.L6898.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell38.leafLo ⟨34, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨34, by decide⟩ i)
        (hx i).1)
      (dxp_6899 x hx)
      (P2LmainB145.L6899.target_pos x hx)

/-- **Cell cover**: the whole cell box satisfies the cover predicate. -/
theorem cell_cover (x : Fin 6 → ℝ) (hx : (SB755.cellBox 38).mem x) :
    SB755.P x :=
  CT755Cell38.coverTree_covers (fun j => all_leaves j) x hx

end

#print axioms cell_cover

end RT755Cell38
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
