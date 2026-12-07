/-
P2RT47 — lane `t11-222-land-w1` (2026-12-06).

Cell 47: 33 leaves (main:33).
Per-leaf disjunct dispatch + the cell cover through `CT755Cell47.coverTree`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.DeltaXTaylor
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Disj
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB175
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB176
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB177

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot755
namespace RT755Cell47

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero toQ_lt toQ_dZero)

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section

/-- Every cell leaf box has a strictly positive lower corner. -/
theorem leafLo_pos (j : Fin 33) (i : Fin 6) :
    (0 : ℚ) < ((CT755Cell47.leafLo j i).toQ) := by
  have h : (dZero.lt (CT755Cell47.leafLo j i)) = true := by
    revert j i
    decide +kernel
  have h2 := (toQ_lt dZero (CT755Cell47.leafLo j i)).mp h
  rwa [toQ_dZero] at h2

/-- Leaf 7975 (main, cell 47 pos 0): `deltaX > 0` on the leaf box. -/
theorem dxp_7975 (x : Fin 6 → ℝ)
    (hx : (CT755Cell47.leafB ⟨0, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell47.leafLo ⟨0, by decide⟩ i)
      (CT755Cell47.leafHi ⟨0, by decide⟩ i))
    (fun i => halfQ (CT755Cell47.leafLo ⟨0, by decide⟩ i)
      (CT755Cell47.leafHi ⟨0, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7976 (main, cell 47 pos 1): `deltaX > 0` on the leaf box. -/
theorem dxp_7976 (x : Fin 6 → ℝ)
    (hx : (CT755Cell47.leafB ⟨1, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell47.leafLo ⟨1, by decide⟩ i)
      (CT755Cell47.leafHi ⟨1, by decide⟩ i))
    (fun i => halfQ (CT755Cell47.leafLo ⟨1, by decide⟩ i)
      (CT755Cell47.leafHi ⟨1, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7977 (main, cell 47 pos 2): `deltaX > 0` on the leaf box. -/
theorem dxp_7977 (x : Fin 6 → ℝ)
    (hx : (CT755Cell47.leafB ⟨2, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell47.leafLo ⟨2, by decide⟩ i)
      (CT755Cell47.leafHi ⟨2, by decide⟩ i))
    (fun i => halfQ (CT755Cell47.leafLo ⟨2, by decide⟩ i)
      (CT755Cell47.leafHi ⟨2, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7978 (main, cell 47 pos 3): `deltaX > 0` on the leaf box. -/
theorem dxp_7978 (x : Fin 6 → ℝ)
    (hx : (CT755Cell47.leafB ⟨3, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell47.leafLo ⟨3, by decide⟩ i)
      (CT755Cell47.leafHi ⟨3, by decide⟩ i))
    (fun i => halfQ (CT755Cell47.leafLo ⟨3, by decide⟩ i)
      (CT755Cell47.leafHi ⟨3, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7979 (main, cell 47 pos 4): `deltaX > 0` on the leaf box. -/
theorem dxp_7979 (x : Fin 6 → ℝ)
    (hx : (CT755Cell47.leafB ⟨4, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell47.leafLo ⟨4, by decide⟩ i)
      (CT755Cell47.leafHi ⟨4, by decide⟩ i))
    (fun i => halfQ (CT755Cell47.leafLo ⟨4, by decide⟩ i)
      (CT755Cell47.leafHi ⟨4, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7980 (main, cell 47 pos 5): `deltaX > 0` on the leaf box. -/
theorem dxp_7980 (x : Fin 6 → ℝ)
    (hx : (CT755Cell47.leafB ⟨5, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell47.leafLo ⟨5, by decide⟩ i)
      (CT755Cell47.leafHi ⟨5, by decide⟩ i))
    (fun i => halfQ (CT755Cell47.leafLo ⟨5, by decide⟩ i)
      (CT755Cell47.leafHi ⟨5, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7981 (main, cell 47 pos 6): `deltaX > 0` on the leaf box. -/
theorem dxp_7981 (x : Fin 6 → ℝ)
    (hx : (CT755Cell47.leafB ⟨6, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell47.leafLo ⟨6, by decide⟩ i)
      (CT755Cell47.leafHi ⟨6, by decide⟩ i))
    (fun i => halfQ (CT755Cell47.leafLo ⟨6, by decide⟩ i)
      (CT755Cell47.leafHi ⟨6, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7982 (main, cell 47 pos 7): `deltaX > 0` on the leaf box. -/
theorem dxp_7982 (x : Fin 6 → ℝ)
    (hx : (CT755Cell47.leafB ⟨7, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell47.leafLo ⟨7, by decide⟩ i)
      (CT755Cell47.leafHi ⟨7, by decide⟩ i))
    (fun i => halfQ (CT755Cell47.leafLo ⟨7, by decide⟩ i)
      (CT755Cell47.leafHi ⟨7, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7983 (main, cell 47 pos 8): `deltaX > 0` on the leaf box. -/
theorem dxp_7983 (x : Fin 6 → ℝ)
    (hx : (CT755Cell47.leafB ⟨8, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell47.leafLo ⟨8, by decide⟩ i)
      (CT755Cell47.leafHi ⟨8, by decide⟩ i))
    (fun i => halfQ (CT755Cell47.leafLo ⟨8, by decide⟩ i)
      (CT755Cell47.leafHi ⟨8, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7984 (main, cell 47 pos 9): `deltaX > 0` on the leaf box. -/
theorem dxp_7984 (x : Fin 6 → ℝ)
    (hx : (CT755Cell47.leafB ⟨9, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell47.leafLo ⟨9, by decide⟩ i)
      (CT755Cell47.leafHi ⟨9, by decide⟩ i))
    (fun i => halfQ (CT755Cell47.leafLo ⟨9, by decide⟩ i)
      (CT755Cell47.leafHi ⟨9, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7985 (main, cell 47 pos 10): `deltaX > 0` on the leaf box. -/
theorem dxp_7985 (x : Fin 6 → ℝ)
    (hx : (CT755Cell47.leafB ⟨10, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell47.leafLo ⟨10, by decide⟩ i)
      (CT755Cell47.leafHi ⟨10, by decide⟩ i))
    (fun i => halfQ (CT755Cell47.leafLo ⟨10, by decide⟩ i)
      (CT755Cell47.leafHi ⟨10, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7986 (main, cell 47 pos 11): `deltaX > 0` on the leaf box. -/
theorem dxp_7986 (x : Fin 6 → ℝ)
    (hx : (CT755Cell47.leafB ⟨11, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell47.leafLo ⟨11, by decide⟩ i)
      (CT755Cell47.leafHi ⟨11, by decide⟩ i))
    (fun i => halfQ (CT755Cell47.leafLo ⟨11, by decide⟩ i)
      (CT755Cell47.leafHi ⟨11, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7987 (main, cell 47 pos 12): `deltaX > 0` on the leaf box. -/
theorem dxp_7987 (x : Fin 6 → ℝ)
    (hx : (CT755Cell47.leafB ⟨12, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell47.leafLo ⟨12, by decide⟩ i)
      (CT755Cell47.leafHi ⟨12, by decide⟩ i))
    (fun i => halfQ (CT755Cell47.leafLo ⟨12, by decide⟩ i)
      (CT755Cell47.leafHi ⟨12, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7988 (main, cell 47 pos 13): `deltaX > 0` on the leaf box. -/
theorem dxp_7988 (x : Fin 6 → ℝ)
    (hx : (CT755Cell47.leafB ⟨13, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell47.leafLo ⟨13, by decide⟩ i)
      (CT755Cell47.leafHi ⟨13, by decide⟩ i))
    (fun i => halfQ (CT755Cell47.leafLo ⟨13, by decide⟩ i)
      (CT755Cell47.leafHi ⟨13, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7989 (main, cell 47 pos 14): `deltaX > 0` on the leaf box. -/
theorem dxp_7989 (x : Fin 6 → ℝ)
    (hx : (CT755Cell47.leafB ⟨14, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell47.leafLo ⟨14, by decide⟩ i)
      (CT755Cell47.leafHi ⟨14, by decide⟩ i))
    (fun i => halfQ (CT755Cell47.leafLo ⟨14, by decide⟩ i)
      (CT755Cell47.leafHi ⟨14, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7990 (main, cell 47 pos 15): `deltaX > 0` on the leaf box. -/
theorem dxp_7990 (x : Fin 6 → ℝ)
    (hx : (CT755Cell47.leafB ⟨15, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell47.leafLo ⟨15, by decide⟩ i)
      (CT755Cell47.leafHi ⟨15, by decide⟩ i))
    (fun i => halfQ (CT755Cell47.leafLo ⟨15, by decide⟩ i)
      (CT755Cell47.leafHi ⟨15, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7991 (main, cell 47 pos 16): `deltaX > 0` on the leaf box. -/
theorem dxp_7991 (x : Fin 6 → ℝ)
    (hx : (CT755Cell47.leafB ⟨16, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell47.leafLo ⟨16, by decide⟩ i)
      (CT755Cell47.leafHi ⟨16, by decide⟩ i))
    (fun i => halfQ (CT755Cell47.leafLo ⟨16, by decide⟩ i)
      (CT755Cell47.leafHi ⟨16, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7992 (main, cell 47 pos 17): `deltaX > 0` on the leaf box. -/
theorem dxp_7992 (x : Fin 6 → ℝ)
    (hx : (CT755Cell47.leafB ⟨17, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell47.leafLo ⟨17, by decide⟩ i)
      (CT755Cell47.leafHi ⟨17, by decide⟩ i))
    (fun i => halfQ (CT755Cell47.leafLo ⟨17, by decide⟩ i)
      (CT755Cell47.leafHi ⟨17, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7993 (main, cell 47 pos 18): `deltaX > 0` on the leaf box. -/
theorem dxp_7993 (x : Fin 6 → ℝ)
    (hx : (CT755Cell47.leafB ⟨18, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell47.leafLo ⟨18, by decide⟩ i)
      (CT755Cell47.leafHi ⟨18, by decide⟩ i))
    (fun i => halfQ (CT755Cell47.leafLo ⟨18, by decide⟩ i)
      (CT755Cell47.leafHi ⟨18, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7994 (main, cell 47 pos 19): `deltaX > 0` on the leaf box. -/
theorem dxp_7994 (x : Fin 6 → ℝ)
    (hx : (CT755Cell47.leafB ⟨19, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell47.leafLo ⟨19, by decide⟩ i)
      (CT755Cell47.leafHi ⟨19, by decide⟩ i))
    (fun i => halfQ (CT755Cell47.leafLo ⟨19, by decide⟩ i)
      (CT755Cell47.leafHi ⟨19, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7995 (main, cell 47 pos 20): `deltaX > 0` on the leaf box. -/
theorem dxp_7995 (x : Fin 6 → ℝ)
    (hx : (CT755Cell47.leafB ⟨20, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell47.leafLo ⟨20, by decide⟩ i)
      (CT755Cell47.leafHi ⟨20, by decide⟩ i))
    (fun i => halfQ (CT755Cell47.leafLo ⟨20, by decide⟩ i)
      (CT755Cell47.leafHi ⟨20, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7996 (main, cell 47 pos 21): `deltaX > 0` on the leaf box. -/
theorem dxp_7996 (x : Fin 6 → ℝ)
    (hx : (CT755Cell47.leafB ⟨21, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell47.leafLo ⟨21, by decide⟩ i)
      (CT755Cell47.leafHi ⟨21, by decide⟩ i))
    (fun i => halfQ (CT755Cell47.leafLo ⟨21, by decide⟩ i)
      (CT755Cell47.leafHi ⟨21, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7997 (main, cell 47 pos 22): `deltaX > 0` on the leaf box. -/
theorem dxp_7997 (x : Fin 6 → ℝ)
    (hx : (CT755Cell47.leafB ⟨22, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell47.leafLo ⟨22, by decide⟩ i)
      (CT755Cell47.leafHi ⟨22, by decide⟩ i))
    (fun i => halfQ (CT755Cell47.leafLo ⟨22, by decide⟩ i)
      (CT755Cell47.leafHi ⟨22, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7998 (main, cell 47 pos 23): `deltaX > 0` on the leaf box. -/
theorem dxp_7998 (x : Fin 6 → ℝ)
    (hx : (CT755Cell47.leafB ⟨23, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell47.leafLo ⟨23, by decide⟩ i)
      (CT755Cell47.leafHi ⟨23, by decide⟩ i))
    (fun i => halfQ (CT755Cell47.leafLo ⟨23, by decide⟩ i)
      (CT755Cell47.leafHi ⟨23, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7999 (main, cell 47 pos 24): `deltaX > 0` on the leaf box. -/
theorem dxp_7999 (x : Fin 6 → ℝ)
    (hx : (CT755Cell47.leafB ⟨24, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell47.leafLo ⟨24, by decide⟩ i)
      (CT755Cell47.leafHi ⟨24, by decide⟩ i))
    (fun i => halfQ (CT755Cell47.leafLo ⟨24, by decide⟩ i)
      (CT755Cell47.leafHi ⟨24, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8000 (main, cell 47 pos 25): `deltaX > 0` on the leaf box. -/
theorem dxp_8000 (x : Fin 6 → ℝ)
    (hx : (CT755Cell47.leafB ⟨25, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell47.leafLo ⟨25, by decide⟩ i)
      (CT755Cell47.leafHi ⟨25, by decide⟩ i))
    (fun i => halfQ (CT755Cell47.leafLo ⟨25, by decide⟩ i)
      (CT755Cell47.leafHi ⟨25, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8001 (main, cell 47 pos 26): `deltaX > 0` on the leaf box. -/
theorem dxp_8001 (x : Fin 6 → ℝ)
    (hx : (CT755Cell47.leafB ⟨26, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell47.leafLo ⟨26, by decide⟩ i)
      (CT755Cell47.leafHi ⟨26, by decide⟩ i))
    (fun i => halfQ (CT755Cell47.leafLo ⟨26, by decide⟩ i)
      (CT755Cell47.leafHi ⟨26, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8002 (main, cell 47 pos 27): `deltaX > 0` on the leaf box. -/
theorem dxp_8002 (x : Fin 6 → ℝ)
    (hx : (CT755Cell47.leafB ⟨27, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell47.leafLo ⟨27, by decide⟩ i)
      (CT755Cell47.leafHi ⟨27, by decide⟩ i))
    (fun i => halfQ (CT755Cell47.leafLo ⟨27, by decide⟩ i)
      (CT755Cell47.leafHi ⟨27, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8003 (main, cell 47 pos 28): `deltaX > 0` on the leaf box. -/
theorem dxp_8003 (x : Fin 6 → ℝ)
    (hx : (CT755Cell47.leafB ⟨28, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell47.leafLo ⟨28, by decide⟩ i)
      (CT755Cell47.leafHi ⟨28, by decide⟩ i))
    (fun i => halfQ (CT755Cell47.leafLo ⟨28, by decide⟩ i)
      (CT755Cell47.leafHi ⟨28, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8004 (main, cell 47 pos 29): `deltaX > 0` on the leaf box. -/
theorem dxp_8004 (x : Fin 6 → ℝ)
    (hx : (CT755Cell47.leafB ⟨29, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell47.leafLo ⟨29, by decide⟩ i)
      (CT755Cell47.leafHi ⟨29, by decide⟩ i))
    (fun i => halfQ (CT755Cell47.leafLo ⟨29, by decide⟩ i)
      (CT755Cell47.leafHi ⟨29, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8005 (main, cell 47 pos 30): `deltaX > 0` on the leaf box. -/
theorem dxp_8005 (x : Fin 6 → ℝ)
    (hx : (CT755Cell47.leafB ⟨30, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell47.leafLo ⟨30, by decide⟩ i)
      (CT755Cell47.leafHi ⟨30, by decide⟩ i))
    (fun i => halfQ (CT755Cell47.leafLo ⟨30, by decide⟩ i)
      (CT755Cell47.leafHi ⟨30, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8006 (main, cell 47 pos 31): `deltaX > 0` on the leaf box. -/
theorem dxp_8006 (x : Fin 6 → ℝ)
    (hx : (CT755Cell47.leafB ⟨31, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell47.leafLo ⟨31, by decide⟩ i)
      (CT755Cell47.leafHi ⟨31, by decide⟩ i))
    (fun i => halfQ (CT755Cell47.leafLo ⟨31, by decide⟩ i)
      (CT755Cell47.leafHi ⟨31, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8007 (main, cell 47 pos 32): `deltaX > 0` on the leaf box. -/
theorem dxp_8007 (x : Fin 6 → ℝ)
    (hx : (CT755Cell47.leafB ⟨32, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell47.leafLo ⟨32, by decide⟩ i)
      (CT755Cell47.leafHi ⟨32, by decide⟩ i))
    (fun i => halfQ (CT755Cell47.leafLo ⟨32, by decide⟩ i)
      (CT755Cell47.leafHi ⟨32, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- The cell leaves as one dispatch. -/
theorem all_leaves (j : Fin 33) : ∀ x : Fin 6 → ℝ,
    (CT755Cell47.leafB j).mem x → SB755.P x := by
  intro x hx
  fin_cases j
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell47.leafLo ⟨0, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨0, by decide⟩ i)
        (hx i).1)
      (dxp_7975 x hx)
      (P2LmainB175.L7975.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell47.leafLo ⟨1, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨1, by decide⟩ i)
        (hx i).1)
      (dxp_7976 x hx)
      (P2LmainB175.L7976.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell47.leafLo ⟨2, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨2, by decide⟩ i)
        (hx i).1)
      (dxp_7977 x hx)
      (P2LmainB175.L7977.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell47.leafLo ⟨3, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨3, by decide⟩ i)
        (hx i).1)
      (dxp_7978 x hx)
      (P2LmainB175.L7978.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell47.leafLo ⟨4, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨4, by decide⟩ i)
        (hx i).1)
      (dxp_7979 x hx)
      (P2LmainB175.L7979.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell47.leafLo ⟨5, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨5, by decide⟩ i)
        (hx i).1)
      (dxp_7980 x hx)
      (P2LmainB175.L7980.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell47.leafLo ⟨6, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨6, by decide⟩ i)
        (hx i).1)
      (dxp_7981 x hx)
      (P2LmainB176.L7981.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell47.leafLo ⟨7, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨7, by decide⟩ i)
        (hx i).1)
      (dxp_7982 x hx)
      (P2LmainB176.L7982.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell47.leafLo ⟨8, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨8, by decide⟩ i)
        (hx i).1)
      (dxp_7983 x hx)
      (P2LmainB176.L7983.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell47.leafLo ⟨9, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨9, by decide⟩ i)
        (hx i).1)
      (dxp_7984 x hx)
      (P2LmainB176.L7984.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell47.leafLo ⟨10, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨10, by decide⟩ i)
        (hx i).1)
      (dxp_7985 x hx)
      (P2LmainB176.L7985.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell47.leafLo ⟨11, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨11, by decide⟩ i)
        (hx i).1)
      (dxp_7986 x hx)
      (P2LmainB176.L7986.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell47.leafLo ⟨12, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨12, by decide⟩ i)
        (hx i).1)
      (dxp_7987 x hx)
      (P2LmainB176.L7987.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell47.leafLo ⟨13, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨13, by decide⟩ i)
        (hx i).1)
      (dxp_7988 x hx)
      (P2LmainB176.L7988.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell47.leafLo ⟨14, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨14, by decide⟩ i)
        (hx i).1)
      (dxp_7989 x hx)
      (P2LmainB176.L7989.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell47.leafLo ⟨15, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨15, by decide⟩ i)
        (hx i).1)
      (dxp_7990 x hx)
      (P2LmainB176.L7990.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell47.leafLo ⟨16, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨16, by decide⟩ i)
        (hx i).1)
      (dxp_7991 x hx)
      (P2LmainB176.L7991.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell47.leafLo ⟨17, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨17, by decide⟩ i)
        (hx i).1)
      (dxp_7992 x hx)
      (P2LmainB176.L7992.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell47.leafLo ⟨18, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨18, by decide⟩ i)
        (hx i).1)
      (dxp_7993 x hx)
      (P2LmainB176.L7993.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell47.leafLo ⟨19, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨19, by decide⟩ i)
        (hx i).1)
      (dxp_7994 x hx)
      (P2LmainB176.L7994.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell47.leafLo ⟨20, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨20, by decide⟩ i)
        (hx i).1)
      (dxp_7995 x hx)
      (P2LmainB176.L7995.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell47.leafLo ⟨21, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨21, by decide⟩ i)
        (hx i).1)
      (dxp_7996 x hx)
      (P2LmainB176.L7996.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell47.leafLo ⟨22, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨22, by decide⟩ i)
        (hx i).1)
      (dxp_7997 x hx)
      (P2LmainB176.L7997.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell47.leafLo ⟨23, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨23, by decide⟩ i)
        (hx i).1)
      (dxp_7998 x hx)
      (P2LmainB176.L7998.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell47.leafLo ⟨24, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨24, by decide⟩ i)
        (hx i).1)
      (dxp_7999 x hx)
      (P2LmainB176.L7999.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell47.leafLo ⟨25, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨25, by decide⟩ i)
        (hx i).1)
      (dxp_8000 x hx)
      (P2LmainB176.L8000.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell47.leafLo ⟨26, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨26, by decide⟩ i)
        (hx i).1)
      (dxp_8001 x hx)
      (P2LmainB176.L8001.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell47.leafLo ⟨27, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨27, by decide⟩ i)
        (hx i).1)
      (dxp_8002 x hx)
      (P2LmainB176.L8002.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell47.leafLo ⟨28, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨28, by decide⟩ i)
        (hx i).1)
      (dxp_8003 x hx)
      (P2LmainB176.L8003.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell47.leafLo ⟨29, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨29, by decide⟩ i)
        (hx i).1)
      (dxp_8004 x hx)
      (P2LmainB176.L8004.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell47.leafLo ⟨30, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨30, by decide⟩ i)
        (hx i).1)
      (dxp_8005 x hx)
      (P2LmainB176.L8005.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell47.leafLo ⟨31, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨31, by decide⟩ i)
        (hx i).1)
      (dxp_8006 x hx)
      (P2LmainB177.L8006.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell47.leafLo ⟨32, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨32, by decide⟩ i)
        (hx i).1)
      (dxp_8007 x hx)
      (P2LmainB177.L8007.target_pos x hx)

/-- **Cell cover**: the whole cell box satisfies the cover predicate. -/
theorem cell_cover (x : Fin 6 → ℝ) (hx : (SB755.cellBox 47).mem x) :
    SB755.P x :=
  CT755Cell47.coverTree_covers (fun j => all_leaves j) x hx

end

#print axioms cell_cover

end RT755Cell47
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
