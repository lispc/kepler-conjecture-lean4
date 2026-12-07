/-
P2RT50 — lane `t11-222-land-w1` (2026-12-06).

Cell 50: 68 leaves (main:67, s45:1).
Per-leaf disjunct dispatch + the cell cover through `CT755Cell50.coverTree`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.DeltaXTaylor
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Disj
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB181
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB182
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB183
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Ls45B3

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot755
namespace RT755Cell50

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero toQ_lt toQ_dZero)

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section

/-- Every cell leaf box has a strictly positive lower corner. -/
theorem leafLo_pos (j : Fin 68) (i : Fin 6) :
    (0 : ℚ) < ((CT755Cell50.leafLo j i).toQ) := by
  have h : (dZero.lt (CT755Cell50.leafLo j i)) = true := by
    revert j i
    decide +kernel
  have h2 := (toQ_lt dZero (CT755Cell50.leafLo j i)).mp h
  rwa [toQ_dZero] at h2

/-- Leaf 8109 (main, cell 50 pos 0): `deltaX > 0` on the leaf box. -/
theorem dxp_8109 (x : Fin 6 → ℝ)
    (hx : (CT755Cell50.leafB ⟨0, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell50.leafLo ⟨0, by decide⟩ i)
      (CT755Cell50.leafHi ⟨0, by decide⟩ i))
    (fun i => halfQ (CT755Cell50.leafLo ⟨0, by decide⟩ i)
      (CT755Cell50.leafHi ⟨0, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8110 (main, cell 50 pos 1): `deltaX > 0` on the leaf box. -/
theorem dxp_8110 (x : Fin 6 → ℝ)
    (hx : (CT755Cell50.leafB ⟨1, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell50.leafLo ⟨1, by decide⟩ i)
      (CT755Cell50.leafHi ⟨1, by decide⟩ i))
    (fun i => halfQ (CT755Cell50.leafLo ⟨1, by decide⟩ i)
      (CT755Cell50.leafHi ⟨1, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8111 (main, cell 50 pos 2): `deltaX > 0` on the leaf box. -/
theorem dxp_8111 (x : Fin 6 → ℝ)
    (hx : (CT755Cell50.leafB ⟨2, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell50.leafLo ⟨2, by decide⟩ i)
      (CT755Cell50.leafHi ⟨2, by decide⟩ i))
    (fun i => halfQ (CT755Cell50.leafLo ⟨2, by decide⟩ i)
      (CT755Cell50.leafHi ⟨2, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8112 (main, cell 50 pos 3): `deltaX > 0` on the leaf box. -/
theorem dxp_8112 (x : Fin 6 → ℝ)
    (hx : (CT755Cell50.leafB ⟨3, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell50.leafLo ⟨3, by decide⟩ i)
      (CT755Cell50.leafHi ⟨3, by decide⟩ i))
    (fun i => halfQ (CT755Cell50.leafLo ⟨3, by decide⟩ i)
      (CT755Cell50.leafHi ⟨3, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8113 (main, cell 50 pos 4): `deltaX > 0` on the leaf box. -/
theorem dxp_8113 (x : Fin 6 → ℝ)
    (hx : (CT755Cell50.leafB ⟨4, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell50.leafLo ⟨4, by decide⟩ i)
      (CT755Cell50.leafHi ⟨4, by decide⟩ i))
    (fun i => halfQ (CT755Cell50.leafLo ⟨4, by decide⟩ i)
      (CT755Cell50.leafHi ⟨4, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8114 (main, cell 50 pos 5): `deltaX > 0` on the leaf box. -/
theorem dxp_8114 (x : Fin 6 → ℝ)
    (hx : (CT755Cell50.leafB ⟨5, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell50.leafLo ⟨5, by decide⟩ i)
      (CT755Cell50.leafHi ⟨5, by decide⟩ i))
    (fun i => halfQ (CT755Cell50.leafLo ⟨5, by decide⟩ i)
      (CT755Cell50.leafHi ⟨5, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8115 (main, cell 50 pos 6): `deltaX > 0` on the leaf box. -/
theorem dxp_8115 (x : Fin 6 → ℝ)
    (hx : (CT755Cell50.leafB ⟨6, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell50.leafLo ⟨6, by decide⟩ i)
      (CT755Cell50.leafHi ⟨6, by decide⟩ i))
    (fun i => halfQ (CT755Cell50.leafLo ⟨6, by decide⟩ i)
      (CT755Cell50.leafHi ⟨6, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8116 (main, cell 50 pos 7): `deltaX > 0` on the leaf box. -/
theorem dxp_8116 (x : Fin 6 → ℝ)
    (hx : (CT755Cell50.leafB ⟨7, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell50.leafLo ⟨7, by decide⟩ i)
      (CT755Cell50.leafHi ⟨7, by decide⟩ i))
    (fun i => halfQ (CT755Cell50.leafLo ⟨7, by decide⟩ i)
      (CT755Cell50.leafHi ⟨7, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8117 (main, cell 50 pos 8): `deltaX > 0` on the leaf box. -/
theorem dxp_8117 (x : Fin 6 → ℝ)
    (hx : (CT755Cell50.leafB ⟨8, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell50.leafLo ⟨8, by decide⟩ i)
      (CT755Cell50.leafHi ⟨8, by decide⟩ i))
    (fun i => halfQ (CT755Cell50.leafLo ⟨8, by decide⟩ i)
      (CT755Cell50.leafHi ⟨8, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8118 (main, cell 50 pos 9): `deltaX > 0` on the leaf box. -/
theorem dxp_8118 (x : Fin 6 → ℝ)
    (hx : (CT755Cell50.leafB ⟨9, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell50.leafLo ⟨9, by decide⟩ i)
      (CT755Cell50.leafHi ⟨9, by decide⟩ i))
    (fun i => halfQ (CT755Cell50.leafLo ⟨9, by decide⟩ i)
      (CT755Cell50.leafHi ⟨9, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8119 (main, cell 50 pos 10): `deltaX > 0` on the leaf box. -/
theorem dxp_8119 (x : Fin 6 → ℝ)
    (hx : (CT755Cell50.leafB ⟨10, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell50.leafLo ⟨10, by decide⟩ i)
      (CT755Cell50.leafHi ⟨10, by decide⟩ i))
    (fun i => halfQ (CT755Cell50.leafLo ⟨10, by decide⟩ i)
      (CT755Cell50.leafHi ⟨10, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8120 (main, cell 50 pos 11): `deltaX > 0` on the leaf box. -/
theorem dxp_8120 (x : Fin 6 → ℝ)
    (hx : (CT755Cell50.leafB ⟨11, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell50.leafLo ⟨11, by decide⟩ i)
      (CT755Cell50.leafHi ⟨11, by decide⟩ i))
    (fun i => halfQ (CT755Cell50.leafLo ⟨11, by decide⟩ i)
      (CT755Cell50.leafHi ⟨11, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8121 (main, cell 50 pos 12): `deltaX > 0` on the leaf box. -/
theorem dxp_8121 (x : Fin 6 → ℝ)
    (hx : (CT755Cell50.leafB ⟨12, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell50.leafLo ⟨12, by decide⟩ i)
      (CT755Cell50.leafHi ⟨12, by decide⟩ i))
    (fun i => halfQ (CT755Cell50.leafLo ⟨12, by decide⟩ i)
      (CT755Cell50.leafHi ⟨12, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8122 (main, cell 50 pos 13): `deltaX > 0` on the leaf box. -/
theorem dxp_8122 (x : Fin 6 → ℝ)
    (hx : (CT755Cell50.leafB ⟨13, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell50.leafLo ⟨13, by decide⟩ i)
      (CT755Cell50.leafHi ⟨13, by decide⟩ i))
    (fun i => halfQ (CT755Cell50.leafLo ⟨13, by decide⟩ i)
      (CT755Cell50.leafHi ⟨13, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8123 (main, cell 50 pos 14): `deltaX > 0` on the leaf box. -/
theorem dxp_8123 (x : Fin 6 → ℝ)
    (hx : (CT755Cell50.leafB ⟨14, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell50.leafLo ⟨14, by decide⟩ i)
      (CT755Cell50.leafHi ⟨14, by decide⟩ i))
    (fun i => halfQ (CT755Cell50.leafLo ⟨14, by decide⟩ i)
      (CT755Cell50.leafHi ⟨14, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8124 (main, cell 50 pos 15): `deltaX > 0` on the leaf box. -/
theorem dxp_8124 (x : Fin 6 → ℝ)
    (hx : (CT755Cell50.leafB ⟨15, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell50.leafLo ⟨15, by decide⟩ i)
      (CT755Cell50.leafHi ⟨15, by decide⟩ i))
    (fun i => halfQ (CT755Cell50.leafLo ⟨15, by decide⟩ i)
      (CT755Cell50.leafHi ⟨15, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8125 (main, cell 50 pos 16): `deltaX > 0` on the leaf box. -/
theorem dxp_8125 (x : Fin 6 → ℝ)
    (hx : (CT755Cell50.leafB ⟨16, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell50.leafLo ⟨16, by decide⟩ i)
      (CT755Cell50.leafHi ⟨16, by decide⟩ i))
    (fun i => halfQ (CT755Cell50.leafLo ⟨16, by decide⟩ i)
      (CT755Cell50.leafHi ⟨16, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8126 (main, cell 50 pos 17): `deltaX > 0` on the leaf box. -/
theorem dxp_8126 (x : Fin 6 → ℝ)
    (hx : (CT755Cell50.leafB ⟨17, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell50.leafLo ⟨17, by decide⟩ i)
      (CT755Cell50.leafHi ⟨17, by decide⟩ i))
    (fun i => halfQ (CT755Cell50.leafLo ⟨17, by decide⟩ i)
      (CT755Cell50.leafHi ⟨17, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8127 (main, cell 50 pos 18): `deltaX > 0` on the leaf box. -/
theorem dxp_8127 (x : Fin 6 → ℝ)
    (hx : (CT755Cell50.leafB ⟨18, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell50.leafLo ⟨18, by decide⟩ i)
      (CT755Cell50.leafHi ⟨18, by decide⟩ i))
    (fun i => halfQ (CT755Cell50.leafLo ⟨18, by decide⟩ i)
      (CT755Cell50.leafHi ⟨18, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8128 (main, cell 50 pos 19): `deltaX > 0` on the leaf box. -/
theorem dxp_8128 (x : Fin 6 → ℝ)
    (hx : (CT755Cell50.leafB ⟨19, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell50.leafLo ⟨19, by decide⟩ i)
      (CT755Cell50.leafHi ⟨19, by decide⟩ i))
    (fun i => halfQ (CT755Cell50.leafLo ⟨19, by decide⟩ i)
      (CT755Cell50.leafHi ⟨19, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8129 (main, cell 50 pos 20): `deltaX > 0` on the leaf box. -/
theorem dxp_8129 (x : Fin 6 → ℝ)
    (hx : (CT755Cell50.leafB ⟨20, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell50.leafLo ⟨20, by decide⟩ i)
      (CT755Cell50.leafHi ⟨20, by decide⟩ i))
    (fun i => halfQ (CT755Cell50.leafLo ⟨20, by decide⟩ i)
      (CT755Cell50.leafHi ⟨20, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8130 (main, cell 50 pos 21): `deltaX > 0` on the leaf box. -/
theorem dxp_8130 (x : Fin 6 → ℝ)
    (hx : (CT755Cell50.leafB ⟨21, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell50.leafLo ⟨21, by decide⟩ i)
      (CT755Cell50.leafHi ⟨21, by decide⟩ i))
    (fun i => halfQ (CT755Cell50.leafLo ⟨21, by decide⟩ i)
      (CT755Cell50.leafHi ⟨21, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8131 (main, cell 50 pos 22): `deltaX > 0` on the leaf box. -/
theorem dxp_8131 (x : Fin 6 → ℝ)
    (hx : (CT755Cell50.leafB ⟨22, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell50.leafLo ⟨22, by decide⟩ i)
      (CT755Cell50.leafHi ⟨22, by decide⟩ i))
    (fun i => halfQ (CT755Cell50.leafLo ⟨22, by decide⟩ i)
      (CT755Cell50.leafHi ⟨22, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8132 (main, cell 50 pos 23): `deltaX > 0` on the leaf box. -/
theorem dxp_8132 (x : Fin 6 → ℝ)
    (hx : (CT755Cell50.leafB ⟨23, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell50.leafLo ⟨23, by decide⟩ i)
      (CT755Cell50.leafHi ⟨23, by decide⟩ i))
    (fun i => halfQ (CT755Cell50.leafLo ⟨23, by decide⟩ i)
      (CT755Cell50.leafHi ⟨23, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8133 (main, cell 50 pos 24): `deltaX > 0` on the leaf box. -/
theorem dxp_8133 (x : Fin 6 → ℝ)
    (hx : (CT755Cell50.leafB ⟨24, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell50.leafLo ⟨24, by decide⟩ i)
      (CT755Cell50.leafHi ⟨24, by decide⟩ i))
    (fun i => halfQ (CT755Cell50.leafLo ⟨24, by decide⟩ i)
      (CT755Cell50.leafHi ⟨24, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8134 (main, cell 50 pos 25): `deltaX > 0` on the leaf box. -/
theorem dxp_8134 (x : Fin 6 → ℝ)
    (hx : (CT755Cell50.leafB ⟨25, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell50.leafLo ⟨25, by decide⟩ i)
      (CT755Cell50.leafHi ⟨25, by decide⟩ i))
    (fun i => halfQ (CT755Cell50.leafLo ⟨25, by decide⟩ i)
      (CT755Cell50.leafHi ⟨25, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8135 (main, cell 50 pos 26): `deltaX > 0` on the leaf box. -/
theorem dxp_8135 (x : Fin 6 → ℝ)
    (hx : (CT755Cell50.leafB ⟨26, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell50.leafLo ⟨26, by decide⟩ i)
      (CT755Cell50.leafHi ⟨26, by decide⟩ i))
    (fun i => halfQ (CT755Cell50.leafLo ⟨26, by decide⟩ i)
      (CT755Cell50.leafHi ⟨26, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8136 (main, cell 50 pos 27): `deltaX > 0` on the leaf box. -/
theorem dxp_8136 (x : Fin 6 → ℝ)
    (hx : (CT755Cell50.leafB ⟨27, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell50.leafLo ⟨27, by decide⟩ i)
      (CT755Cell50.leafHi ⟨27, by decide⟩ i))
    (fun i => halfQ (CT755Cell50.leafLo ⟨27, by decide⟩ i)
      (CT755Cell50.leafHi ⟨27, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8137 (main, cell 50 pos 28): `deltaX > 0` on the leaf box. -/
theorem dxp_8137 (x : Fin 6 → ℝ)
    (hx : (CT755Cell50.leafB ⟨28, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell50.leafLo ⟨28, by decide⟩ i)
      (CT755Cell50.leafHi ⟨28, by decide⟩ i))
    (fun i => halfQ (CT755Cell50.leafLo ⟨28, by decide⟩ i)
      (CT755Cell50.leafHi ⟨28, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8138 (main, cell 50 pos 29): `deltaX > 0` on the leaf box. -/
theorem dxp_8138 (x : Fin 6 → ℝ)
    (hx : (CT755Cell50.leafB ⟨29, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell50.leafLo ⟨29, by decide⟩ i)
      (CT755Cell50.leafHi ⟨29, by decide⟩ i))
    (fun i => halfQ (CT755Cell50.leafLo ⟨29, by decide⟩ i)
      (CT755Cell50.leafHi ⟨29, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8139 (main, cell 50 pos 30): `deltaX > 0` on the leaf box. -/
theorem dxp_8139 (x : Fin 6 → ℝ)
    (hx : (CT755Cell50.leafB ⟨30, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell50.leafLo ⟨30, by decide⟩ i)
      (CT755Cell50.leafHi ⟨30, by decide⟩ i))
    (fun i => halfQ (CT755Cell50.leafLo ⟨30, by decide⟩ i)
      (CT755Cell50.leafHi ⟨30, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8140 (main, cell 50 pos 31): `deltaX > 0` on the leaf box. -/
theorem dxp_8140 (x : Fin 6 → ℝ)
    (hx : (CT755Cell50.leafB ⟨31, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell50.leafLo ⟨31, by decide⟩ i)
      (CT755Cell50.leafHi ⟨31, by decide⟩ i))
    (fun i => halfQ (CT755Cell50.leafLo ⟨31, by decide⟩ i)
      (CT755Cell50.leafHi ⟨31, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8141 (main, cell 50 pos 32): `deltaX > 0` on the leaf box. -/
theorem dxp_8141 (x : Fin 6 → ℝ)
    (hx : (CT755Cell50.leafB ⟨32, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell50.leafLo ⟨32, by decide⟩ i)
      (CT755Cell50.leafHi ⟨32, by decide⟩ i))
    (fun i => halfQ (CT755Cell50.leafLo ⟨32, by decide⟩ i)
      (CT755Cell50.leafHi ⟨32, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8142 (main, cell 50 pos 33): `deltaX > 0` on the leaf box. -/
theorem dxp_8142 (x : Fin 6 → ℝ)
    (hx : (CT755Cell50.leafB ⟨33, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell50.leafLo ⟨33, by decide⟩ i)
      (CT755Cell50.leafHi ⟨33, by decide⟩ i))
    (fun i => halfQ (CT755Cell50.leafLo ⟨33, by decide⟩ i)
      (CT755Cell50.leafHi ⟨33, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8143 (main, cell 50 pos 34): `deltaX > 0` on the leaf box. -/
theorem dxp_8143 (x : Fin 6 → ℝ)
    (hx : (CT755Cell50.leafB ⟨34, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell50.leafLo ⟨34, by decide⟩ i)
      (CT755Cell50.leafHi ⟨34, by decide⟩ i))
    (fun i => halfQ (CT755Cell50.leafLo ⟨34, by decide⟩ i)
      (CT755Cell50.leafHi ⟨34, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8144 (main, cell 50 pos 35): `deltaX > 0` on the leaf box. -/
theorem dxp_8144 (x : Fin 6 → ℝ)
    (hx : (CT755Cell50.leafB ⟨35, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell50.leafLo ⟨35, by decide⟩ i)
      (CT755Cell50.leafHi ⟨35, by decide⟩ i))
    (fun i => halfQ (CT755Cell50.leafLo ⟨35, by decide⟩ i)
      (CT755Cell50.leafHi ⟨35, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8145 (main, cell 50 pos 36): `deltaX > 0` on the leaf box. -/
theorem dxp_8145 (x : Fin 6 → ℝ)
    (hx : (CT755Cell50.leafB ⟨36, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell50.leafLo ⟨36, by decide⟩ i)
      (CT755Cell50.leafHi ⟨36, by decide⟩ i))
    (fun i => halfQ (CT755Cell50.leafLo ⟨36, by decide⟩ i)
      (CT755Cell50.leafHi ⟨36, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8146 (main, cell 50 pos 37): `deltaX > 0` on the leaf box. -/
theorem dxp_8146 (x : Fin 6 → ℝ)
    (hx : (CT755Cell50.leafB ⟨37, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell50.leafLo ⟨37, by decide⟩ i)
      (CT755Cell50.leafHi ⟨37, by decide⟩ i))
    (fun i => halfQ (CT755Cell50.leafLo ⟨37, by decide⟩ i)
      (CT755Cell50.leafHi ⟨37, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8147 (main, cell 50 pos 38): `deltaX > 0` on the leaf box. -/
theorem dxp_8147 (x : Fin 6 → ℝ)
    (hx : (CT755Cell50.leafB ⟨38, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell50.leafLo ⟨38, by decide⟩ i)
      (CT755Cell50.leafHi ⟨38, by decide⟩ i))
    (fun i => halfQ (CT755Cell50.leafLo ⟨38, by decide⟩ i)
      (CT755Cell50.leafHi ⟨38, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8148 (main, cell 50 pos 39): `deltaX > 0` on the leaf box. -/
theorem dxp_8148 (x : Fin 6 → ℝ)
    (hx : (CT755Cell50.leafB ⟨39, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell50.leafLo ⟨39, by decide⟩ i)
      (CT755Cell50.leafHi ⟨39, by decide⟩ i))
    (fun i => halfQ (CT755Cell50.leafLo ⟨39, by decide⟩ i)
      (CT755Cell50.leafHi ⟨39, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8149 (main, cell 50 pos 40): `deltaX > 0` on the leaf box. -/
theorem dxp_8149 (x : Fin 6 → ℝ)
    (hx : (CT755Cell50.leafB ⟨40, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell50.leafLo ⟨40, by decide⟩ i)
      (CT755Cell50.leafHi ⟨40, by decide⟩ i))
    (fun i => halfQ (CT755Cell50.leafLo ⟨40, by decide⟩ i)
      (CT755Cell50.leafHi ⟨40, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8150 (main, cell 50 pos 41): `deltaX > 0` on the leaf box. -/
theorem dxp_8150 (x : Fin 6 → ℝ)
    (hx : (CT755Cell50.leafB ⟨41, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell50.leafLo ⟨41, by decide⟩ i)
      (CT755Cell50.leafHi ⟨41, by decide⟩ i))
    (fun i => halfQ (CT755Cell50.leafLo ⟨41, by decide⟩ i)
      (CT755Cell50.leafHi ⟨41, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8151 (main, cell 50 pos 42): `deltaX > 0` on the leaf box. -/
theorem dxp_8151 (x : Fin 6 → ℝ)
    (hx : (CT755Cell50.leafB ⟨42, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell50.leafLo ⟨42, by decide⟩ i)
      (CT755Cell50.leafHi ⟨42, by decide⟩ i))
    (fun i => halfQ (CT755Cell50.leafLo ⟨42, by decide⟩ i)
      (CT755Cell50.leafHi ⟨42, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8152 (main, cell 50 pos 43): `deltaX > 0` on the leaf box. -/
theorem dxp_8152 (x : Fin 6 → ℝ)
    (hx : (CT755Cell50.leafB ⟨43, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell50.leafLo ⟨43, by decide⟩ i)
      (CT755Cell50.leafHi ⟨43, by decide⟩ i))
    (fun i => halfQ (CT755Cell50.leafLo ⟨43, by decide⟩ i)
      (CT755Cell50.leafHi ⟨43, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8153 (main, cell 50 pos 44): `deltaX > 0` on the leaf box. -/
theorem dxp_8153 (x : Fin 6 → ℝ)
    (hx : (CT755Cell50.leafB ⟨44, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell50.leafLo ⟨44, by decide⟩ i)
      (CT755Cell50.leafHi ⟨44, by decide⟩ i))
    (fun i => halfQ (CT755Cell50.leafLo ⟨44, by decide⟩ i)
      (CT755Cell50.leafHi ⟨44, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8154 (main, cell 50 pos 45): `deltaX > 0` on the leaf box. -/
theorem dxp_8154 (x : Fin 6 → ℝ)
    (hx : (CT755Cell50.leafB ⟨45, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell50.leafLo ⟨45, by decide⟩ i)
      (CT755Cell50.leafHi ⟨45, by decide⟩ i))
    (fun i => halfQ (CT755Cell50.leafLo ⟨45, by decide⟩ i)
      (CT755Cell50.leafHi ⟨45, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8155 (main, cell 50 pos 46): `deltaX > 0` on the leaf box. -/
theorem dxp_8155 (x : Fin 6 → ℝ)
    (hx : (CT755Cell50.leafB ⟨46, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell50.leafLo ⟨46, by decide⟩ i)
      (CT755Cell50.leafHi ⟨46, by decide⟩ i))
    (fun i => halfQ (CT755Cell50.leafLo ⟨46, by decide⟩ i)
      (CT755Cell50.leafHi ⟨46, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8156 (main, cell 50 pos 47): `deltaX > 0` on the leaf box. -/
theorem dxp_8156 (x : Fin 6 → ℝ)
    (hx : (CT755Cell50.leafB ⟨47, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell50.leafLo ⟨47, by decide⟩ i)
      (CT755Cell50.leafHi ⟨47, by decide⟩ i))
    (fun i => halfQ (CT755Cell50.leafLo ⟨47, by decide⟩ i)
      (CT755Cell50.leafHi ⟨47, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8157 (main, cell 50 pos 48): `deltaX > 0` on the leaf box. -/
theorem dxp_8157 (x : Fin 6 → ℝ)
    (hx : (CT755Cell50.leafB ⟨48, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell50.leafLo ⟨48, by decide⟩ i)
      (CT755Cell50.leafHi ⟨48, by decide⟩ i))
    (fun i => halfQ (CT755Cell50.leafLo ⟨48, by decide⟩ i)
      (CT755Cell50.leafHi ⟨48, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8158 (main, cell 50 pos 49): `deltaX > 0` on the leaf box. -/
theorem dxp_8158 (x : Fin 6 → ℝ)
    (hx : (CT755Cell50.leafB ⟨49, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell50.leafLo ⟨49, by decide⟩ i)
      (CT755Cell50.leafHi ⟨49, by decide⟩ i))
    (fun i => halfQ (CT755Cell50.leafLo ⟨49, by decide⟩ i)
      (CT755Cell50.leafHi ⟨49, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8160 (main, cell 50 pos 51): `deltaX > 0` on the leaf box. -/
theorem dxp_8160 (x : Fin 6 → ℝ)
    (hx : (CT755Cell50.leafB ⟨51, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell50.leafLo ⟨51, by decide⟩ i)
      (CT755Cell50.leafHi ⟨51, by decide⟩ i))
    (fun i => halfQ (CT755Cell50.leafLo ⟨51, by decide⟩ i)
      (CT755Cell50.leafHi ⟨51, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8161 (main, cell 50 pos 52): `deltaX > 0` on the leaf box. -/
theorem dxp_8161 (x : Fin 6 → ℝ)
    (hx : (CT755Cell50.leafB ⟨52, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell50.leafLo ⟨52, by decide⟩ i)
      (CT755Cell50.leafHi ⟨52, by decide⟩ i))
    (fun i => halfQ (CT755Cell50.leafLo ⟨52, by decide⟩ i)
      (CT755Cell50.leafHi ⟨52, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8162 (main, cell 50 pos 53): `deltaX > 0` on the leaf box. -/
theorem dxp_8162 (x : Fin 6 → ℝ)
    (hx : (CT755Cell50.leafB ⟨53, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell50.leafLo ⟨53, by decide⟩ i)
      (CT755Cell50.leafHi ⟨53, by decide⟩ i))
    (fun i => halfQ (CT755Cell50.leafLo ⟨53, by decide⟩ i)
      (CT755Cell50.leafHi ⟨53, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8163 (main, cell 50 pos 54): `deltaX > 0` on the leaf box. -/
theorem dxp_8163 (x : Fin 6 → ℝ)
    (hx : (CT755Cell50.leafB ⟨54, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell50.leafLo ⟨54, by decide⟩ i)
      (CT755Cell50.leafHi ⟨54, by decide⟩ i))
    (fun i => halfQ (CT755Cell50.leafLo ⟨54, by decide⟩ i)
      (CT755Cell50.leafHi ⟨54, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8164 (main, cell 50 pos 55): `deltaX > 0` on the leaf box. -/
theorem dxp_8164 (x : Fin 6 → ℝ)
    (hx : (CT755Cell50.leafB ⟨55, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell50.leafLo ⟨55, by decide⟩ i)
      (CT755Cell50.leafHi ⟨55, by decide⟩ i))
    (fun i => halfQ (CT755Cell50.leafLo ⟨55, by decide⟩ i)
      (CT755Cell50.leafHi ⟨55, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8165 (main, cell 50 pos 56): `deltaX > 0` on the leaf box. -/
theorem dxp_8165 (x : Fin 6 → ℝ)
    (hx : (CT755Cell50.leafB ⟨56, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell50.leafLo ⟨56, by decide⟩ i)
      (CT755Cell50.leafHi ⟨56, by decide⟩ i))
    (fun i => halfQ (CT755Cell50.leafLo ⟨56, by decide⟩ i)
      (CT755Cell50.leafHi ⟨56, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8166 (main, cell 50 pos 57): `deltaX > 0` on the leaf box. -/
theorem dxp_8166 (x : Fin 6 → ℝ)
    (hx : (CT755Cell50.leafB ⟨57, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell50.leafLo ⟨57, by decide⟩ i)
      (CT755Cell50.leafHi ⟨57, by decide⟩ i))
    (fun i => halfQ (CT755Cell50.leafLo ⟨57, by decide⟩ i)
      (CT755Cell50.leafHi ⟨57, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8167 (main, cell 50 pos 58): `deltaX > 0` on the leaf box. -/
theorem dxp_8167 (x : Fin 6 → ℝ)
    (hx : (CT755Cell50.leafB ⟨58, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell50.leafLo ⟨58, by decide⟩ i)
      (CT755Cell50.leafHi ⟨58, by decide⟩ i))
    (fun i => halfQ (CT755Cell50.leafLo ⟨58, by decide⟩ i)
      (CT755Cell50.leafHi ⟨58, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8168 (main, cell 50 pos 59): `deltaX > 0` on the leaf box. -/
theorem dxp_8168 (x : Fin 6 → ℝ)
    (hx : (CT755Cell50.leafB ⟨59, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell50.leafLo ⟨59, by decide⟩ i)
      (CT755Cell50.leafHi ⟨59, by decide⟩ i))
    (fun i => halfQ (CT755Cell50.leafLo ⟨59, by decide⟩ i)
      (CT755Cell50.leafHi ⟨59, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8169 (main, cell 50 pos 60): `deltaX > 0` on the leaf box. -/
theorem dxp_8169 (x : Fin 6 → ℝ)
    (hx : (CT755Cell50.leafB ⟨60, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell50.leafLo ⟨60, by decide⟩ i)
      (CT755Cell50.leafHi ⟨60, by decide⟩ i))
    (fun i => halfQ (CT755Cell50.leafLo ⟨60, by decide⟩ i)
      (CT755Cell50.leafHi ⟨60, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8170 (main, cell 50 pos 61): `deltaX > 0` on the leaf box. -/
theorem dxp_8170 (x : Fin 6 → ℝ)
    (hx : (CT755Cell50.leafB ⟨61, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell50.leafLo ⟨61, by decide⟩ i)
      (CT755Cell50.leafHi ⟨61, by decide⟩ i))
    (fun i => halfQ (CT755Cell50.leafLo ⟨61, by decide⟩ i)
      (CT755Cell50.leafHi ⟨61, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8171 (main, cell 50 pos 62): `deltaX > 0` on the leaf box. -/
theorem dxp_8171 (x : Fin 6 → ℝ)
    (hx : (CT755Cell50.leafB ⟨62, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell50.leafLo ⟨62, by decide⟩ i)
      (CT755Cell50.leafHi ⟨62, by decide⟩ i))
    (fun i => halfQ (CT755Cell50.leafLo ⟨62, by decide⟩ i)
      (CT755Cell50.leafHi ⟨62, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8172 (main, cell 50 pos 63): `deltaX > 0` on the leaf box. -/
theorem dxp_8172 (x : Fin 6 → ℝ)
    (hx : (CT755Cell50.leafB ⟨63, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell50.leafLo ⟨63, by decide⟩ i)
      (CT755Cell50.leafHi ⟨63, by decide⟩ i))
    (fun i => halfQ (CT755Cell50.leafLo ⟨63, by decide⟩ i)
      (CT755Cell50.leafHi ⟨63, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8173 (main, cell 50 pos 64): `deltaX > 0` on the leaf box. -/
theorem dxp_8173 (x : Fin 6 → ℝ)
    (hx : (CT755Cell50.leafB ⟨64, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell50.leafLo ⟨64, by decide⟩ i)
      (CT755Cell50.leafHi ⟨64, by decide⟩ i))
    (fun i => halfQ (CT755Cell50.leafLo ⟨64, by decide⟩ i)
      (CT755Cell50.leafHi ⟨64, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8174 (main, cell 50 pos 65): `deltaX > 0` on the leaf box. -/
theorem dxp_8174 (x : Fin 6 → ℝ)
    (hx : (CT755Cell50.leafB ⟨65, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell50.leafLo ⟨65, by decide⟩ i)
      (CT755Cell50.leafHi ⟨65, by decide⟩ i))
    (fun i => halfQ (CT755Cell50.leafLo ⟨65, by decide⟩ i)
      (CT755Cell50.leafHi ⟨65, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8175 (main, cell 50 pos 66): `deltaX > 0` on the leaf box. -/
theorem dxp_8175 (x : Fin 6 → ℝ)
    (hx : (CT755Cell50.leafB ⟨66, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell50.leafLo ⟨66, by decide⟩ i)
      (CT755Cell50.leafHi ⟨66, by decide⟩ i))
    (fun i => halfQ (CT755Cell50.leafLo ⟨66, by decide⟩ i)
      (CT755Cell50.leafHi ⟨66, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8176 (main, cell 50 pos 67): `deltaX > 0` on the leaf box. -/
theorem dxp_8176 (x : Fin 6 → ℝ)
    (hx : (CT755Cell50.leafB ⟨67, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell50.leafLo ⟨67, by decide⟩ i)
      (CT755Cell50.leafHi ⟨67, by decide⟩ i))
    (fun i => halfQ (CT755Cell50.leafLo ⟨67, by decide⟩ i)
      (CT755Cell50.leafHi ⟨67, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- The cell leaves as one dispatch. -/
theorem all_leaves (j : Fin 68) : ∀ x : Fin 6 → ℝ,
    (CT755Cell50.leafB j).mem x → SB755.P x := by
  intro x hx
  fin_cases j
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell50.leafLo ⟨0, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨0, by decide⟩ i)
        (hx i).1)
      (dxp_8109 x hx)
      (P2LmainB181.L8109.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell50.leafLo ⟨1, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨1, by decide⟩ i)
        (hx i).1)
      (dxp_8110 x hx)
      (P2LmainB181.L8110.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell50.leafLo ⟨2, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨2, by decide⟩ i)
        (hx i).1)
      (dxp_8111 x hx)
      (P2LmainB181.L8111.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell50.leafLo ⟨3, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨3, by decide⟩ i)
        (hx i).1)
      (dxp_8112 x hx)
      (P2LmainB181.L8112.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell50.leafLo ⟨4, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨4, by decide⟩ i)
        (hx i).1)
      (dxp_8113 x hx)
      (P2LmainB181.L8113.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell50.leafLo ⟨5, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨5, by decide⟩ i)
        (hx i).1)
      (dxp_8114 x hx)
      (P2LmainB181.L8114.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell50.leafLo ⟨6, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨6, by decide⟩ i)
        (hx i).1)
      (dxp_8115 x hx)
      (P2LmainB181.L8115.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell50.leafLo ⟨7, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨7, by decide⟩ i)
        (hx i).1)
      (dxp_8116 x hx)
      (P2LmainB181.L8116.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell50.leafLo ⟨8, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨8, by decide⟩ i)
        (hx i).1)
      (dxp_8117 x hx)
      (P2LmainB181.L8117.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell50.leafLo ⟨9, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨9, by decide⟩ i)
        (hx i).1)
      (dxp_8118 x hx)
      (P2LmainB181.L8118.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell50.leafLo ⟨10, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨10, by decide⟩ i)
        (hx i).1)
      (dxp_8119 x hx)
      (P2LmainB181.L8119.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell50.leafLo ⟨11, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨11, by decide⟩ i)
        (hx i).1)
      (dxp_8120 x hx)
      (P2LmainB181.L8120.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell50.leafLo ⟨12, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨12, by decide⟩ i)
        (hx i).1)
      (dxp_8121 x hx)
      (P2LmainB181.L8121.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell50.leafLo ⟨13, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨13, by decide⟩ i)
        (hx i).1)
      (dxp_8122 x hx)
      (P2LmainB181.L8122.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell50.leafLo ⟨14, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨14, by decide⟩ i)
        (hx i).1)
      (dxp_8123 x hx)
      (P2LmainB181.L8123.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell50.leafLo ⟨15, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨15, by decide⟩ i)
        (hx i).1)
      (dxp_8124 x hx)
      (P2LmainB181.L8124.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell50.leafLo ⟨16, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨16, by decide⟩ i)
        (hx i).1)
      (dxp_8125 x hx)
      (P2LmainB181.L8125.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell50.leafLo ⟨17, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨17, by decide⟩ i)
        (hx i).1)
      (dxp_8126 x hx)
      (P2LmainB181.L8126.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell50.leafLo ⟨18, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨18, by decide⟩ i)
        (hx i).1)
      (dxp_8127 x hx)
      (P2LmainB181.L8127.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell50.leafLo ⟨19, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨19, by decide⟩ i)
        (hx i).1)
      (dxp_8128 x hx)
      (P2LmainB181.L8128.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell50.leafLo ⟨20, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨20, by decide⟩ i)
        (hx i).1)
      (dxp_8129 x hx)
      (P2LmainB181.L8129.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell50.leafLo ⟨21, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨21, by decide⟩ i)
        (hx i).1)
      (dxp_8130 x hx)
      (P2LmainB181.L8130.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell50.leafLo ⟨22, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨22, by decide⟩ i)
        (hx i).1)
      (dxp_8131 x hx)
      (P2LmainB181.L8131.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell50.leafLo ⟨23, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨23, by decide⟩ i)
        (hx i).1)
      (dxp_8132 x hx)
      (P2LmainB182.L8132.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell50.leafLo ⟨24, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨24, by decide⟩ i)
        (hx i).1)
      (dxp_8133 x hx)
      (P2LmainB182.L8133.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell50.leafLo ⟨25, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨25, by decide⟩ i)
        (hx i).1)
      (dxp_8134 x hx)
      (P2LmainB182.L8134.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell50.leafLo ⟨26, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨26, by decide⟩ i)
        (hx i).1)
      (dxp_8135 x hx)
      (P2LmainB182.L8135.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell50.leafLo ⟨27, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨27, by decide⟩ i)
        (hx i).1)
      (dxp_8136 x hx)
      (P2LmainB182.L8136.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell50.leafLo ⟨28, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨28, by decide⟩ i)
        (hx i).1)
      (dxp_8137 x hx)
      (P2LmainB182.L8137.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell50.leafLo ⟨29, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨29, by decide⟩ i)
        (hx i).1)
      (dxp_8138 x hx)
      (P2LmainB182.L8138.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell50.leafLo ⟨30, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨30, by decide⟩ i)
        (hx i).1)
      (dxp_8139 x hx)
      (P2LmainB182.L8139.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell50.leafLo ⟨31, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨31, by decide⟩ i)
        (hx i).1)
      (dxp_8140 x hx)
      (P2LmainB182.L8140.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell50.leafLo ⟨32, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨32, by decide⟩ i)
        (hx i).1)
      (dxp_8141 x hx)
      (P2LmainB182.L8141.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell50.leafLo ⟨33, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨33, by decide⟩ i)
        (hx i).1)
      (dxp_8142 x hx)
      (P2LmainB182.L8142.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell50.leafLo ⟨34, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨34, by decide⟩ i)
        (hx i).1)
      (dxp_8143 x hx)
      (P2LmainB182.L8143.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell50.leafLo ⟨35, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨35, by decide⟩ i)
        (hx i).1)
      (dxp_8144 x hx)
      (P2LmainB182.L8144.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell50.leafLo ⟨36, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨36, by decide⟩ i)
        (hx i).1)
      (dxp_8145 x hx)
      (P2LmainB182.L8145.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell50.leafLo ⟨37, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨37, by decide⟩ i)
        (hx i).1)
      (dxp_8146 x hx)
      (P2LmainB182.L8146.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell50.leafLo ⟨38, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨38, by decide⟩ i)
        (hx i).1)
      (dxp_8147 x hx)
      (P2LmainB182.L8147.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell50.leafLo ⟨39, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨39, by decide⟩ i)
        (hx i).1)
      (dxp_8148 x hx)
      (P2LmainB182.L8148.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell50.leafLo ⟨40, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨40, by decide⟩ i)
        (hx i).1)
      (dxp_8149 x hx)
      (P2LmainB182.L8149.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell50.leafLo ⟨41, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨41, by decide⟩ i)
        (hx i).1)
      (dxp_8150 x hx)
      (P2LmainB182.L8150.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell50.leafLo ⟨42, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨42, by decide⟩ i)
        (hx i).1)
      (dxp_8151 x hx)
      (P2LmainB182.L8151.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell50.leafLo ⟨43, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨43, by decide⟩ i)
        (hx i).1)
      (dxp_8152 x hx)
      (P2LmainB182.L8152.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell50.leafLo ⟨44, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨44, by decide⟩ i)
        (hx i).1)
      (dxp_8153 x hx)
      (P2LmainB182.L8153.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell50.leafLo ⟨45, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨45, by decide⟩ i)
        (hx i).1)
      (dxp_8154 x hx)
      (P2LmainB182.L8154.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell50.leafLo ⟨46, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨46, by decide⟩ i)
        (hx i).1)
      (dxp_8155 x hx)
      (P2LmainB182.L8155.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell50.leafLo ⟨47, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨47, by decide⟩ i)
        (hx i).1)
      (dxp_8156 x hx)
      (P2LmainB182.L8156.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell50.leafLo ⟨48, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨48, by decide⟩ i)
        (hx i).1)
      (dxp_8157 x hx)
      (P2LmainB183.L8157.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell50.leafLo ⟨49, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨49, by decide⟩ i)
        (hx i).1)
      (dxp_8158 x hx)
      (P2LmainB183.L8158.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B3.L8159.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell50.leafLo ⟨51, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨51, by decide⟩ i)
        (hx i).1)
      (dxp_8160 x hx)
      (P2LmainB183.L8160.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell50.leafLo ⟨52, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨52, by decide⟩ i)
        (hx i).1)
      (dxp_8161 x hx)
      (P2LmainB183.L8161.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell50.leafLo ⟨53, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨53, by decide⟩ i)
        (hx i).1)
      (dxp_8162 x hx)
      (P2LmainB183.L8162.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell50.leafLo ⟨54, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨54, by decide⟩ i)
        (hx i).1)
      (dxp_8163 x hx)
      (P2LmainB183.L8163.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell50.leafLo ⟨55, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨55, by decide⟩ i)
        (hx i).1)
      (dxp_8164 x hx)
      (P2LmainB183.L8164.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell50.leafLo ⟨56, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨56, by decide⟩ i)
        (hx i).1)
      (dxp_8165 x hx)
      (P2LmainB183.L8165.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell50.leafLo ⟨57, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨57, by decide⟩ i)
        (hx i).1)
      (dxp_8166 x hx)
      (P2LmainB183.L8166.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell50.leafLo ⟨58, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨58, by decide⟩ i)
        (hx i).1)
      (dxp_8167 x hx)
      (P2LmainB183.L8167.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell50.leafLo ⟨59, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨59, by decide⟩ i)
        (hx i).1)
      (dxp_8168 x hx)
      (P2LmainB183.L8168.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell50.leafLo ⟨60, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨60, by decide⟩ i)
        (hx i).1)
      (dxp_8169 x hx)
      (P2LmainB183.L8169.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell50.leafLo ⟨61, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨61, by decide⟩ i)
        (hx i).1)
      (dxp_8170 x hx)
      (P2LmainB183.L8170.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell50.leafLo ⟨62, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨62, by decide⟩ i)
        (hx i).1)
      (dxp_8171 x hx)
      (P2LmainB183.L8171.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell50.leafLo ⟨63, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨63, by decide⟩ i)
        (hx i).1)
      (dxp_8172 x hx)
      (P2LmainB183.L8172.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell50.leafLo ⟨64, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨64, by decide⟩ i)
        (hx i).1)
      (dxp_8173 x hx)
      (P2LmainB183.L8173.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell50.leafLo ⟨65, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨65, by decide⟩ i)
        (hx i).1)
      (dxp_8174 x hx)
      (P2LmainB183.L8174.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell50.leafLo ⟨66, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨66, by decide⟩ i)
        (hx i).1)
      (dxp_8175 x hx)
      (P2LmainB183.L8175.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell50.leafLo ⟨67, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨67, by decide⟩ i)
        (hx i).1)
      (dxp_8176 x hx)
      (P2LmainB183.L8176.target_pos x hx)

/-- **Cell cover**: the whole cell box satisfies the cover predicate. -/
theorem cell_cover (x : Fin 6 → ℝ) (hx : (SB755.cellBox 50).mem x) :
    SB755.P x :=
  CT755Cell50.coverTree_covers (fun j => all_leaves j) x hx

end

#print axioms cell_cover

end RT755Cell50
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
