/-
P2RT41 — lane `t11-222-land-w1` (2026-12-06).

Cell 41: 107 leaves (main:98, c135:6, s45:3).
Per-leaf disjunct dispatch + the cell cover through `CT755Cell41.coverTree`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.DeltaXTaylor
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Disj
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc135B12
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB154
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB155
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB156
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB157
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Ls45B3

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot755
namespace RT755Cell41

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero toQ_lt toQ_dZero)

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section

/-- Every cell leaf box has a strictly positive lower corner. -/
theorem leafLo_pos (j : Fin 107) (i : Fin 6) :
    (0 : ℚ) < ((CT755Cell41.leafLo j i).toQ) := by
  have h : (dZero.lt (CT755Cell41.leafLo j i)) = true := by
    revert j i
    decide +kernel
  have h2 := (toQ_lt dZero (CT755Cell41.leafLo j i)).mp h
  rwa [toQ_dZero] at h2

/-- Leaf 7177 (main, cell 41 pos 0): `deltaX > 0` on the leaf box. -/
theorem dxp_7177 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨0, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨0, by decide⟩ i)
      (CT755Cell41.leafHi ⟨0, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨0, by decide⟩ i)
      (CT755Cell41.leafHi ⟨0, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7178 (main, cell 41 pos 1): `deltaX > 0` on the leaf box. -/
theorem dxp_7178 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨1, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨1, by decide⟩ i)
      (CT755Cell41.leafHi ⟨1, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨1, by decide⟩ i)
      (CT755Cell41.leafHi ⟨1, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7179 (main, cell 41 pos 2): `deltaX > 0` on the leaf box. -/
theorem dxp_7179 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨2, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨2, by decide⟩ i)
      (CT755Cell41.leafHi ⟨2, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨2, by decide⟩ i)
      (CT755Cell41.leafHi ⟨2, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7180 (main, cell 41 pos 3): `deltaX > 0` on the leaf box. -/
theorem dxp_7180 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨3, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨3, by decide⟩ i)
      (CT755Cell41.leafHi ⟨3, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨3, by decide⟩ i)
      (CT755Cell41.leafHi ⟨3, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7181 (main, cell 41 pos 4): `deltaX > 0` on the leaf box. -/
theorem dxp_7181 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨4, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨4, by decide⟩ i)
      (CT755Cell41.leafHi ⟨4, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨4, by decide⟩ i)
      (CT755Cell41.leafHi ⟨4, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7182 (main, cell 41 pos 5): `deltaX > 0` on the leaf box. -/
theorem dxp_7182 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨5, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨5, by decide⟩ i)
      (CT755Cell41.leafHi ⟨5, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨5, by decide⟩ i)
      (CT755Cell41.leafHi ⟨5, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7183 (main, cell 41 pos 6): `deltaX > 0` on the leaf box. -/
theorem dxp_7183 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨6, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨6, by decide⟩ i)
      (CT755Cell41.leafHi ⟨6, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨6, by decide⟩ i)
      (CT755Cell41.leafHi ⟨6, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7184 (main, cell 41 pos 7): `deltaX > 0` on the leaf box. -/
theorem dxp_7184 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨7, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨7, by decide⟩ i)
      (CT755Cell41.leafHi ⟨7, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨7, by decide⟩ i)
      (CT755Cell41.leafHi ⟨7, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7185 (main, cell 41 pos 8): `deltaX > 0` on the leaf box. -/
theorem dxp_7185 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨8, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨8, by decide⟩ i)
      (CT755Cell41.leafHi ⟨8, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨8, by decide⟩ i)
      (CT755Cell41.leafHi ⟨8, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7186 (main, cell 41 pos 9): `deltaX > 0` on the leaf box. -/
theorem dxp_7186 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨9, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨9, by decide⟩ i)
      (CT755Cell41.leafHi ⟨9, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨9, by decide⟩ i)
      (CT755Cell41.leafHi ⟨9, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7187 (main, cell 41 pos 10): `deltaX > 0` on the leaf box. -/
theorem dxp_7187 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨10, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨10, by decide⟩ i)
      (CT755Cell41.leafHi ⟨10, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨10, by decide⟩ i)
      (CT755Cell41.leafHi ⟨10, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7188 (main, cell 41 pos 11): `deltaX > 0` on the leaf box. -/
theorem dxp_7188 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨11, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨11, by decide⟩ i)
      (CT755Cell41.leafHi ⟨11, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨11, by decide⟩ i)
      (CT755Cell41.leafHi ⟨11, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7189 (main, cell 41 pos 12): `deltaX > 0` on the leaf box. -/
theorem dxp_7189 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨12, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨12, by decide⟩ i)
      (CT755Cell41.leafHi ⟨12, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨12, by decide⟩ i)
      (CT755Cell41.leafHi ⟨12, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7190 (main, cell 41 pos 13): `deltaX > 0` on the leaf box. -/
theorem dxp_7190 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨13, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨13, by decide⟩ i)
      (CT755Cell41.leafHi ⟨13, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨13, by decide⟩ i)
      (CT755Cell41.leafHi ⟨13, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7191 (main, cell 41 pos 14): `deltaX > 0` on the leaf box. -/
theorem dxp_7191 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨14, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨14, by decide⟩ i)
      (CT755Cell41.leafHi ⟨14, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨14, by decide⟩ i)
      (CT755Cell41.leafHi ⟨14, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7192 (main, cell 41 pos 15): `deltaX > 0` on the leaf box. -/
theorem dxp_7192 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨15, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨15, by decide⟩ i)
      (CT755Cell41.leafHi ⟨15, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨15, by decide⟩ i)
      (CT755Cell41.leafHi ⟨15, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7193 (main, cell 41 pos 16): `deltaX > 0` on the leaf box. -/
theorem dxp_7193 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨16, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨16, by decide⟩ i)
      (CT755Cell41.leafHi ⟨16, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨16, by decide⟩ i)
      (CT755Cell41.leafHi ⟨16, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7194 (main, cell 41 pos 17): `deltaX > 0` on the leaf box. -/
theorem dxp_7194 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨17, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨17, by decide⟩ i)
      (CT755Cell41.leafHi ⟨17, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨17, by decide⟩ i)
      (CT755Cell41.leafHi ⟨17, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7195 (main, cell 41 pos 18): `deltaX > 0` on the leaf box. -/
theorem dxp_7195 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨18, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨18, by decide⟩ i)
      (CT755Cell41.leafHi ⟨18, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨18, by decide⟩ i)
      (CT755Cell41.leafHi ⟨18, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7196 (main, cell 41 pos 19): `deltaX > 0` on the leaf box. -/
theorem dxp_7196 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨19, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨19, by decide⟩ i)
      (CT755Cell41.leafHi ⟨19, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨19, by decide⟩ i)
      (CT755Cell41.leafHi ⟨19, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7197 (main, cell 41 pos 20): `deltaX > 0` on the leaf box. -/
theorem dxp_7197 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨20, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨20, by decide⟩ i)
      (CT755Cell41.leafHi ⟨20, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨20, by decide⟩ i)
      (CT755Cell41.leafHi ⟨20, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7198 (main, cell 41 pos 21): `deltaX > 0` on the leaf box. -/
theorem dxp_7198 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨21, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨21, by decide⟩ i)
      (CT755Cell41.leafHi ⟨21, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨21, by decide⟩ i)
      (CT755Cell41.leafHi ⟨21, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7199 (main, cell 41 pos 22): `deltaX > 0` on the leaf box. -/
theorem dxp_7199 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨22, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨22, by decide⟩ i)
      (CT755Cell41.leafHi ⟨22, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨22, by decide⟩ i)
      (CT755Cell41.leafHi ⟨22, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7200 (main, cell 41 pos 23): `deltaX > 0` on the leaf box. -/
theorem dxp_7200 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨23, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨23, by decide⟩ i)
      (CT755Cell41.leafHi ⟨23, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨23, by decide⟩ i)
      (CT755Cell41.leafHi ⟨23, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7201 (main, cell 41 pos 24): `deltaX > 0` on the leaf box. -/
theorem dxp_7201 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨24, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨24, by decide⟩ i)
      (CT755Cell41.leafHi ⟨24, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨24, by decide⟩ i)
      (CT755Cell41.leafHi ⟨24, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7202 (main, cell 41 pos 25): `deltaX > 0` on the leaf box. -/
theorem dxp_7202 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨25, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨25, by decide⟩ i)
      (CT755Cell41.leafHi ⟨25, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨25, by decide⟩ i)
      (CT755Cell41.leafHi ⟨25, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7203 (main, cell 41 pos 26): `deltaX > 0` on the leaf box. -/
theorem dxp_7203 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨26, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨26, by decide⟩ i)
      (CT755Cell41.leafHi ⟨26, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨26, by decide⟩ i)
      (CT755Cell41.leafHi ⟨26, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7204 (main, cell 41 pos 27): `deltaX > 0` on the leaf box. -/
theorem dxp_7204 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨27, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨27, by decide⟩ i)
      (CT755Cell41.leafHi ⟨27, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨27, by decide⟩ i)
      (CT755Cell41.leafHi ⟨27, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7205 (main, cell 41 pos 28): `deltaX > 0` on the leaf box. -/
theorem dxp_7205 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨28, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨28, by decide⟩ i)
      (CT755Cell41.leafHi ⟨28, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨28, by decide⟩ i)
      (CT755Cell41.leafHi ⟨28, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7206 (main, cell 41 pos 29): `deltaX > 0` on the leaf box. -/
theorem dxp_7206 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨29, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨29, by decide⟩ i)
      (CT755Cell41.leafHi ⟨29, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨29, by decide⟩ i)
      (CT755Cell41.leafHi ⟨29, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7207 (main, cell 41 pos 30): `deltaX > 0` on the leaf box. -/
theorem dxp_7207 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨30, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨30, by decide⟩ i)
      (CT755Cell41.leafHi ⟨30, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨30, by decide⟩ i)
      (CT755Cell41.leafHi ⟨30, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7208 (main, cell 41 pos 31): `deltaX > 0` on the leaf box. -/
theorem dxp_7208 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨31, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨31, by decide⟩ i)
      (CT755Cell41.leafHi ⟨31, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨31, by decide⟩ i)
      (CT755Cell41.leafHi ⟨31, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7210 (main, cell 41 pos 33): `deltaX > 0` on the leaf box. -/
theorem dxp_7210 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨33, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨33, by decide⟩ i)
      (CT755Cell41.leafHi ⟨33, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨33, by decide⟩ i)
      (CT755Cell41.leafHi ⟨33, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7211 (main, cell 41 pos 34): `deltaX > 0` on the leaf box. -/
theorem dxp_7211 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨34, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨34, by decide⟩ i)
      (CT755Cell41.leafHi ⟨34, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨34, by decide⟩ i)
      (CT755Cell41.leafHi ⟨34, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7212 (main, cell 41 pos 35): `deltaX > 0` on the leaf box. -/
theorem dxp_7212 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨35, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨35, by decide⟩ i)
      (CT755Cell41.leafHi ⟨35, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨35, by decide⟩ i)
      (CT755Cell41.leafHi ⟨35, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7213 (main, cell 41 pos 36): `deltaX > 0` on the leaf box. -/
theorem dxp_7213 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨36, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨36, by decide⟩ i)
      (CT755Cell41.leafHi ⟨36, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨36, by decide⟩ i)
      (CT755Cell41.leafHi ⟨36, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7215 (main, cell 41 pos 38): `deltaX > 0` on the leaf box. -/
theorem dxp_7215 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨38, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨38, by decide⟩ i)
      (CT755Cell41.leafHi ⟨38, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨38, by decide⟩ i)
      (CT755Cell41.leafHi ⟨38, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7216 (main, cell 41 pos 39): `deltaX > 0` on the leaf box. -/
theorem dxp_7216 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨39, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨39, by decide⟩ i)
      (CT755Cell41.leafHi ⟨39, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨39, by decide⟩ i)
      (CT755Cell41.leafHi ⟨39, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7217 (main, cell 41 pos 40): `deltaX > 0` on the leaf box. -/
theorem dxp_7217 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨40, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨40, by decide⟩ i)
      (CT755Cell41.leafHi ⟨40, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨40, by decide⟩ i)
      (CT755Cell41.leafHi ⟨40, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7218 (main, cell 41 pos 41): `deltaX > 0` on the leaf box. -/
theorem dxp_7218 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨41, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨41, by decide⟩ i)
      (CT755Cell41.leafHi ⟨41, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨41, by decide⟩ i)
      (CT755Cell41.leafHi ⟨41, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7219 (main, cell 41 pos 42): `deltaX > 0` on the leaf box. -/
theorem dxp_7219 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨42, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨42, by decide⟩ i)
      (CT755Cell41.leafHi ⟨42, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨42, by decide⟩ i)
      (CT755Cell41.leafHi ⟨42, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7220 (main, cell 41 pos 43): `deltaX > 0` on the leaf box. -/
theorem dxp_7220 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨43, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨43, by decide⟩ i)
      (CT755Cell41.leafHi ⟨43, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨43, by decide⟩ i)
      (CT755Cell41.leafHi ⟨43, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7221 (main, cell 41 pos 44): `deltaX > 0` on the leaf box. -/
theorem dxp_7221 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨44, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨44, by decide⟩ i)
      (CT755Cell41.leafHi ⟨44, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨44, by decide⟩ i)
      (CT755Cell41.leafHi ⟨44, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7222 (main, cell 41 pos 45): `deltaX > 0` on the leaf box. -/
theorem dxp_7222 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨45, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨45, by decide⟩ i)
      (CT755Cell41.leafHi ⟨45, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨45, by decide⟩ i)
      (CT755Cell41.leafHi ⟨45, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7223 (main, cell 41 pos 46): `deltaX > 0` on the leaf box. -/
theorem dxp_7223 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨46, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨46, by decide⟩ i)
      (CT755Cell41.leafHi ⟨46, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨46, by decide⟩ i)
      (CT755Cell41.leafHi ⟨46, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7224 (main, cell 41 pos 47): `deltaX > 0` on the leaf box. -/
theorem dxp_7224 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨47, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨47, by decide⟩ i)
      (CT755Cell41.leafHi ⟨47, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨47, by decide⟩ i)
      (CT755Cell41.leafHi ⟨47, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7225 (main, cell 41 pos 48): `deltaX > 0` on the leaf box. -/
theorem dxp_7225 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨48, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨48, by decide⟩ i)
      (CT755Cell41.leafHi ⟨48, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨48, by decide⟩ i)
      (CT755Cell41.leafHi ⟨48, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7227 (main, cell 41 pos 50): `deltaX > 0` on the leaf box. -/
theorem dxp_7227 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨50, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨50, by decide⟩ i)
      (CT755Cell41.leafHi ⟨50, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨50, by decide⟩ i)
      (CT755Cell41.leafHi ⟨50, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7228 (main, cell 41 pos 51): `deltaX > 0` on the leaf box. -/
theorem dxp_7228 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨51, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨51, by decide⟩ i)
      (CT755Cell41.leafHi ⟨51, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨51, by decide⟩ i)
      (CT755Cell41.leafHi ⟨51, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7229 (main, cell 41 pos 52): `deltaX > 0` on the leaf box. -/
theorem dxp_7229 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨52, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨52, by decide⟩ i)
      (CT755Cell41.leafHi ⟨52, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨52, by decide⟩ i)
      (CT755Cell41.leafHi ⟨52, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7230 (main, cell 41 pos 53): `deltaX > 0` on the leaf box. -/
theorem dxp_7230 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨53, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨53, by decide⟩ i)
      (CT755Cell41.leafHi ⟨53, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨53, by decide⟩ i)
      (CT755Cell41.leafHi ⟨53, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7231 (main, cell 41 pos 54): `deltaX > 0` on the leaf box. -/
theorem dxp_7231 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨54, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨54, by decide⟩ i)
      (CT755Cell41.leafHi ⟨54, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨54, by decide⟩ i)
      (CT755Cell41.leafHi ⟨54, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7232 (main, cell 41 pos 55): `deltaX > 0` on the leaf box. -/
theorem dxp_7232 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨55, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨55, by decide⟩ i)
      (CT755Cell41.leafHi ⟨55, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨55, by decide⟩ i)
      (CT755Cell41.leafHi ⟨55, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7233 (main, cell 41 pos 56): `deltaX > 0` on the leaf box. -/
theorem dxp_7233 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨56, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨56, by decide⟩ i)
      (CT755Cell41.leafHi ⟨56, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨56, by decide⟩ i)
      (CT755Cell41.leafHi ⟨56, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7234 (main, cell 41 pos 57): `deltaX > 0` on the leaf box. -/
theorem dxp_7234 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨57, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨57, by decide⟩ i)
      (CT755Cell41.leafHi ⟨57, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨57, by decide⟩ i)
      (CT755Cell41.leafHi ⟨57, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7235 (main, cell 41 pos 58): `deltaX > 0` on the leaf box. -/
theorem dxp_7235 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨58, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨58, by decide⟩ i)
      (CT755Cell41.leafHi ⟨58, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨58, by decide⟩ i)
      (CT755Cell41.leafHi ⟨58, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7236 (main, cell 41 pos 59): `deltaX > 0` on the leaf box. -/
theorem dxp_7236 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨59, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨59, by decide⟩ i)
      (CT755Cell41.leafHi ⟨59, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨59, by decide⟩ i)
      (CT755Cell41.leafHi ⟨59, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7237 (main, cell 41 pos 60): `deltaX > 0` on the leaf box. -/
theorem dxp_7237 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨60, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨60, by decide⟩ i)
      (CT755Cell41.leafHi ⟨60, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨60, by decide⟩ i)
      (CT755Cell41.leafHi ⟨60, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7238 (main, cell 41 pos 61): `deltaX > 0` on the leaf box. -/
theorem dxp_7238 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨61, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨61, by decide⟩ i)
      (CT755Cell41.leafHi ⟨61, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨61, by decide⟩ i)
      (CT755Cell41.leafHi ⟨61, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7239 (main, cell 41 pos 62): `deltaX > 0` on the leaf box. -/
theorem dxp_7239 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨62, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨62, by decide⟩ i)
      (CT755Cell41.leafHi ⟨62, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨62, by decide⟩ i)
      (CT755Cell41.leafHi ⟨62, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7240 (main, cell 41 pos 63): `deltaX > 0` on the leaf box. -/
theorem dxp_7240 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨63, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨63, by decide⟩ i)
      (CT755Cell41.leafHi ⟨63, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨63, by decide⟩ i)
      (CT755Cell41.leafHi ⟨63, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7241 (main, cell 41 pos 64): `deltaX > 0` on the leaf box. -/
theorem dxp_7241 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨64, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨64, by decide⟩ i)
      (CT755Cell41.leafHi ⟨64, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨64, by decide⟩ i)
      (CT755Cell41.leafHi ⟨64, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7242 (main, cell 41 pos 65): `deltaX > 0` on the leaf box. -/
theorem dxp_7242 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨65, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨65, by decide⟩ i)
      (CT755Cell41.leafHi ⟨65, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨65, by decide⟩ i)
      (CT755Cell41.leafHi ⟨65, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7243 (main, cell 41 pos 66): `deltaX > 0` on the leaf box. -/
theorem dxp_7243 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨66, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨66, by decide⟩ i)
      (CT755Cell41.leafHi ⟨66, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨66, by decide⟩ i)
      (CT755Cell41.leafHi ⟨66, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7244 (main, cell 41 pos 67): `deltaX > 0` on the leaf box. -/
theorem dxp_7244 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨67, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨67, by decide⟩ i)
      (CT755Cell41.leafHi ⟨67, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨67, by decide⟩ i)
      (CT755Cell41.leafHi ⟨67, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7245 (main, cell 41 pos 68): `deltaX > 0` on the leaf box. -/
theorem dxp_7245 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨68, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨68, by decide⟩ i)
      (CT755Cell41.leafHi ⟨68, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨68, by decide⟩ i)
      (CT755Cell41.leafHi ⟨68, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7246 (main, cell 41 pos 69): `deltaX > 0` on the leaf box. -/
theorem dxp_7246 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨69, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨69, by decide⟩ i)
      (CT755Cell41.leafHi ⟨69, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨69, by decide⟩ i)
      (CT755Cell41.leafHi ⟨69, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7247 (main, cell 41 pos 70): `deltaX > 0` on the leaf box. -/
theorem dxp_7247 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨70, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨70, by decide⟩ i)
      (CT755Cell41.leafHi ⟨70, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨70, by decide⟩ i)
      (CT755Cell41.leafHi ⟨70, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7249 (main, cell 41 pos 72): `deltaX > 0` on the leaf box. -/
theorem dxp_7249 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨72, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨72, by decide⟩ i)
      (CT755Cell41.leafHi ⟨72, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨72, by decide⟩ i)
      (CT755Cell41.leafHi ⟨72, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7251 (main, cell 41 pos 74): `deltaX > 0` on the leaf box. -/
theorem dxp_7251 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨74, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨74, by decide⟩ i)
      (CT755Cell41.leafHi ⟨74, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨74, by decide⟩ i)
      (CT755Cell41.leafHi ⟨74, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7252 (main, cell 41 pos 75): `deltaX > 0` on the leaf box. -/
theorem dxp_7252 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨75, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨75, by decide⟩ i)
      (CT755Cell41.leafHi ⟨75, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨75, by decide⟩ i)
      (CT755Cell41.leafHi ⟨75, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7253 (main, cell 41 pos 76): `deltaX > 0` on the leaf box. -/
theorem dxp_7253 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨76, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨76, by decide⟩ i)
      (CT755Cell41.leafHi ⟨76, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨76, by decide⟩ i)
      (CT755Cell41.leafHi ⟨76, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7254 (main, cell 41 pos 77): `deltaX > 0` on the leaf box. -/
theorem dxp_7254 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨77, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨77, by decide⟩ i)
      (CT755Cell41.leafHi ⟨77, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨77, by decide⟩ i)
      (CT755Cell41.leafHi ⟨77, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7255 (main, cell 41 pos 78): `deltaX > 0` on the leaf box. -/
theorem dxp_7255 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨78, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨78, by decide⟩ i)
      (CT755Cell41.leafHi ⟨78, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨78, by decide⟩ i)
      (CT755Cell41.leafHi ⟨78, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7256 (main, cell 41 pos 79): `deltaX > 0` on the leaf box. -/
theorem dxp_7256 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨79, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨79, by decide⟩ i)
      (CT755Cell41.leafHi ⟨79, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨79, by decide⟩ i)
      (CT755Cell41.leafHi ⟨79, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7257 (main, cell 41 pos 80): `deltaX > 0` on the leaf box. -/
theorem dxp_7257 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨80, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨80, by decide⟩ i)
      (CT755Cell41.leafHi ⟨80, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨80, by decide⟩ i)
      (CT755Cell41.leafHi ⟨80, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7258 (main, cell 41 pos 81): `deltaX > 0` on the leaf box. -/
theorem dxp_7258 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨81, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨81, by decide⟩ i)
      (CT755Cell41.leafHi ⟨81, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨81, by decide⟩ i)
      (CT755Cell41.leafHi ⟨81, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7259 (main, cell 41 pos 82): `deltaX > 0` on the leaf box. -/
theorem dxp_7259 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨82, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨82, by decide⟩ i)
      (CT755Cell41.leafHi ⟨82, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨82, by decide⟩ i)
      (CT755Cell41.leafHi ⟨82, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7260 (main, cell 41 pos 83): `deltaX > 0` on the leaf box. -/
theorem dxp_7260 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨83, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨83, by decide⟩ i)
      (CT755Cell41.leafHi ⟨83, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨83, by decide⟩ i)
      (CT755Cell41.leafHi ⟨83, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7262 (main, cell 41 pos 85): `deltaX > 0` on the leaf box. -/
theorem dxp_7262 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨85, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨85, by decide⟩ i)
      (CT755Cell41.leafHi ⟨85, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨85, by decide⟩ i)
      (CT755Cell41.leafHi ⟨85, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7264 (main, cell 41 pos 87): `deltaX > 0` on the leaf box. -/
theorem dxp_7264 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨87, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨87, by decide⟩ i)
      (CT755Cell41.leafHi ⟨87, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨87, by decide⟩ i)
      (CT755Cell41.leafHi ⟨87, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7265 (main, cell 41 pos 88): `deltaX > 0` on the leaf box. -/
theorem dxp_7265 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨88, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨88, by decide⟩ i)
      (CT755Cell41.leafHi ⟨88, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨88, by decide⟩ i)
      (CT755Cell41.leafHi ⟨88, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7266 (main, cell 41 pos 89): `deltaX > 0` on the leaf box. -/
theorem dxp_7266 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨89, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨89, by decide⟩ i)
      (CT755Cell41.leafHi ⟨89, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨89, by decide⟩ i)
      (CT755Cell41.leafHi ⟨89, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7267 (main, cell 41 pos 90): `deltaX > 0` on the leaf box. -/
theorem dxp_7267 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨90, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨90, by decide⟩ i)
      (CT755Cell41.leafHi ⟨90, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨90, by decide⟩ i)
      (CT755Cell41.leafHi ⟨90, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7268 (main, cell 41 pos 91): `deltaX > 0` on the leaf box. -/
theorem dxp_7268 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨91, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨91, by decide⟩ i)
      (CT755Cell41.leafHi ⟨91, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨91, by decide⟩ i)
      (CT755Cell41.leafHi ⟨91, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7270 (main, cell 41 pos 93): `deltaX > 0` on the leaf box. -/
theorem dxp_7270 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨93, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨93, by decide⟩ i)
      (CT755Cell41.leafHi ⟨93, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨93, by decide⟩ i)
      (CT755Cell41.leafHi ⟨93, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7272 (main, cell 41 pos 95): `deltaX > 0` on the leaf box. -/
theorem dxp_7272 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨95, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨95, by decide⟩ i)
      (CT755Cell41.leafHi ⟨95, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨95, by decide⟩ i)
      (CT755Cell41.leafHi ⟨95, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7273 (main, cell 41 pos 96): `deltaX > 0` on the leaf box. -/
theorem dxp_7273 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨96, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨96, by decide⟩ i)
      (CT755Cell41.leafHi ⟨96, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨96, by decide⟩ i)
      (CT755Cell41.leafHi ⟨96, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7274 (main, cell 41 pos 97): `deltaX > 0` on the leaf box. -/
theorem dxp_7274 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨97, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨97, by decide⟩ i)
      (CT755Cell41.leafHi ⟨97, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨97, by decide⟩ i)
      (CT755Cell41.leafHi ⟨97, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7275 (main, cell 41 pos 98): `deltaX > 0` on the leaf box. -/
theorem dxp_7275 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨98, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨98, by decide⟩ i)
      (CT755Cell41.leafHi ⟨98, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨98, by decide⟩ i)
      (CT755Cell41.leafHi ⟨98, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7276 (main, cell 41 pos 99): `deltaX > 0` on the leaf box. -/
theorem dxp_7276 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨99, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨99, by decide⟩ i)
      (CT755Cell41.leafHi ⟨99, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨99, by decide⟩ i)
      (CT755Cell41.leafHi ⟨99, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7277 (main, cell 41 pos 100): `deltaX > 0` on the leaf box. -/
theorem dxp_7277 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨100, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨100, by decide⟩ i)
      (CT755Cell41.leafHi ⟨100, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨100, by decide⟩ i)
      (CT755Cell41.leafHi ⟨100, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7278 (main, cell 41 pos 101): `deltaX > 0` on the leaf box. -/
theorem dxp_7278 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨101, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨101, by decide⟩ i)
      (CT755Cell41.leafHi ⟨101, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨101, by decide⟩ i)
      (CT755Cell41.leafHi ⟨101, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7279 (main, cell 41 pos 102): `deltaX > 0` on the leaf box. -/
theorem dxp_7279 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨102, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨102, by decide⟩ i)
      (CT755Cell41.leafHi ⟨102, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨102, by decide⟩ i)
      (CT755Cell41.leafHi ⟨102, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7280 (main, cell 41 pos 103): `deltaX > 0` on the leaf box. -/
theorem dxp_7280 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨103, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨103, by decide⟩ i)
      (CT755Cell41.leafHi ⟨103, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨103, by decide⟩ i)
      (CT755Cell41.leafHi ⟨103, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7281 (main, cell 41 pos 104): `deltaX > 0` on the leaf box. -/
theorem dxp_7281 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨104, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨104, by decide⟩ i)
      (CT755Cell41.leafHi ⟨104, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨104, by decide⟩ i)
      (CT755Cell41.leafHi ⟨104, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7282 (main, cell 41 pos 105): `deltaX > 0` on the leaf box. -/
theorem dxp_7282 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨105, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨105, by decide⟩ i)
      (CT755Cell41.leafHi ⟨105, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨105, by decide⟩ i)
      (CT755Cell41.leafHi ⟨105, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7283 (main, cell 41 pos 106): `deltaX > 0` on the leaf box. -/
theorem dxp_7283 (x : Fin 6 → ℝ)
    (hx : (CT755Cell41.leafB ⟨106, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell41.leafLo ⟨106, by decide⟩ i)
      (CT755Cell41.leafHi ⟨106, by decide⟩ i))
    (fun i => halfQ (CT755Cell41.leafLo ⟨106, by decide⟩ i)
      (CT755Cell41.leafHi ⟨106, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- The cell leaves as one dispatch. -/
theorem all_leaves (j : Fin 107) : ∀ x : Fin 6 → ℝ,
    (CT755Cell41.leafB j).mem x → SB755.P x := by
  intro x hx
  fin_cases j
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨0, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨0, by decide⟩ i)
        (hx i).1)
      (dxp_7177 x hx)
      (P2LmainB154.L7177.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨1, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨1, by decide⟩ i)
        (hx i).1)
      (dxp_7178 x hx)
      (P2LmainB154.L7178.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨2, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨2, by decide⟩ i)
        (hx i).1)
      (dxp_7179 x hx)
      (P2LmainB154.L7179.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨3, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨3, by decide⟩ i)
        (hx i).1)
      (dxp_7180 x hx)
      (P2LmainB154.L7180.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨4, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨4, by decide⟩ i)
        (hx i).1)
      (dxp_7181 x hx)
      (P2LmainB154.L7181.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨5, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨5, by decide⟩ i)
        (hx i).1)
      (dxp_7182 x hx)
      (P2LmainB154.L7182.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨6, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨6, by decide⟩ i)
        (hx i).1)
      (dxp_7183 x hx)
      (P2LmainB154.L7183.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨7, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨7, by decide⟩ i)
        (hx i).1)
      (dxp_7184 x hx)
      (P2LmainB154.L7184.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨8, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨8, by decide⟩ i)
        (hx i).1)
      (dxp_7185 x hx)
      (P2LmainB154.L7185.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨9, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨9, by decide⟩ i)
        (hx i).1)
      (dxp_7186 x hx)
      (P2LmainB154.L7186.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨10, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨10, by decide⟩ i)
        (hx i).1)
      (dxp_7187 x hx)
      (P2LmainB154.L7187.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨11, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨11, by decide⟩ i)
        (hx i).1)
      (dxp_7188 x hx)
      (P2LmainB154.L7188.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨12, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨12, by decide⟩ i)
        (hx i).1)
      (dxp_7189 x hx)
      (P2LmainB154.L7189.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨13, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨13, by decide⟩ i)
        (hx i).1)
      (dxp_7190 x hx)
      (P2LmainB154.L7190.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨14, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨14, by decide⟩ i)
        (hx i).1)
      (dxp_7191 x hx)
      (P2LmainB154.L7191.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨15, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨15, by decide⟩ i)
        (hx i).1)
      (dxp_7192 x hx)
      (P2LmainB154.L7192.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨16, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨16, by decide⟩ i)
        (hx i).1)
      (dxp_7193 x hx)
      (P2LmainB154.L7193.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨17, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨17, by decide⟩ i)
        (hx i).1)
      (dxp_7194 x hx)
      (P2LmainB154.L7194.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨18, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨18, by decide⟩ i)
        (hx i).1)
      (dxp_7195 x hx)
      (P2LmainB154.L7195.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨19, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨19, by decide⟩ i)
        (hx i).1)
      (dxp_7196 x hx)
      (P2LmainB154.L7196.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨20, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨20, by decide⟩ i)
        (hx i).1)
      (dxp_7197 x hx)
      (P2LmainB154.L7197.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨21, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨21, by decide⟩ i)
        (hx i).1)
      (dxp_7198 x hx)
      (P2LmainB154.L7198.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨22, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨22, by decide⟩ i)
        (hx i).1)
      (dxp_7199 x hx)
      (P2LmainB154.L7199.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨23, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨23, by decide⟩ i)
        (hx i).1)
      (dxp_7200 x hx)
      (P2LmainB154.L7200.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨24, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨24, by decide⟩ i)
        (hx i).1)
      (dxp_7201 x hx)
      (P2LmainB155.L7201.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨25, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨25, by decide⟩ i)
        (hx i).1)
      (dxp_7202 x hx)
      (P2LmainB155.L7202.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨26, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨26, by decide⟩ i)
        (hx i).1)
      (dxp_7203 x hx)
      (P2LmainB155.L7203.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨27, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨27, by decide⟩ i)
        (hx i).1)
      (dxp_7204 x hx)
      (P2LmainB155.L7204.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨28, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨28, by decide⟩ i)
        (hx i).1)
      (dxp_7205 x hx)
      (P2LmainB155.L7205.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨29, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨29, by decide⟩ i)
        (hx i).1)
      (dxp_7206 x hx)
      (P2LmainB155.L7206.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨30, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨30, by decide⟩ i)
        (hx i).1)
      (dxp_7207 x hx)
      (P2LmainB155.L7207.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨31, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨31, by decide⟩ i)
        (hx i).1)
      (dxp_7208 x hx)
      (P2LmainB155.L7208.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨32, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨32, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7209.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨33, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨33, by decide⟩ i)
        (hx i).1)
      (dxp_7210 x hx)
      (P2LmainB155.L7210.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨34, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨34, by decide⟩ i)
        (hx i).1)
      (dxp_7211 x hx)
      (P2LmainB155.L7211.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨35, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨35, by decide⟩ i)
        (hx i).1)
      (dxp_7212 x hx)
      (P2LmainB155.L7212.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨36, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨36, by decide⟩ i)
        (hx i).1)
      (dxp_7213 x hx)
      (P2LmainB155.L7213.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨37, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨37, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7214.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨38, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨38, by decide⟩ i)
        (hx i).1)
      (dxp_7215 x hx)
      (P2LmainB155.L7215.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨39, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨39, by decide⟩ i)
        (hx i).1)
      (dxp_7216 x hx)
      (P2LmainB155.L7216.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨40, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨40, by decide⟩ i)
        (hx i).1)
      (dxp_7217 x hx)
      (P2LmainB155.L7217.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨41, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨41, by decide⟩ i)
        (hx i).1)
      (dxp_7218 x hx)
      (P2LmainB155.L7218.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨42, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨42, by decide⟩ i)
        (hx i).1)
      (dxp_7219 x hx)
      (P2LmainB155.L7219.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨43, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨43, by decide⟩ i)
        (hx i).1)
      (dxp_7220 x hx)
      (P2LmainB155.L7220.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨44, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨44, by decide⟩ i)
        (hx i).1)
      (dxp_7221 x hx)
      (P2LmainB155.L7221.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨45, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨45, by decide⟩ i)
        (hx i).1)
      (dxp_7222 x hx)
      (P2LmainB155.L7222.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨46, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨46, by decide⟩ i)
        (hx i).1)
      (dxp_7223 x hx)
      (P2LmainB155.L7223.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨47, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨47, by decide⟩ i)
        (hx i).1)
      (dxp_7224 x hx)
      (P2LmainB155.L7224.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨48, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨48, by decide⟩ i)
        (hx i).1)
      (dxp_7225 x hx)
      (P2LmainB155.L7225.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B3.L7226.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨50, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨50, by decide⟩ i)
        (hx i).1)
      (dxp_7227 x hx)
      (P2LmainB155.L7227.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨51, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨51, by decide⟩ i)
        (hx i).1)
      (dxp_7228 x hx)
      (P2LmainB155.L7228.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨52, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨52, by decide⟩ i)
        (hx i).1)
      (dxp_7229 x hx)
      (P2LmainB156.L7229.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨53, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨53, by decide⟩ i)
        (hx i).1)
      (dxp_7230 x hx)
      (P2LmainB156.L7230.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨54, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨54, by decide⟩ i)
        (hx i).1)
      (dxp_7231 x hx)
      (P2LmainB156.L7231.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨55, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨55, by decide⟩ i)
        (hx i).1)
      (dxp_7232 x hx)
      (P2LmainB156.L7232.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨56, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨56, by decide⟩ i)
        (hx i).1)
      (dxp_7233 x hx)
      (P2LmainB156.L7233.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨57, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨57, by decide⟩ i)
        (hx i).1)
      (dxp_7234 x hx)
      (P2LmainB156.L7234.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨58, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨58, by decide⟩ i)
        (hx i).1)
      (dxp_7235 x hx)
      (P2LmainB156.L7235.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨59, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨59, by decide⟩ i)
        (hx i).1)
      (dxp_7236 x hx)
      (P2LmainB156.L7236.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨60, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨60, by decide⟩ i)
        (hx i).1)
      (dxp_7237 x hx)
      (P2LmainB156.L7237.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨61, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨61, by decide⟩ i)
        (hx i).1)
      (dxp_7238 x hx)
      (P2LmainB156.L7238.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨62, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨62, by decide⟩ i)
        (hx i).1)
      (dxp_7239 x hx)
      (P2LmainB156.L7239.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨63, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨63, by decide⟩ i)
        (hx i).1)
      (dxp_7240 x hx)
      (P2LmainB156.L7240.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨64, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨64, by decide⟩ i)
        (hx i).1)
      (dxp_7241 x hx)
      (P2LmainB156.L7241.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨65, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨65, by decide⟩ i)
        (hx i).1)
      (dxp_7242 x hx)
      (P2LmainB156.L7242.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨66, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨66, by decide⟩ i)
        (hx i).1)
      (dxp_7243 x hx)
      (P2LmainB156.L7243.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨67, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨67, by decide⟩ i)
        (hx i).1)
      (dxp_7244 x hx)
      (P2LmainB156.L7244.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨68, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨68, by decide⟩ i)
        (hx i).1)
      (dxp_7245 x hx)
      (P2LmainB156.L7245.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨69, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨69, by decide⟩ i)
        (hx i).1)
      (dxp_7246 x hx)
      (P2LmainB156.L7246.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨70, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨70, by decide⟩ i)
        (hx i).1)
      (dxp_7247 x hx)
      (P2LmainB156.L7247.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B3.L7248.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨72, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨72, by decide⟩ i)
        (hx i).1)
      (dxp_7249 x hx)
      (P2LmainB156.L7249.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B3.L7250.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨74, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨74, by decide⟩ i)
        (hx i).1)
      (dxp_7251 x hx)
      (P2LmainB156.L7251.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨75, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨75, by decide⟩ i)
        (hx i).1)
      (dxp_7252 x hx)
      (P2LmainB156.L7252.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨76, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨76, by decide⟩ i)
        (hx i).1)
      (dxp_7253 x hx)
      (P2LmainB156.L7253.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨77, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨77, by decide⟩ i)
        (hx i).1)
      (dxp_7254 x hx)
      (P2LmainB156.L7254.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨78, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨78, by decide⟩ i)
        (hx i).1)
      (dxp_7255 x hx)
      (P2LmainB156.L7255.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨79, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨79, by decide⟩ i)
        (hx i).1)
      (dxp_7256 x hx)
      (P2LmainB157.L7256.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨80, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨80, by decide⟩ i)
        (hx i).1)
      (dxp_7257 x hx)
      (P2LmainB157.L7257.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨81, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨81, by decide⟩ i)
        (hx i).1)
      (dxp_7258 x hx)
      (P2LmainB157.L7258.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨82, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨82, by decide⟩ i)
        (hx i).1)
      (dxp_7259 x hx)
      (P2LmainB157.L7259.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨83, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨83, by decide⟩ i)
        (hx i).1)
      (dxp_7260 x hx)
      (P2LmainB157.L7260.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨84, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨84, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7261.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨85, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨85, by decide⟩ i)
        (hx i).1)
      (dxp_7262 x hx)
      (P2LmainB157.L7262.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨86, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨86, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7263.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨87, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨87, by decide⟩ i)
        (hx i).1)
      (dxp_7264 x hx)
      (P2LmainB157.L7264.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨88, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨88, by decide⟩ i)
        (hx i).1)
      (dxp_7265 x hx)
      (P2LmainB157.L7265.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨89, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨89, by decide⟩ i)
        (hx i).1)
      (dxp_7266 x hx)
      (P2LmainB157.L7266.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨90, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨90, by decide⟩ i)
        (hx i).1)
      (dxp_7267 x hx)
      (P2LmainB157.L7267.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨91, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨91, by decide⟩ i)
        (hx i).1)
      (dxp_7268 x hx)
      (P2LmainB157.L7268.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨92, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨92, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7269.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨93, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨93, by decide⟩ i)
        (hx i).1)
      (dxp_7270 x hx)
      (P2LmainB157.L7270.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨94, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨94, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7271.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨95, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨95, by decide⟩ i)
        (hx i).1)
      (dxp_7272 x hx)
      (P2LmainB157.L7272.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨96, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨96, by decide⟩ i)
        (hx i).1)
      (dxp_7273 x hx)
      (P2LmainB157.L7273.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨97, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨97, by decide⟩ i)
        (hx i).1)
      (dxp_7274 x hx)
      (P2LmainB157.L7274.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨98, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨98, by decide⟩ i)
        (hx i).1)
      (dxp_7275 x hx)
      (P2LmainB157.L7275.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨99, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨99, by decide⟩ i)
        (hx i).1)
      (dxp_7276 x hx)
      (P2LmainB157.L7276.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨100, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨100, by decide⟩ i)
        (hx i).1)
      (dxp_7277 x hx)
      (P2LmainB157.L7277.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨101, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨101, by decide⟩ i)
        (hx i).1)
      (dxp_7278 x hx)
      (P2LmainB157.L7278.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨102, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨102, by decide⟩ i)
        (hx i).1)
      (dxp_7279 x hx)
      (P2LmainB157.L7279.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨103, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨103, by decide⟩ i)
        (hx i).1)
      (dxp_7280 x hx)
      (P2LmainB157.L7280.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨104, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨104, by decide⟩ i)
        (hx i).1)
      (dxp_7281 x hx)
      (P2LmainB157.L7281.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨105, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨105, by decide⟩ i)
        (hx i).1)
      (dxp_7282 x hx)
      (P2LmainB157.L7282.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell41.leafLo ⟨106, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨106, by decide⟩ i)
        (hx i).1)
      (dxp_7283 x hx)
      (P2LmainB157.L7283.target_pos x hx)

/-- **Cell cover**: the whole cell box satisfies the cover predicate. -/
theorem cell_cover (x : Fin 6 → ℝ) (hx : (SB755.cellBox 41).mem x) :
    SB755.P x :=
  CT755Cell41.coverTree_covers (fun j => all_leaves j) x hx

end

#print axioms cell_cover

end RT755Cell41
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
