/-
P2RT51 — lane `t11-222-land-w1` (2026-12-06).

Cell 51: 60 leaves (main:60).
Per-leaf disjunct dispatch + the cell cover through `CT755Cell51.coverTree`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.DeltaXTaylor
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Disj
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB183
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB184
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB185
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB186

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot755
namespace RT755Cell51

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero toQ_lt toQ_dZero)

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section

/-- Every cell leaf box has a strictly positive lower corner. -/
theorem leafLo_pos (j : Fin 60) (i : Fin 6) :
    (0 : ℚ) < ((CT755Cell51.leafLo j i).toQ) := by
  have h : (dZero.lt (CT755Cell51.leafLo j i)) = true := by
    revert j i
    decide +kernel
  have h2 := (toQ_lt dZero (CT755Cell51.leafLo j i)).mp h
  rwa [toQ_dZero] at h2

/-- Leaf 8177 (main, cell 51 pos 0): `deltaX > 0` on the leaf box. -/
theorem dxp_8177 (x : Fin 6 → ℝ)
    (hx : (CT755Cell51.leafB ⟨0, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell51.leafLo ⟨0, by decide⟩ i)
      (CT755Cell51.leafHi ⟨0, by decide⟩ i))
    (fun i => halfQ (CT755Cell51.leafLo ⟨0, by decide⟩ i)
      (CT755Cell51.leafHi ⟨0, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8178 (main, cell 51 pos 1): `deltaX > 0` on the leaf box. -/
theorem dxp_8178 (x : Fin 6 → ℝ)
    (hx : (CT755Cell51.leafB ⟨1, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell51.leafLo ⟨1, by decide⟩ i)
      (CT755Cell51.leafHi ⟨1, by decide⟩ i))
    (fun i => halfQ (CT755Cell51.leafLo ⟨1, by decide⟩ i)
      (CT755Cell51.leafHi ⟨1, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8179 (main, cell 51 pos 2): `deltaX > 0` on the leaf box. -/
theorem dxp_8179 (x : Fin 6 → ℝ)
    (hx : (CT755Cell51.leafB ⟨2, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell51.leafLo ⟨2, by decide⟩ i)
      (CT755Cell51.leafHi ⟨2, by decide⟩ i))
    (fun i => halfQ (CT755Cell51.leafLo ⟨2, by decide⟩ i)
      (CT755Cell51.leafHi ⟨2, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8180 (main, cell 51 pos 3): `deltaX > 0` on the leaf box. -/
theorem dxp_8180 (x : Fin 6 → ℝ)
    (hx : (CT755Cell51.leafB ⟨3, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell51.leafLo ⟨3, by decide⟩ i)
      (CT755Cell51.leafHi ⟨3, by decide⟩ i))
    (fun i => halfQ (CT755Cell51.leafLo ⟨3, by decide⟩ i)
      (CT755Cell51.leafHi ⟨3, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8181 (main, cell 51 pos 4): `deltaX > 0` on the leaf box. -/
theorem dxp_8181 (x : Fin 6 → ℝ)
    (hx : (CT755Cell51.leafB ⟨4, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell51.leafLo ⟨4, by decide⟩ i)
      (CT755Cell51.leafHi ⟨4, by decide⟩ i))
    (fun i => halfQ (CT755Cell51.leafLo ⟨4, by decide⟩ i)
      (CT755Cell51.leafHi ⟨4, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8182 (main, cell 51 pos 5): `deltaX > 0` on the leaf box. -/
theorem dxp_8182 (x : Fin 6 → ℝ)
    (hx : (CT755Cell51.leafB ⟨5, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell51.leafLo ⟨5, by decide⟩ i)
      (CT755Cell51.leafHi ⟨5, by decide⟩ i))
    (fun i => halfQ (CT755Cell51.leafLo ⟨5, by decide⟩ i)
      (CT755Cell51.leafHi ⟨5, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8183 (main, cell 51 pos 6): `deltaX > 0` on the leaf box. -/
theorem dxp_8183 (x : Fin 6 → ℝ)
    (hx : (CT755Cell51.leafB ⟨6, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell51.leafLo ⟨6, by decide⟩ i)
      (CT755Cell51.leafHi ⟨6, by decide⟩ i))
    (fun i => halfQ (CT755Cell51.leafLo ⟨6, by decide⟩ i)
      (CT755Cell51.leafHi ⟨6, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8184 (main, cell 51 pos 7): `deltaX > 0` on the leaf box. -/
theorem dxp_8184 (x : Fin 6 → ℝ)
    (hx : (CT755Cell51.leafB ⟨7, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell51.leafLo ⟨7, by decide⟩ i)
      (CT755Cell51.leafHi ⟨7, by decide⟩ i))
    (fun i => halfQ (CT755Cell51.leafLo ⟨7, by decide⟩ i)
      (CT755Cell51.leafHi ⟨7, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8185 (main, cell 51 pos 8): `deltaX > 0` on the leaf box. -/
theorem dxp_8185 (x : Fin 6 → ℝ)
    (hx : (CT755Cell51.leafB ⟨8, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell51.leafLo ⟨8, by decide⟩ i)
      (CT755Cell51.leafHi ⟨8, by decide⟩ i))
    (fun i => halfQ (CT755Cell51.leafLo ⟨8, by decide⟩ i)
      (CT755Cell51.leafHi ⟨8, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8186 (main, cell 51 pos 9): `deltaX > 0` on the leaf box. -/
theorem dxp_8186 (x : Fin 6 → ℝ)
    (hx : (CT755Cell51.leafB ⟨9, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell51.leafLo ⟨9, by decide⟩ i)
      (CT755Cell51.leafHi ⟨9, by decide⟩ i))
    (fun i => halfQ (CT755Cell51.leafLo ⟨9, by decide⟩ i)
      (CT755Cell51.leafHi ⟨9, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8187 (main, cell 51 pos 10): `deltaX > 0` on the leaf box. -/
theorem dxp_8187 (x : Fin 6 → ℝ)
    (hx : (CT755Cell51.leafB ⟨10, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell51.leafLo ⟨10, by decide⟩ i)
      (CT755Cell51.leafHi ⟨10, by decide⟩ i))
    (fun i => halfQ (CT755Cell51.leafLo ⟨10, by decide⟩ i)
      (CT755Cell51.leafHi ⟨10, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8188 (main, cell 51 pos 11): `deltaX > 0` on the leaf box. -/
theorem dxp_8188 (x : Fin 6 → ℝ)
    (hx : (CT755Cell51.leafB ⟨11, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell51.leafLo ⟨11, by decide⟩ i)
      (CT755Cell51.leafHi ⟨11, by decide⟩ i))
    (fun i => halfQ (CT755Cell51.leafLo ⟨11, by decide⟩ i)
      (CT755Cell51.leafHi ⟨11, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8189 (main, cell 51 pos 12): `deltaX > 0` on the leaf box. -/
theorem dxp_8189 (x : Fin 6 → ℝ)
    (hx : (CT755Cell51.leafB ⟨12, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell51.leafLo ⟨12, by decide⟩ i)
      (CT755Cell51.leafHi ⟨12, by decide⟩ i))
    (fun i => halfQ (CT755Cell51.leafLo ⟨12, by decide⟩ i)
      (CT755Cell51.leafHi ⟨12, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8190 (main, cell 51 pos 13): `deltaX > 0` on the leaf box. -/
theorem dxp_8190 (x : Fin 6 → ℝ)
    (hx : (CT755Cell51.leafB ⟨13, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell51.leafLo ⟨13, by decide⟩ i)
      (CT755Cell51.leafHi ⟨13, by decide⟩ i))
    (fun i => halfQ (CT755Cell51.leafLo ⟨13, by decide⟩ i)
      (CT755Cell51.leafHi ⟨13, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8191 (main, cell 51 pos 14): `deltaX > 0` on the leaf box. -/
theorem dxp_8191 (x : Fin 6 → ℝ)
    (hx : (CT755Cell51.leafB ⟨14, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell51.leafLo ⟨14, by decide⟩ i)
      (CT755Cell51.leafHi ⟨14, by decide⟩ i))
    (fun i => halfQ (CT755Cell51.leafLo ⟨14, by decide⟩ i)
      (CT755Cell51.leafHi ⟨14, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8192 (main, cell 51 pos 15): `deltaX > 0` on the leaf box. -/
theorem dxp_8192 (x : Fin 6 → ℝ)
    (hx : (CT755Cell51.leafB ⟨15, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell51.leafLo ⟨15, by decide⟩ i)
      (CT755Cell51.leafHi ⟨15, by decide⟩ i))
    (fun i => halfQ (CT755Cell51.leafLo ⟨15, by decide⟩ i)
      (CT755Cell51.leafHi ⟨15, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8193 (main, cell 51 pos 16): `deltaX > 0` on the leaf box. -/
theorem dxp_8193 (x : Fin 6 → ℝ)
    (hx : (CT755Cell51.leafB ⟨16, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell51.leafLo ⟨16, by decide⟩ i)
      (CT755Cell51.leafHi ⟨16, by decide⟩ i))
    (fun i => halfQ (CT755Cell51.leafLo ⟨16, by decide⟩ i)
      (CT755Cell51.leafHi ⟨16, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8194 (main, cell 51 pos 17): `deltaX > 0` on the leaf box. -/
theorem dxp_8194 (x : Fin 6 → ℝ)
    (hx : (CT755Cell51.leafB ⟨17, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell51.leafLo ⟨17, by decide⟩ i)
      (CT755Cell51.leafHi ⟨17, by decide⟩ i))
    (fun i => halfQ (CT755Cell51.leafLo ⟨17, by decide⟩ i)
      (CT755Cell51.leafHi ⟨17, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8195 (main, cell 51 pos 18): `deltaX > 0` on the leaf box. -/
theorem dxp_8195 (x : Fin 6 → ℝ)
    (hx : (CT755Cell51.leafB ⟨18, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell51.leafLo ⟨18, by decide⟩ i)
      (CT755Cell51.leafHi ⟨18, by decide⟩ i))
    (fun i => halfQ (CT755Cell51.leafLo ⟨18, by decide⟩ i)
      (CT755Cell51.leafHi ⟨18, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8196 (main, cell 51 pos 19): `deltaX > 0` on the leaf box. -/
theorem dxp_8196 (x : Fin 6 → ℝ)
    (hx : (CT755Cell51.leafB ⟨19, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell51.leafLo ⟨19, by decide⟩ i)
      (CT755Cell51.leafHi ⟨19, by decide⟩ i))
    (fun i => halfQ (CT755Cell51.leafLo ⟨19, by decide⟩ i)
      (CT755Cell51.leafHi ⟨19, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8197 (main, cell 51 pos 20): `deltaX > 0` on the leaf box. -/
theorem dxp_8197 (x : Fin 6 → ℝ)
    (hx : (CT755Cell51.leafB ⟨20, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell51.leafLo ⟨20, by decide⟩ i)
      (CT755Cell51.leafHi ⟨20, by decide⟩ i))
    (fun i => halfQ (CT755Cell51.leafLo ⟨20, by decide⟩ i)
      (CT755Cell51.leafHi ⟨20, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8198 (main, cell 51 pos 21): `deltaX > 0` on the leaf box. -/
theorem dxp_8198 (x : Fin 6 → ℝ)
    (hx : (CT755Cell51.leafB ⟨21, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell51.leafLo ⟨21, by decide⟩ i)
      (CT755Cell51.leafHi ⟨21, by decide⟩ i))
    (fun i => halfQ (CT755Cell51.leafLo ⟨21, by decide⟩ i)
      (CT755Cell51.leafHi ⟨21, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8199 (main, cell 51 pos 22): `deltaX > 0` on the leaf box. -/
theorem dxp_8199 (x : Fin 6 → ℝ)
    (hx : (CT755Cell51.leafB ⟨22, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell51.leafLo ⟨22, by decide⟩ i)
      (CT755Cell51.leafHi ⟨22, by decide⟩ i))
    (fun i => halfQ (CT755Cell51.leafLo ⟨22, by decide⟩ i)
      (CT755Cell51.leafHi ⟨22, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8200 (main, cell 51 pos 23): `deltaX > 0` on the leaf box. -/
theorem dxp_8200 (x : Fin 6 → ℝ)
    (hx : (CT755Cell51.leafB ⟨23, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell51.leafLo ⟨23, by decide⟩ i)
      (CT755Cell51.leafHi ⟨23, by decide⟩ i))
    (fun i => halfQ (CT755Cell51.leafLo ⟨23, by decide⟩ i)
      (CT755Cell51.leafHi ⟨23, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8201 (main, cell 51 pos 24): `deltaX > 0` on the leaf box. -/
theorem dxp_8201 (x : Fin 6 → ℝ)
    (hx : (CT755Cell51.leafB ⟨24, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell51.leafLo ⟨24, by decide⟩ i)
      (CT755Cell51.leafHi ⟨24, by decide⟩ i))
    (fun i => halfQ (CT755Cell51.leafLo ⟨24, by decide⟩ i)
      (CT755Cell51.leafHi ⟨24, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8202 (main, cell 51 pos 25): `deltaX > 0` on the leaf box. -/
theorem dxp_8202 (x : Fin 6 → ℝ)
    (hx : (CT755Cell51.leafB ⟨25, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell51.leafLo ⟨25, by decide⟩ i)
      (CT755Cell51.leafHi ⟨25, by decide⟩ i))
    (fun i => halfQ (CT755Cell51.leafLo ⟨25, by decide⟩ i)
      (CT755Cell51.leafHi ⟨25, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8203 (main, cell 51 pos 26): `deltaX > 0` on the leaf box. -/
theorem dxp_8203 (x : Fin 6 → ℝ)
    (hx : (CT755Cell51.leafB ⟨26, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell51.leafLo ⟨26, by decide⟩ i)
      (CT755Cell51.leafHi ⟨26, by decide⟩ i))
    (fun i => halfQ (CT755Cell51.leafLo ⟨26, by decide⟩ i)
      (CT755Cell51.leafHi ⟨26, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8204 (main, cell 51 pos 27): `deltaX > 0` on the leaf box. -/
theorem dxp_8204 (x : Fin 6 → ℝ)
    (hx : (CT755Cell51.leafB ⟨27, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell51.leafLo ⟨27, by decide⟩ i)
      (CT755Cell51.leafHi ⟨27, by decide⟩ i))
    (fun i => halfQ (CT755Cell51.leafLo ⟨27, by decide⟩ i)
      (CT755Cell51.leafHi ⟨27, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8205 (main, cell 51 pos 28): `deltaX > 0` on the leaf box. -/
theorem dxp_8205 (x : Fin 6 → ℝ)
    (hx : (CT755Cell51.leafB ⟨28, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell51.leafLo ⟨28, by decide⟩ i)
      (CT755Cell51.leafHi ⟨28, by decide⟩ i))
    (fun i => halfQ (CT755Cell51.leafLo ⟨28, by decide⟩ i)
      (CT755Cell51.leafHi ⟨28, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8206 (main, cell 51 pos 29): `deltaX > 0` on the leaf box. -/
theorem dxp_8206 (x : Fin 6 → ℝ)
    (hx : (CT755Cell51.leafB ⟨29, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell51.leafLo ⟨29, by decide⟩ i)
      (CT755Cell51.leafHi ⟨29, by decide⟩ i))
    (fun i => halfQ (CT755Cell51.leafLo ⟨29, by decide⟩ i)
      (CT755Cell51.leafHi ⟨29, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8207 (main, cell 51 pos 30): `deltaX > 0` on the leaf box. -/
theorem dxp_8207 (x : Fin 6 → ℝ)
    (hx : (CT755Cell51.leafB ⟨30, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell51.leafLo ⟨30, by decide⟩ i)
      (CT755Cell51.leafHi ⟨30, by decide⟩ i))
    (fun i => halfQ (CT755Cell51.leafLo ⟨30, by decide⟩ i)
      (CT755Cell51.leafHi ⟨30, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8208 (main, cell 51 pos 31): `deltaX > 0` on the leaf box. -/
theorem dxp_8208 (x : Fin 6 → ℝ)
    (hx : (CT755Cell51.leafB ⟨31, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell51.leafLo ⟨31, by decide⟩ i)
      (CT755Cell51.leafHi ⟨31, by decide⟩ i))
    (fun i => halfQ (CT755Cell51.leafLo ⟨31, by decide⟩ i)
      (CT755Cell51.leafHi ⟨31, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8209 (main, cell 51 pos 32): `deltaX > 0` on the leaf box. -/
theorem dxp_8209 (x : Fin 6 → ℝ)
    (hx : (CT755Cell51.leafB ⟨32, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell51.leafLo ⟨32, by decide⟩ i)
      (CT755Cell51.leafHi ⟨32, by decide⟩ i))
    (fun i => halfQ (CT755Cell51.leafLo ⟨32, by decide⟩ i)
      (CT755Cell51.leafHi ⟨32, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8210 (main, cell 51 pos 33): `deltaX > 0` on the leaf box. -/
theorem dxp_8210 (x : Fin 6 → ℝ)
    (hx : (CT755Cell51.leafB ⟨33, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell51.leafLo ⟨33, by decide⟩ i)
      (CT755Cell51.leafHi ⟨33, by decide⟩ i))
    (fun i => halfQ (CT755Cell51.leafLo ⟨33, by decide⟩ i)
      (CT755Cell51.leafHi ⟨33, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8211 (main, cell 51 pos 34): `deltaX > 0` on the leaf box. -/
theorem dxp_8211 (x : Fin 6 → ℝ)
    (hx : (CT755Cell51.leafB ⟨34, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell51.leafLo ⟨34, by decide⟩ i)
      (CT755Cell51.leafHi ⟨34, by decide⟩ i))
    (fun i => halfQ (CT755Cell51.leafLo ⟨34, by decide⟩ i)
      (CT755Cell51.leafHi ⟨34, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8212 (main, cell 51 pos 35): `deltaX > 0` on the leaf box. -/
theorem dxp_8212 (x : Fin 6 → ℝ)
    (hx : (CT755Cell51.leafB ⟨35, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell51.leafLo ⟨35, by decide⟩ i)
      (CT755Cell51.leafHi ⟨35, by decide⟩ i))
    (fun i => halfQ (CT755Cell51.leafLo ⟨35, by decide⟩ i)
      (CT755Cell51.leafHi ⟨35, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8213 (main, cell 51 pos 36): `deltaX > 0` on the leaf box. -/
theorem dxp_8213 (x : Fin 6 → ℝ)
    (hx : (CT755Cell51.leafB ⟨36, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell51.leafLo ⟨36, by decide⟩ i)
      (CT755Cell51.leafHi ⟨36, by decide⟩ i))
    (fun i => halfQ (CT755Cell51.leafLo ⟨36, by decide⟩ i)
      (CT755Cell51.leafHi ⟨36, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8214 (main, cell 51 pos 37): `deltaX > 0` on the leaf box. -/
theorem dxp_8214 (x : Fin 6 → ℝ)
    (hx : (CT755Cell51.leafB ⟨37, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell51.leafLo ⟨37, by decide⟩ i)
      (CT755Cell51.leafHi ⟨37, by decide⟩ i))
    (fun i => halfQ (CT755Cell51.leafLo ⟨37, by decide⟩ i)
      (CT755Cell51.leafHi ⟨37, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8215 (main, cell 51 pos 38): `deltaX > 0` on the leaf box. -/
theorem dxp_8215 (x : Fin 6 → ℝ)
    (hx : (CT755Cell51.leafB ⟨38, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell51.leafLo ⟨38, by decide⟩ i)
      (CT755Cell51.leafHi ⟨38, by decide⟩ i))
    (fun i => halfQ (CT755Cell51.leafLo ⟨38, by decide⟩ i)
      (CT755Cell51.leafHi ⟨38, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8216 (main, cell 51 pos 39): `deltaX > 0` on the leaf box. -/
theorem dxp_8216 (x : Fin 6 → ℝ)
    (hx : (CT755Cell51.leafB ⟨39, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell51.leafLo ⟨39, by decide⟩ i)
      (CT755Cell51.leafHi ⟨39, by decide⟩ i))
    (fun i => halfQ (CT755Cell51.leafLo ⟨39, by decide⟩ i)
      (CT755Cell51.leafHi ⟨39, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8217 (main, cell 51 pos 40): `deltaX > 0` on the leaf box. -/
theorem dxp_8217 (x : Fin 6 → ℝ)
    (hx : (CT755Cell51.leafB ⟨40, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell51.leafLo ⟨40, by decide⟩ i)
      (CT755Cell51.leafHi ⟨40, by decide⟩ i))
    (fun i => halfQ (CT755Cell51.leafLo ⟨40, by decide⟩ i)
      (CT755Cell51.leafHi ⟨40, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8218 (main, cell 51 pos 41): `deltaX > 0` on the leaf box. -/
theorem dxp_8218 (x : Fin 6 → ℝ)
    (hx : (CT755Cell51.leafB ⟨41, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell51.leafLo ⟨41, by decide⟩ i)
      (CT755Cell51.leafHi ⟨41, by decide⟩ i))
    (fun i => halfQ (CT755Cell51.leafLo ⟨41, by decide⟩ i)
      (CT755Cell51.leafHi ⟨41, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8219 (main, cell 51 pos 42): `deltaX > 0` on the leaf box. -/
theorem dxp_8219 (x : Fin 6 → ℝ)
    (hx : (CT755Cell51.leafB ⟨42, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell51.leafLo ⟨42, by decide⟩ i)
      (CT755Cell51.leafHi ⟨42, by decide⟩ i))
    (fun i => halfQ (CT755Cell51.leafLo ⟨42, by decide⟩ i)
      (CT755Cell51.leafHi ⟨42, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8220 (main, cell 51 pos 43): `deltaX > 0` on the leaf box. -/
theorem dxp_8220 (x : Fin 6 → ℝ)
    (hx : (CT755Cell51.leafB ⟨43, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell51.leafLo ⟨43, by decide⟩ i)
      (CT755Cell51.leafHi ⟨43, by decide⟩ i))
    (fun i => halfQ (CT755Cell51.leafLo ⟨43, by decide⟩ i)
      (CT755Cell51.leafHi ⟨43, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8221 (main, cell 51 pos 44): `deltaX > 0` on the leaf box. -/
theorem dxp_8221 (x : Fin 6 → ℝ)
    (hx : (CT755Cell51.leafB ⟨44, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell51.leafLo ⟨44, by decide⟩ i)
      (CT755Cell51.leafHi ⟨44, by decide⟩ i))
    (fun i => halfQ (CT755Cell51.leafLo ⟨44, by decide⟩ i)
      (CT755Cell51.leafHi ⟨44, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8222 (main, cell 51 pos 45): `deltaX > 0` on the leaf box. -/
theorem dxp_8222 (x : Fin 6 → ℝ)
    (hx : (CT755Cell51.leafB ⟨45, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell51.leafLo ⟨45, by decide⟩ i)
      (CT755Cell51.leafHi ⟨45, by decide⟩ i))
    (fun i => halfQ (CT755Cell51.leafLo ⟨45, by decide⟩ i)
      (CT755Cell51.leafHi ⟨45, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8223 (main, cell 51 pos 46): `deltaX > 0` on the leaf box. -/
theorem dxp_8223 (x : Fin 6 → ℝ)
    (hx : (CT755Cell51.leafB ⟨46, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell51.leafLo ⟨46, by decide⟩ i)
      (CT755Cell51.leafHi ⟨46, by decide⟩ i))
    (fun i => halfQ (CT755Cell51.leafLo ⟨46, by decide⟩ i)
      (CT755Cell51.leafHi ⟨46, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8224 (main, cell 51 pos 47): `deltaX > 0` on the leaf box. -/
theorem dxp_8224 (x : Fin 6 → ℝ)
    (hx : (CT755Cell51.leafB ⟨47, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell51.leafLo ⟨47, by decide⟩ i)
      (CT755Cell51.leafHi ⟨47, by decide⟩ i))
    (fun i => halfQ (CT755Cell51.leafLo ⟨47, by decide⟩ i)
      (CT755Cell51.leafHi ⟨47, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8225 (main, cell 51 pos 48): `deltaX > 0` on the leaf box. -/
theorem dxp_8225 (x : Fin 6 → ℝ)
    (hx : (CT755Cell51.leafB ⟨48, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell51.leafLo ⟨48, by decide⟩ i)
      (CT755Cell51.leafHi ⟨48, by decide⟩ i))
    (fun i => halfQ (CT755Cell51.leafLo ⟨48, by decide⟩ i)
      (CT755Cell51.leafHi ⟨48, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8226 (main, cell 51 pos 49): `deltaX > 0` on the leaf box. -/
theorem dxp_8226 (x : Fin 6 → ℝ)
    (hx : (CT755Cell51.leafB ⟨49, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell51.leafLo ⟨49, by decide⟩ i)
      (CT755Cell51.leafHi ⟨49, by decide⟩ i))
    (fun i => halfQ (CT755Cell51.leafLo ⟨49, by decide⟩ i)
      (CT755Cell51.leafHi ⟨49, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8227 (main, cell 51 pos 50): `deltaX > 0` on the leaf box. -/
theorem dxp_8227 (x : Fin 6 → ℝ)
    (hx : (CT755Cell51.leafB ⟨50, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell51.leafLo ⟨50, by decide⟩ i)
      (CT755Cell51.leafHi ⟨50, by decide⟩ i))
    (fun i => halfQ (CT755Cell51.leafLo ⟨50, by decide⟩ i)
      (CT755Cell51.leafHi ⟨50, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8228 (main, cell 51 pos 51): `deltaX > 0` on the leaf box. -/
theorem dxp_8228 (x : Fin 6 → ℝ)
    (hx : (CT755Cell51.leafB ⟨51, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell51.leafLo ⟨51, by decide⟩ i)
      (CT755Cell51.leafHi ⟨51, by decide⟩ i))
    (fun i => halfQ (CT755Cell51.leafLo ⟨51, by decide⟩ i)
      (CT755Cell51.leafHi ⟨51, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8229 (main, cell 51 pos 52): `deltaX > 0` on the leaf box. -/
theorem dxp_8229 (x : Fin 6 → ℝ)
    (hx : (CT755Cell51.leafB ⟨52, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell51.leafLo ⟨52, by decide⟩ i)
      (CT755Cell51.leafHi ⟨52, by decide⟩ i))
    (fun i => halfQ (CT755Cell51.leafLo ⟨52, by decide⟩ i)
      (CT755Cell51.leafHi ⟨52, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8230 (main, cell 51 pos 53): `deltaX > 0` on the leaf box. -/
theorem dxp_8230 (x : Fin 6 → ℝ)
    (hx : (CT755Cell51.leafB ⟨53, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell51.leafLo ⟨53, by decide⟩ i)
      (CT755Cell51.leafHi ⟨53, by decide⟩ i))
    (fun i => halfQ (CT755Cell51.leafLo ⟨53, by decide⟩ i)
      (CT755Cell51.leafHi ⟨53, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8231 (main, cell 51 pos 54): `deltaX > 0` on the leaf box. -/
theorem dxp_8231 (x : Fin 6 → ℝ)
    (hx : (CT755Cell51.leafB ⟨54, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell51.leafLo ⟨54, by decide⟩ i)
      (CT755Cell51.leafHi ⟨54, by decide⟩ i))
    (fun i => halfQ (CT755Cell51.leafLo ⟨54, by decide⟩ i)
      (CT755Cell51.leafHi ⟨54, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8232 (main, cell 51 pos 55): `deltaX > 0` on the leaf box. -/
theorem dxp_8232 (x : Fin 6 → ℝ)
    (hx : (CT755Cell51.leafB ⟨55, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell51.leafLo ⟨55, by decide⟩ i)
      (CT755Cell51.leafHi ⟨55, by decide⟩ i))
    (fun i => halfQ (CT755Cell51.leafLo ⟨55, by decide⟩ i)
      (CT755Cell51.leafHi ⟨55, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8233 (main, cell 51 pos 56): `deltaX > 0` on the leaf box. -/
theorem dxp_8233 (x : Fin 6 → ℝ)
    (hx : (CT755Cell51.leafB ⟨56, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell51.leafLo ⟨56, by decide⟩ i)
      (CT755Cell51.leafHi ⟨56, by decide⟩ i))
    (fun i => halfQ (CT755Cell51.leafLo ⟨56, by decide⟩ i)
      (CT755Cell51.leafHi ⟨56, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8234 (main, cell 51 pos 57): `deltaX > 0` on the leaf box. -/
theorem dxp_8234 (x : Fin 6 → ℝ)
    (hx : (CT755Cell51.leafB ⟨57, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell51.leafLo ⟨57, by decide⟩ i)
      (CT755Cell51.leafHi ⟨57, by decide⟩ i))
    (fun i => halfQ (CT755Cell51.leafLo ⟨57, by decide⟩ i)
      (CT755Cell51.leafHi ⟨57, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8235 (main, cell 51 pos 58): `deltaX > 0` on the leaf box. -/
theorem dxp_8235 (x : Fin 6 → ℝ)
    (hx : (CT755Cell51.leafB ⟨58, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell51.leafLo ⟨58, by decide⟩ i)
      (CT755Cell51.leafHi ⟨58, by decide⟩ i))
    (fun i => halfQ (CT755Cell51.leafLo ⟨58, by decide⟩ i)
      (CT755Cell51.leafHi ⟨58, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8236 (main, cell 51 pos 59): `deltaX > 0` on the leaf box. -/
theorem dxp_8236 (x : Fin 6 → ℝ)
    (hx : (CT755Cell51.leafB ⟨59, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell51.leafLo ⟨59, by decide⟩ i)
      (CT755Cell51.leafHi ⟨59, by decide⟩ i))
    (fun i => halfQ (CT755Cell51.leafLo ⟨59, by decide⟩ i)
      (CT755Cell51.leafHi ⟨59, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- The cell leaves as one dispatch. -/
theorem all_leaves (j : Fin 60) : ∀ x : Fin 6 → ℝ,
    (CT755Cell51.leafB j).mem x → SB755.P x := by
  intro x hx
  fin_cases j
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell51.leafLo ⟨0, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨0, by decide⟩ i)
        (hx i).1)
      (dxp_8177 x hx)
      (P2LmainB183.L8177.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell51.leafLo ⟨1, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨1, by decide⟩ i)
        (hx i).1)
      (dxp_8178 x hx)
      (P2LmainB183.L8178.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell51.leafLo ⟨2, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨2, by decide⟩ i)
        (hx i).1)
      (dxp_8179 x hx)
      (P2LmainB183.L8179.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell51.leafLo ⟨3, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨3, by decide⟩ i)
        (hx i).1)
      (dxp_8180 x hx)
      (P2LmainB183.L8180.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell51.leafLo ⟨4, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨4, by decide⟩ i)
        (hx i).1)
      (dxp_8181 x hx)
      (P2LmainB183.L8181.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell51.leafLo ⟨5, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨5, by decide⟩ i)
        (hx i).1)
      (dxp_8182 x hx)
      (P2LmainB183.L8182.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell51.leafLo ⟨6, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨6, by decide⟩ i)
        (hx i).1)
      (dxp_8183 x hx)
      (P2LmainB184.L8183.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell51.leafLo ⟨7, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨7, by decide⟩ i)
        (hx i).1)
      (dxp_8184 x hx)
      (P2LmainB184.L8184.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell51.leafLo ⟨8, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨8, by decide⟩ i)
        (hx i).1)
      (dxp_8185 x hx)
      (P2LmainB184.L8185.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell51.leafLo ⟨9, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨9, by decide⟩ i)
        (hx i).1)
      (dxp_8186 x hx)
      (P2LmainB184.L8186.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell51.leafLo ⟨10, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨10, by decide⟩ i)
        (hx i).1)
      (dxp_8187 x hx)
      (P2LmainB184.L8187.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell51.leafLo ⟨11, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨11, by decide⟩ i)
        (hx i).1)
      (dxp_8188 x hx)
      (P2LmainB184.L8188.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell51.leafLo ⟨12, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨12, by decide⟩ i)
        (hx i).1)
      (dxp_8189 x hx)
      (P2LmainB184.L8189.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell51.leafLo ⟨13, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨13, by decide⟩ i)
        (hx i).1)
      (dxp_8190 x hx)
      (P2LmainB184.L8190.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell51.leafLo ⟨14, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨14, by decide⟩ i)
        (hx i).1)
      (dxp_8191 x hx)
      (P2LmainB184.L8191.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell51.leafLo ⟨15, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨15, by decide⟩ i)
        (hx i).1)
      (dxp_8192 x hx)
      (P2LmainB184.L8192.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell51.leafLo ⟨16, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨16, by decide⟩ i)
        (hx i).1)
      (dxp_8193 x hx)
      (P2LmainB184.L8193.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell51.leafLo ⟨17, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨17, by decide⟩ i)
        (hx i).1)
      (dxp_8194 x hx)
      (P2LmainB184.L8194.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell51.leafLo ⟨18, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨18, by decide⟩ i)
        (hx i).1)
      (dxp_8195 x hx)
      (P2LmainB184.L8195.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell51.leafLo ⟨19, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨19, by decide⟩ i)
        (hx i).1)
      (dxp_8196 x hx)
      (P2LmainB184.L8196.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell51.leafLo ⟨20, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨20, by decide⟩ i)
        (hx i).1)
      (dxp_8197 x hx)
      (P2LmainB184.L8197.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell51.leafLo ⟨21, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨21, by decide⟩ i)
        (hx i).1)
      (dxp_8198 x hx)
      (P2LmainB184.L8198.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell51.leafLo ⟨22, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨22, by decide⟩ i)
        (hx i).1)
      (dxp_8199 x hx)
      (P2LmainB184.L8199.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell51.leafLo ⟨23, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨23, by decide⟩ i)
        (hx i).1)
      (dxp_8200 x hx)
      (P2LmainB184.L8200.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell51.leafLo ⟨24, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨24, by decide⟩ i)
        (hx i).1)
      (dxp_8201 x hx)
      (P2LmainB184.L8201.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell51.leafLo ⟨25, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨25, by decide⟩ i)
        (hx i).1)
      (dxp_8202 x hx)
      (P2LmainB184.L8202.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell51.leafLo ⟨26, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨26, by decide⟩ i)
        (hx i).1)
      (dxp_8203 x hx)
      (P2LmainB184.L8203.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell51.leafLo ⟨27, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨27, by decide⟩ i)
        (hx i).1)
      (dxp_8204 x hx)
      (P2LmainB184.L8204.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell51.leafLo ⟨28, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨28, by decide⟩ i)
        (hx i).1)
      (dxp_8205 x hx)
      (P2LmainB184.L8205.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell51.leafLo ⟨29, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨29, by decide⟩ i)
        (hx i).1)
      (dxp_8206 x hx)
      (P2LmainB184.L8206.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell51.leafLo ⟨30, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨30, by decide⟩ i)
        (hx i).1)
      (dxp_8207 x hx)
      (P2LmainB184.L8207.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell51.leafLo ⟨31, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨31, by decide⟩ i)
        (hx i).1)
      (dxp_8208 x hx)
      (P2LmainB185.L8208.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell51.leafLo ⟨32, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨32, by decide⟩ i)
        (hx i).1)
      (dxp_8209 x hx)
      (P2LmainB185.L8209.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell51.leafLo ⟨33, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨33, by decide⟩ i)
        (hx i).1)
      (dxp_8210 x hx)
      (P2LmainB185.L8210.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell51.leafLo ⟨34, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨34, by decide⟩ i)
        (hx i).1)
      (dxp_8211 x hx)
      (P2LmainB185.L8211.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell51.leafLo ⟨35, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨35, by decide⟩ i)
        (hx i).1)
      (dxp_8212 x hx)
      (P2LmainB185.L8212.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell51.leafLo ⟨36, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨36, by decide⟩ i)
        (hx i).1)
      (dxp_8213 x hx)
      (P2LmainB185.L8213.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell51.leafLo ⟨37, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨37, by decide⟩ i)
        (hx i).1)
      (dxp_8214 x hx)
      (P2LmainB185.L8214.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell51.leafLo ⟨38, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨38, by decide⟩ i)
        (hx i).1)
      (dxp_8215 x hx)
      (P2LmainB185.L8215.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell51.leafLo ⟨39, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨39, by decide⟩ i)
        (hx i).1)
      (dxp_8216 x hx)
      (P2LmainB185.L8216.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell51.leafLo ⟨40, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨40, by decide⟩ i)
        (hx i).1)
      (dxp_8217 x hx)
      (P2LmainB185.L8217.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell51.leafLo ⟨41, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨41, by decide⟩ i)
        (hx i).1)
      (dxp_8218 x hx)
      (P2LmainB185.L8218.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell51.leafLo ⟨42, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨42, by decide⟩ i)
        (hx i).1)
      (dxp_8219 x hx)
      (P2LmainB185.L8219.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell51.leafLo ⟨43, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨43, by decide⟩ i)
        (hx i).1)
      (dxp_8220 x hx)
      (P2LmainB185.L8220.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell51.leafLo ⟨44, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨44, by decide⟩ i)
        (hx i).1)
      (dxp_8221 x hx)
      (P2LmainB185.L8221.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell51.leafLo ⟨45, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨45, by decide⟩ i)
        (hx i).1)
      (dxp_8222 x hx)
      (P2LmainB185.L8222.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell51.leafLo ⟨46, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨46, by decide⟩ i)
        (hx i).1)
      (dxp_8223 x hx)
      (P2LmainB185.L8223.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell51.leafLo ⟨47, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨47, by decide⟩ i)
        (hx i).1)
      (dxp_8224 x hx)
      (P2LmainB185.L8224.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell51.leafLo ⟨48, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨48, by decide⟩ i)
        (hx i).1)
      (dxp_8225 x hx)
      (P2LmainB185.L8225.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell51.leafLo ⟨49, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨49, by decide⟩ i)
        (hx i).1)
      (dxp_8226 x hx)
      (P2LmainB185.L8226.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell51.leafLo ⟨50, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨50, by decide⟩ i)
        (hx i).1)
      (dxp_8227 x hx)
      (P2LmainB185.L8227.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell51.leafLo ⟨51, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨51, by decide⟩ i)
        (hx i).1)
      (dxp_8228 x hx)
      (P2LmainB185.L8228.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell51.leafLo ⟨52, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨52, by decide⟩ i)
        (hx i).1)
      (dxp_8229 x hx)
      (P2LmainB185.L8229.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell51.leafLo ⟨53, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨53, by decide⟩ i)
        (hx i).1)
      (dxp_8230 x hx)
      (P2LmainB185.L8230.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell51.leafLo ⟨54, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨54, by decide⟩ i)
        (hx i).1)
      (dxp_8231 x hx)
      (P2LmainB185.L8231.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell51.leafLo ⟨55, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨55, by decide⟩ i)
        (hx i).1)
      (dxp_8232 x hx)
      (P2LmainB185.L8232.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell51.leafLo ⟨56, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨56, by decide⟩ i)
        (hx i).1)
      (dxp_8233 x hx)
      (P2LmainB186.L8233.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell51.leafLo ⟨57, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨57, by decide⟩ i)
        (hx i).1)
      (dxp_8234 x hx)
      (P2LmainB186.L8234.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell51.leafLo ⟨58, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨58, by decide⟩ i)
        (hx i).1)
      (dxp_8235 x hx)
      (P2LmainB186.L8235.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell51.leafLo ⟨59, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨59, by decide⟩ i)
        (hx i).1)
      (dxp_8236 x hx)
      (P2LmainB186.L8236.target_pos x hx)

/-- **Cell cover**: the whole cell box satisfies the cover predicate. -/
theorem cell_cover (x : Fin 6 → ℝ) (hx : (SB755.cellBox 51).mem x) :
    SB755.P x :=
  CT755Cell51.coverTree_covers (fun j => all_leaves j) x hx

end

#print axioms cell_cover

end RT755Cell51
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
