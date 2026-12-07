/-
P2RT42 — lane `t11-222-land-w1` (2026-12-06).

Cell 42: 194 leaves (main:118, c234:1, c126:3, c135:51, s45:21).
Per-leaf disjunct dispatch + the cell cover through `CT755Cell42.coverTree`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.DeltaXTaylor
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Disj
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc126B7
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc135B12
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc234B2
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB157
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB158
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB159
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB160
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB161
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB162
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Ls45B3

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot755
namespace RT755Cell42

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero toQ_lt toQ_dZero)

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section

/-- Every cell leaf box has a strictly positive lower corner. -/
theorem leafLo_pos (j : Fin 194) (i : Fin 6) :
    (0 : ℚ) < ((CT755Cell42.leafLo j i).toQ) := by
  have h : (dZero.lt (CT755Cell42.leafLo j i)) = true := by
    revert j i
    decide +kernel
  have h2 := (toQ_lt dZero (CT755Cell42.leafLo j i)).mp h
  rwa [toQ_dZero] at h2

/-- Leaf 7286 (main, cell 42 pos 2): `deltaX > 0` on the leaf box. -/
theorem dxp_7286 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨2, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨2, by decide⟩ i)
      (CT755Cell42.leafHi ⟨2, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨2, by decide⟩ i)
      (CT755Cell42.leafHi ⟨2, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7287 (main, cell 42 pos 3): `deltaX > 0` on the leaf box. -/
theorem dxp_7287 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨3, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨3, by decide⟩ i)
      (CT755Cell42.leafHi ⟨3, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨3, by decide⟩ i)
      (CT755Cell42.leafHi ⟨3, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7291 (main, cell 42 pos 7): `deltaX > 0` on the leaf box. -/
theorem dxp_7291 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨7, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨7, by decide⟩ i)
      (CT755Cell42.leafHi ⟨7, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨7, by decide⟩ i)
      (CT755Cell42.leafHi ⟨7, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7292 (main, cell 42 pos 8): `deltaX > 0` on the leaf box. -/
theorem dxp_7292 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨8, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨8, by decide⟩ i)
      (CT755Cell42.leafHi ⟨8, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨8, by decide⟩ i)
      (CT755Cell42.leafHi ⟨8, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7294 (main, cell 42 pos 10): `deltaX > 0` on the leaf box. -/
theorem dxp_7294 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨10, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨10, by decide⟩ i)
      (CT755Cell42.leafHi ⟨10, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨10, by decide⟩ i)
      (CT755Cell42.leafHi ⟨10, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7295 (main, cell 42 pos 11): `deltaX > 0` on the leaf box. -/
theorem dxp_7295 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨11, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨11, by decide⟩ i)
      (CT755Cell42.leafHi ⟨11, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨11, by decide⟩ i)
      (CT755Cell42.leafHi ⟨11, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7299 (main, cell 42 pos 15): `deltaX > 0` on the leaf box. -/
theorem dxp_7299 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨15, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨15, by decide⟩ i)
      (CT755Cell42.leafHi ⟨15, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨15, by decide⟩ i)
      (CT755Cell42.leafHi ⟨15, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7302 (main, cell 42 pos 18): `deltaX > 0` on the leaf box. -/
theorem dxp_7302 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨18, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨18, by decide⟩ i)
      (CT755Cell42.leafHi ⟨18, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨18, by decide⟩ i)
      (CT755Cell42.leafHi ⟨18, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7305 (main, cell 42 pos 21): `deltaX > 0` on the leaf box. -/
theorem dxp_7305 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨21, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨21, by decide⟩ i)
      (CT755Cell42.leafHi ⟨21, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨21, by decide⟩ i)
      (CT755Cell42.leafHi ⟨21, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7306 (main, cell 42 pos 22): `deltaX > 0` on the leaf box. -/
theorem dxp_7306 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨22, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨22, by decide⟩ i)
      (CT755Cell42.leafHi ⟨22, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨22, by decide⟩ i)
      (CT755Cell42.leafHi ⟨22, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7308 (main, cell 42 pos 24): `deltaX > 0` on the leaf box. -/
theorem dxp_7308 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨24, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨24, by decide⟩ i)
      (CT755Cell42.leafHi ⟨24, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨24, by decide⟩ i)
      (CT755Cell42.leafHi ⟨24, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7309 (main, cell 42 pos 25): `deltaX > 0` on the leaf box. -/
theorem dxp_7309 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨25, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨25, by decide⟩ i)
      (CT755Cell42.leafHi ⟨25, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨25, by decide⟩ i)
      (CT755Cell42.leafHi ⟨25, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7311 (main, cell 42 pos 27): `deltaX > 0` on the leaf box. -/
theorem dxp_7311 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨27, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨27, by decide⟩ i)
      (CT755Cell42.leafHi ⟨27, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨27, by decide⟩ i)
      (CT755Cell42.leafHi ⟨27, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7313 (main, cell 42 pos 29): `deltaX > 0` on the leaf box. -/
theorem dxp_7313 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨29, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨29, by decide⟩ i)
      (CT755Cell42.leafHi ⟨29, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨29, by decide⟩ i)
      (CT755Cell42.leafHi ⟨29, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7315 (main, cell 42 pos 31): `deltaX > 0` on the leaf box. -/
theorem dxp_7315 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨31, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨31, by decide⟩ i)
      (CT755Cell42.leafHi ⟨31, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨31, by decide⟩ i)
      (CT755Cell42.leafHi ⟨31, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7317 (main, cell 42 pos 33): `deltaX > 0` on the leaf box. -/
theorem dxp_7317 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨33, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨33, by decide⟩ i)
      (CT755Cell42.leafHi ⟨33, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨33, by decide⟩ i)
      (CT755Cell42.leafHi ⟨33, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7318 (main, cell 42 pos 34): `deltaX > 0` on the leaf box. -/
theorem dxp_7318 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨34, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨34, by decide⟩ i)
      (CT755Cell42.leafHi ⟨34, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨34, by decide⟩ i)
      (CT755Cell42.leafHi ⟨34, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7320 (main, cell 42 pos 36): `deltaX > 0` on the leaf box. -/
theorem dxp_7320 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨36, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨36, by decide⟩ i)
      (CT755Cell42.leafHi ⟨36, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨36, by decide⟩ i)
      (CT755Cell42.leafHi ⟨36, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7321 (main, cell 42 pos 37): `deltaX > 0` on the leaf box. -/
theorem dxp_7321 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨37, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨37, by decide⟩ i)
      (CT755Cell42.leafHi ⟨37, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨37, by decide⟩ i)
      (CT755Cell42.leafHi ⟨37, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7324 (main, cell 42 pos 40): `deltaX > 0` on the leaf box. -/
theorem dxp_7324 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨40, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨40, by decide⟩ i)
      (CT755Cell42.leafHi ⟨40, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨40, by decide⟩ i)
      (CT755Cell42.leafHi ⟨40, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7325 (main, cell 42 pos 41): `deltaX > 0` on the leaf box. -/
theorem dxp_7325 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨41, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨41, by decide⟩ i)
      (CT755Cell42.leafHi ⟨41, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨41, by decide⟩ i)
      (CT755Cell42.leafHi ⟨41, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7328 (main, cell 42 pos 44): `deltaX > 0` on the leaf box. -/
theorem dxp_7328 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨44, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨44, by decide⟩ i)
      (CT755Cell42.leafHi ⟨44, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨44, by decide⟩ i)
      (CT755Cell42.leafHi ⟨44, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7329 (main, cell 42 pos 45): `deltaX > 0` on the leaf box. -/
theorem dxp_7329 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨45, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨45, by decide⟩ i)
      (CT755Cell42.leafHi ⟨45, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨45, by decide⟩ i)
      (CT755Cell42.leafHi ⟨45, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7331 (main, cell 42 pos 47): `deltaX > 0` on the leaf box. -/
theorem dxp_7331 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨47, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨47, by decide⟩ i)
      (CT755Cell42.leafHi ⟨47, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨47, by decide⟩ i)
      (CT755Cell42.leafHi ⟨47, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7332 (main, cell 42 pos 48): `deltaX > 0` on the leaf box. -/
theorem dxp_7332 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨48, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨48, by decide⟩ i)
      (CT755Cell42.leafHi ⟨48, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨48, by decide⟩ i)
      (CT755Cell42.leafHi ⟨48, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7333 (main, cell 42 pos 49): `deltaX > 0` on the leaf box. -/
theorem dxp_7333 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨49, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨49, by decide⟩ i)
      (CT755Cell42.leafHi ⟨49, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨49, by decide⟩ i)
      (CT755Cell42.leafHi ⟨49, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7334 (main, cell 42 pos 50): `deltaX > 0` on the leaf box. -/
theorem dxp_7334 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨50, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨50, by decide⟩ i)
      (CT755Cell42.leafHi ⟨50, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨50, by decide⟩ i)
      (CT755Cell42.leafHi ⟨50, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7335 (main, cell 42 pos 51): `deltaX > 0` on the leaf box. -/
theorem dxp_7335 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨51, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨51, by decide⟩ i)
      (CT755Cell42.leafHi ⟨51, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨51, by decide⟩ i)
      (CT755Cell42.leafHi ⟨51, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7336 (main, cell 42 pos 52): `deltaX > 0` on the leaf box. -/
theorem dxp_7336 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨52, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨52, by decide⟩ i)
      (CT755Cell42.leafHi ⟨52, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨52, by decide⟩ i)
      (CT755Cell42.leafHi ⟨52, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7338 (main, cell 42 pos 54): `deltaX > 0` on the leaf box. -/
theorem dxp_7338 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨54, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨54, by decide⟩ i)
      (CT755Cell42.leafHi ⟨54, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨54, by decide⟩ i)
      (CT755Cell42.leafHi ⟨54, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7339 (main, cell 42 pos 55): `deltaX > 0` on the leaf box. -/
theorem dxp_7339 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨55, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨55, by decide⟩ i)
      (CT755Cell42.leafHi ⟨55, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨55, by decide⟩ i)
      (CT755Cell42.leafHi ⟨55, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7340 (main, cell 42 pos 56): `deltaX > 0` on the leaf box. -/
theorem dxp_7340 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨56, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨56, by decide⟩ i)
      (CT755Cell42.leafHi ⟨56, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨56, by decide⟩ i)
      (CT755Cell42.leafHi ⟨56, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7341 (main, cell 42 pos 57): `deltaX > 0` on the leaf box. -/
theorem dxp_7341 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨57, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨57, by decide⟩ i)
      (CT755Cell42.leafHi ⟨57, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨57, by decide⟩ i)
      (CT755Cell42.leafHi ⟨57, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7343 (main, cell 42 pos 59): `deltaX > 0` on the leaf box. -/
theorem dxp_7343 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨59, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨59, by decide⟩ i)
      (CT755Cell42.leafHi ⟨59, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨59, by decide⟩ i)
      (CT755Cell42.leafHi ⟨59, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7344 (main, cell 42 pos 60): `deltaX > 0` on the leaf box. -/
theorem dxp_7344 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨60, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨60, by decide⟩ i)
      (CT755Cell42.leafHi ⟨60, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨60, by decide⟩ i)
      (CT755Cell42.leafHi ⟨60, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7345 (main, cell 42 pos 61): `deltaX > 0` on the leaf box. -/
theorem dxp_7345 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨61, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨61, by decide⟩ i)
      (CT755Cell42.leafHi ⟨61, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨61, by decide⟩ i)
      (CT755Cell42.leafHi ⟨61, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7346 (main, cell 42 pos 62): `deltaX > 0` on the leaf box. -/
theorem dxp_7346 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨62, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨62, by decide⟩ i)
      (CT755Cell42.leafHi ⟨62, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨62, by decide⟩ i)
      (CT755Cell42.leafHi ⟨62, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7347 (main, cell 42 pos 63): `deltaX > 0` on the leaf box. -/
theorem dxp_7347 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨63, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨63, by decide⟩ i)
      (CT755Cell42.leafHi ⟨63, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨63, by decide⟩ i)
      (CT755Cell42.leafHi ⟨63, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7349 (main, cell 42 pos 65): `deltaX > 0` on the leaf box. -/
theorem dxp_7349 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨65, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨65, by decide⟩ i)
      (CT755Cell42.leafHi ⟨65, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨65, by decide⟩ i)
      (CT755Cell42.leafHi ⟨65, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7350 (main, cell 42 pos 66): `deltaX > 0` on the leaf box. -/
theorem dxp_7350 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨66, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨66, by decide⟩ i)
      (CT755Cell42.leafHi ⟨66, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨66, by decide⟩ i)
      (CT755Cell42.leafHi ⟨66, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7352 (main, cell 42 pos 68): `deltaX > 0` on the leaf box. -/
theorem dxp_7352 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨68, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨68, by decide⟩ i)
      (CT755Cell42.leafHi ⟨68, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨68, by decide⟩ i)
      (CT755Cell42.leafHi ⟨68, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7354 (main, cell 42 pos 70): `deltaX > 0` on the leaf box. -/
theorem dxp_7354 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨70, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨70, by decide⟩ i)
      (CT755Cell42.leafHi ⟨70, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨70, by decide⟩ i)
      (CT755Cell42.leafHi ⟨70, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7357 (main, cell 42 pos 73): `deltaX > 0` on the leaf box. -/
theorem dxp_7357 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨73, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨73, by decide⟩ i)
      (CT755Cell42.leafHi ⟨73, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨73, by decide⟩ i)
      (CT755Cell42.leafHi ⟨73, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7359 (main, cell 42 pos 75): `deltaX > 0` on the leaf box. -/
theorem dxp_7359 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨75, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨75, by decide⟩ i)
      (CT755Cell42.leafHi ⟨75, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨75, by decide⟩ i)
      (CT755Cell42.leafHi ⟨75, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7361 (main, cell 42 pos 77): `deltaX > 0` on the leaf box. -/
theorem dxp_7361 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨77, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨77, by decide⟩ i)
      (CT755Cell42.leafHi ⟨77, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨77, by decide⟩ i)
      (CT755Cell42.leafHi ⟨77, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7362 (main, cell 42 pos 78): `deltaX > 0` on the leaf box. -/
theorem dxp_7362 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨78, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨78, by decide⟩ i)
      (CT755Cell42.leafHi ⟨78, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨78, by decide⟩ i)
      (CT755Cell42.leafHi ⟨78, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7363 (main, cell 42 pos 79): `deltaX > 0` on the leaf box. -/
theorem dxp_7363 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨79, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨79, by decide⟩ i)
      (CT755Cell42.leafHi ⟨79, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨79, by decide⟩ i)
      (CT755Cell42.leafHi ⟨79, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7364 (main, cell 42 pos 80): `deltaX > 0` on the leaf box. -/
theorem dxp_7364 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨80, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨80, by decide⟩ i)
      (CT755Cell42.leafHi ⟨80, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨80, by decide⟩ i)
      (CT755Cell42.leafHi ⟨80, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7365 (main, cell 42 pos 81): `deltaX > 0` on the leaf box. -/
theorem dxp_7365 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨81, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨81, by decide⟩ i)
      (CT755Cell42.leafHi ⟨81, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨81, by decide⟩ i)
      (CT755Cell42.leafHi ⟨81, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7366 (main, cell 42 pos 82): `deltaX > 0` on the leaf box. -/
theorem dxp_7366 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨82, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨82, by decide⟩ i)
      (CT755Cell42.leafHi ⟨82, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨82, by decide⟩ i)
      (CT755Cell42.leafHi ⟨82, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7367 (main, cell 42 pos 83): `deltaX > 0` on the leaf box. -/
theorem dxp_7367 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨83, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨83, by decide⟩ i)
      (CT755Cell42.leafHi ⟨83, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨83, by decide⟩ i)
      (CT755Cell42.leafHi ⟨83, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7368 (main, cell 42 pos 84): `deltaX > 0` on the leaf box. -/
theorem dxp_7368 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨84, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨84, by decide⟩ i)
      (CT755Cell42.leafHi ⟨84, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨84, by decide⟩ i)
      (CT755Cell42.leafHi ⟨84, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7369 (main, cell 42 pos 85): `deltaX > 0` on the leaf box. -/
theorem dxp_7369 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨85, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨85, by decide⟩ i)
      (CT755Cell42.leafHi ⟨85, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨85, by decide⟩ i)
      (CT755Cell42.leafHi ⟨85, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7370 (main, cell 42 pos 86): `deltaX > 0` on the leaf box. -/
theorem dxp_7370 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨86, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨86, by decide⟩ i)
      (CT755Cell42.leafHi ⟨86, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨86, by decide⟩ i)
      (CT755Cell42.leafHi ⟨86, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7371 (main, cell 42 pos 87): `deltaX > 0` on the leaf box. -/
theorem dxp_7371 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨87, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨87, by decide⟩ i)
      (CT755Cell42.leafHi ⟨87, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨87, by decide⟩ i)
      (CT755Cell42.leafHi ⟨87, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7372 (main, cell 42 pos 88): `deltaX > 0` on the leaf box. -/
theorem dxp_7372 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨88, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨88, by decide⟩ i)
      (CT755Cell42.leafHi ⟨88, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨88, by decide⟩ i)
      (CT755Cell42.leafHi ⟨88, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7373 (main, cell 42 pos 89): `deltaX > 0` on the leaf box. -/
theorem dxp_7373 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨89, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨89, by decide⟩ i)
      (CT755Cell42.leafHi ⟨89, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨89, by decide⟩ i)
      (CT755Cell42.leafHi ⟨89, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7374 (main, cell 42 pos 90): `deltaX > 0` on the leaf box. -/
theorem dxp_7374 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨90, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨90, by decide⟩ i)
      (CT755Cell42.leafHi ⟨90, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨90, by decide⟩ i)
      (CT755Cell42.leafHi ⟨90, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7375 (main, cell 42 pos 91): `deltaX > 0` on the leaf box. -/
theorem dxp_7375 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨91, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨91, by decide⟩ i)
      (CT755Cell42.leafHi ⟨91, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨91, by decide⟩ i)
      (CT755Cell42.leafHi ⟨91, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7376 (main, cell 42 pos 92): `deltaX > 0` on the leaf box. -/
theorem dxp_7376 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨92, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨92, by decide⟩ i)
      (CT755Cell42.leafHi ⟨92, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨92, by decide⟩ i)
      (CT755Cell42.leafHi ⟨92, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7377 (main, cell 42 pos 93): `deltaX > 0` on the leaf box. -/
theorem dxp_7377 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨93, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨93, by decide⟩ i)
      (CT755Cell42.leafHi ⟨93, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨93, by decide⟩ i)
      (CT755Cell42.leafHi ⟨93, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7378 (main, cell 42 pos 94): `deltaX > 0` on the leaf box. -/
theorem dxp_7378 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨94, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨94, by decide⟩ i)
      (CT755Cell42.leafHi ⟨94, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨94, by decide⟩ i)
      (CT755Cell42.leafHi ⟨94, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7379 (main, cell 42 pos 95): `deltaX > 0` on the leaf box. -/
theorem dxp_7379 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨95, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨95, by decide⟩ i)
      (CT755Cell42.leafHi ⟨95, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨95, by decide⟩ i)
      (CT755Cell42.leafHi ⟨95, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7380 (main, cell 42 pos 96): `deltaX > 0` on the leaf box. -/
theorem dxp_7380 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨96, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨96, by decide⟩ i)
      (CT755Cell42.leafHi ⟨96, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨96, by decide⟩ i)
      (CT755Cell42.leafHi ⟨96, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7381 (main, cell 42 pos 97): `deltaX > 0` on the leaf box. -/
theorem dxp_7381 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨97, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨97, by decide⟩ i)
      (CT755Cell42.leafHi ⟨97, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨97, by decide⟩ i)
      (CT755Cell42.leafHi ⟨97, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7382 (main, cell 42 pos 98): `deltaX > 0` on the leaf box. -/
theorem dxp_7382 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨98, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨98, by decide⟩ i)
      (CT755Cell42.leafHi ⟨98, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨98, by decide⟩ i)
      (CT755Cell42.leafHi ⟨98, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7383 (main, cell 42 pos 99): `deltaX > 0` on the leaf box. -/
theorem dxp_7383 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨99, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨99, by decide⟩ i)
      (CT755Cell42.leafHi ⟨99, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨99, by decide⟩ i)
      (CT755Cell42.leafHi ⟨99, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7384 (main, cell 42 pos 100): `deltaX > 0` on the leaf box. -/
theorem dxp_7384 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨100, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨100, by decide⟩ i)
      (CT755Cell42.leafHi ⟨100, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨100, by decide⟩ i)
      (CT755Cell42.leafHi ⟨100, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7385 (main, cell 42 pos 101): `deltaX > 0` on the leaf box. -/
theorem dxp_7385 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨101, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨101, by decide⟩ i)
      (CT755Cell42.leafHi ⟨101, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨101, by decide⟩ i)
      (CT755Cell42.leafHi ⟨101, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7386 (main, cell 42 pos 102): `deltaX > 0` on the leaf box. -/
theorem dxp_7386 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨102, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨102, by decide⟩ i)
      (CT755Cell42.leafHi ⟨102, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨102, by decide⟩ i)
      (CT755Cell42.leafHi ⟨102, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7387 (main, cell 42 pos 103): `deltaX > 0` on the leaf box. -/
theorem dxp_7387 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨103, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨103, by decide⟩ i)
      (CT755Cell42.leafHi ⟨103, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨103, by decide⟩ i)
      (CT755Cell42.leafHi ⟨103, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7388 (main, cell 42 pos 104): `deltaX > 0` on the leaf box. -/
theorem dxp_7388 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨104, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨104, by decide⟩ i)
      (CT755Cell42.leafHi ⟨104, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨104, by decide⟩ i)
      (CT755Cell42.leafHi ⟨104, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7389 (main, cell 42 pos 105): `deltaX > 0` on the leaf box. -/
theorem dxp_7389 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨105, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨105, by decide⟩ i)
      (CT755Cell42.leafHi ⟨105, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨105, by decide⟩ i)
      (CT755Cell42.leafHi ⟨105, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7390 (main, cell 42 pos 106): `deltaX > 0` on the leaf box. -/
theorem dxp_7390 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨106, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨106, by decide⟩ i)
      (CT755Cell42.leafHi ⟨106, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨106, by decide⟩ i)
      (CT755Cell42.leafHi ⟨106, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7391 (main, cell 42 pos 107): `deltaX > 0` on the leaf box. -/
theorem dxp_7391 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨107, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨107, by decide⟩ i)
      (CT755Cell42.leafHi ⟨107, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨107, by decide⟩ i)
      (CT755Cell42.leafHi ⟨107, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7392 (main, cell 42 pos 108): `deltaX > 0` on the leaf box. -/
theorem dxp_7392 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨108, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨108, by decide⟩ i)
      (CT755Cell42.leafHi ⟨108, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨108, by decide⟩ i)
      (CT755Cell42.leafHi ⟨108, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7393 (main, cell 42 pos 109): `deltaX > 0` on the leaf box. -/
theorem dxp_7393 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨109, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨109, by decide⟩ i)
      (CT755Cell42.leafHi ⟨109, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨109, by decide⟩ i)
      (CT755Cell42.leafHi ⟨109, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7394 (main, cell 42 pos 110): `deltaX > 0` on the leaf box. -/
theorem dxp_7394 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨110, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨110, by decide⟩ i)
      (CT755Cell42.leafHi ⟨110, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨110, by decide⟩ i)
      (CT755Cell42.leafHi ⟨110, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7395 (main, cell 42 pos 111): `deltaX > 0` on the leaf box. -/
theorem dxp_7395 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨111, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨111, by decide⟩ i)
      (CT755Cell42.leafHi ⟨111, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨111, by decide⟩ i)
      (CT755Cell42.leafHi ⟨111, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7396 (main, cell 42 pos 112): `deltaX > 0` on the leaf box. -/
theorem dxp_7396 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨112, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨112, by decide⟩ i)
      (CT755Cell42.leafHi ⟨112, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨112, by decide⟩ i)
      (CT755Cell42.leafHi ⟨112, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7397 (main, cell 42 pos 113): `deltaX > 0` on the leaf box. -/
theorem dxp_7397 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨113, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨113, by decide⟩ i)
      (CT755Cell42.leafHi ⟨113, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨113, by decide⟩ i)
      (CT755Cell42.leafHi ⟨113, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7398 (main, cell 42 pos 114): `deltaX > 0` on the leaf box. -/
theorem dxp_7398 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨114, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨114, by decide⟩ i)
      (CT755Cell42.leafHi ⟨114, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨114, by decide⟩ i)
      (CT755Cell42.leafHi ⟨114, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7402 (main, cell 42 pos 118): `deltaX > 0` on the leaf box. -/
theorem dxp_7402 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨118, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨118, by decide⟩ i)
      (CT755Cell42.leafHi ⟨118, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨118, by decide⟩ i)
      (CT755Cell42.leafHi ⟨118, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7406 (main, cell 42 pos 122): `deltaX > 0` on the leaf box. -/
theorem dxp_7406 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨122, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨122, by decide⟩ i)
      (CT755Cell42.leafHi ⟨122, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨122, by decide⟩ i)
      (CT755Cell42.leafHi ⟨122, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7411 (main, cell 42 pos 127): `deltaX > 0` on the leaf box. -/
theorem dxp_7411 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨127, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨127, by decide⟩ i)
      (CT755Cell42.leafHi ⟨127, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨127, by decide⟩ i)
      (CT755Cell42.leafHi ⟨127, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7414 (main, cell 42 pos 130): `deltaX > 0` on the leaf box. -/
theorem dxp_7414 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨130, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨130, by decide⟩ i)
      (CT755Cell42.leafHi ⟨130, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨130, by decide⟩ i)
      (CT755Cell42.leafHi ⟨130, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7416 (main, cell 42 pos 132): `deltaX > 0` on the leaf box. -/
theorem dxp_7416 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨132, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨132, by decide⟩ i)
      (CT755Cell42.leafHi ⟨132, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨132, by decide⟩ i)
      (CT755Cell42.leafHi ⟨132, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7418 (main, cell 42 pos 134): `deltaX > 0` on the leaf box. -/
theorem dxp_7418 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨134, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨134, by decide⟩ i)
      (CT755Cell42.leafHi ⟨134, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨134, by decide⟩ i)
      (CT755Cell42.leafHi ⟨134, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7421 (main, cell 42 pos 137): `deltaX > 0` on the leaf box. -/
theorem dxp_7421 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨137, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨137, by decide⟩ i)
      (CT755Cell42.leafHi ⟨137, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨137, by decide⟩ i)
      (CT755Cell42.leafHi ⟨137, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7424 (main, cell 42 pos 140): `deltaX > 0` on the leaf box. -/
theorem dxp_7424 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨140, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨140, by decide⟩ i)
      (CT755Cell42.leafHi ⟨140, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨140, by decide⟩ i)
      (CT755Cell42.leafHi ⟨140, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7426 (main, cell 42 pos 142): `deltaX > 0` on the leaf box. -/
theorem dxp_7426 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨142, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨142, by decide⟩ i)
      (CT755Cell42.leafHi ⟨142, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨142, by decide⟩ i)
      (CT755Cell42.leafHi ⟨142, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7429 (main, cell 42 pos 145): `deltaX > 0` on the leaf box. -/
theorem dxp_7429 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨145, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨145, by decide⟩ i)
      (CT755Cell42.leafHi ⟨145, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨145, by decide⟩ i)
      (CT755Cell42.leafHi ⟨145, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7431 (main, cell 42 pos 147): `deltaX > 0` on the leaf box. -/
theorem dxp_7431 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨147, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨147, by decide⟩ i)
      (CT755Cell42.leafHi ⟨147, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨147, by decide⟩ i)
      (CT755Cell42.leafHi ⟨147, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7432 (main, cell 42 pos 148): `deltaX > 0` on the leaf box. -/
theorem dxp_7432 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨148, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨148, by decide⟩ i)
      (CT755Cell42.leafHi ⟨148, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨148, by decide⟩ i)
      (CT755Cell42.leafHi ⟨148, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7435 (main, cell 42 pos 151): `deltaX > 0` on the leaf box. -/
theorem dxp_7435 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨151, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨151, by decide⟩ i)
      (CT755Cell42.leafHi ⟨151, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨151, by decide⟩ i)
      (CT755Cell42.leafHi ⟨151, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7437 (main, cell 42 pos 153): `deltaX > 0` on the leaf box. -/
theorem dxp_7437 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨153, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨153, by decide⟩ i)
      (CT755Cell42.leafHi ⟨153, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨153, by decide⟩ i)
      (CT755Cell42.leafHi ⟨153, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7440 (main, cell 42 pos 156): `deltaX > 0` on the leaf box. -/
theorem dxp_7440 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨156, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨156, by decide⟩ i)
      (CT755Cell42.leafHi ⟨156, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨156, by decide⟩ i)
      (CT755Cell42.leafHi ⟨156, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7442 (main, cell 42 pos 158): `deltaX > 0` on the leaf box. -/
theorem dxp_7442 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨158, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨158, by decide⟩ i)
      (CT755Cell42.leafHi ⟨158, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨158, by decide⟩ i)
      (CT755Cell42.leafHi ⟨158, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7445 (main, cell 42 pos 161): `deltaX > 0` on the leaf box. -/
theorem dxp_7445 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨161, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨161, by decide⟩ i)
      (CT755Cell42.leafHi ⟨161, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨161, by decide⟩ i)
      (CT755Cell42.leafHi ⟨161, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7447 (main, cell 42 pos 163): `deltaX > 0` on the leaf box. -/
theorem dxp_7447 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨163, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨163, by decide⟩ i)
      (CT755Cell42.leafHi ⟨163, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨163, by decide⟩ i)
      (CT755Cell42.leafHi ⟨163, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7450 (main, cell 42 pos 166): `deltaX > 0` on the leaf box. -/
theorem dxp_7450 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨166, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨166, by decide⟩ i)
      (CT755Cell42.leafHi ⟨166, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨166, by decide⟩ i)
      (CT755Cell42.leafHi ⟨166, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7452 (main, cell 42 pos 168): `deltaX > 0` on the leaf box. -/
theorem dxp_7452 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨168, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨168, by decide⟩ i)
      (CT755Cell42.leafHi ⟨168, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨168, by decide⟩ i)
      (CT755Cell42.leafHi ⟨168, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7453 (main, cell 42 pos 169): `deltaX > 0` on the leaf box. -/
theorem dxp_7453 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨169, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨169, by decide⟩ i)
      (CT755Cell42.leafHi ⟨169, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨169, by decide⟩ i)
      (CT755Cell42.leafHi ⟨169, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7455 (main, cell 42 pos 171): `deltaX > 0` on the leaf box. -/
theorem dxp_7455 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨171, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨171, by decide⟩ i)
      (CT755Cell42.leafHi ⟨171, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨171, by decide⟩ i)
      (CT755Cell42.leafHi ⟨171, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7456 (main, cell 42 pos 172): `deltaX > 0` on the leaf box. -/
theorem dxp_7456 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨172, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨172, by decide⟩ i)
      (CT755Cell42.leafHi ⟨172, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨172, by decide⟩ i)
      (CT755Cell42.leafHi ⟨172, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7457 (main, cell 42 pos 173): `deltaX > 0` on the leaf box. -/
theorem dxp_7457 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨173, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨173, by decide⟩ i)
      (CT755Cell42.leafHi ⟨173, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨173, by decide⟩ i)
      (CT755Cell42.leafHi ⟨173, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7459 (main, cell 42 pos 175): `deltaX > 0` on the leaf box. -/
theorem dxp_7459 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨175, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨175, by decide⟩ i)
      (CT755Cell42.leafHi ⟨175, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨175, by decide⟩ i)
      (CT755Cell42.leafHi ⟨175, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7460 (main, cell 42 pos 176): `deltaX > 0` on the leaf box. -/
theorem dxp_7460 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨176, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨176, by decide⟩ i)
      (CT755Cell42.leafHi ⟨176, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨176, by decide⟩ i)
      (CT755Cell42.leafHi ⟨176, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7461 (main, cell 42 pos 177): `deltaX > 0` on the leaf box. -/
theorem dxp_7461 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨177, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨177, by decide⟩ i)
      (CT755Cell42.leafHi ⟨177, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨177, by decide⟩ i)
      (CT755Cell42.leafHi ⟨177, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7462 (main, cell 42 pos 178): `deltaX > 0` on the leaf box. -/
theorem dxp_7462 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨178, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨178, by decide⟩ i)
      (CT755Cell42.leafHi ⟨178, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨178, by decide⟩ i)
      (CT755Cell42.leafHi ⟨178, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7464 (main, cell 42 pos 180): `deltaX > 0` on the leaf box. -/
theorem dxp_7464 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨180, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨180, by decide⟩ i)
      (CT755Cell42.leafHi ⟨180, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨180, by decide⟩ i)
      (CT755Cell42.leafHi ⟨180, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7466 (main, cell 42 pos 182): `deltaX > 0` on the leaf box. -/
theorem dxp_7466 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨182, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨182, by decide⟩ i)
      (CT755Cell42.leafHi ⟨182, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨182, by decide⟩ i)
      (CT755Cell42.leafHi ⟨182, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7467 (main, cell 42 pos 183): `deltaX > 0` on the leaf box. -/
theorem dxp_7467 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨183, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨183, by decide⟩ i)
      (CT755Cell42.leafHi ⟨183, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨183, by decide⟩ i)
      (CT755Cell42.leafHi ⟨183, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7469 (main, cell 42 pos 185): `deltaX > 0` on the leaf box. -/
theorem dxp_7469 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨185, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨185, by decide⟩ i)
      (CT755Cell42.leafHi ⟨185, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨185, by decide⟩ i)
      (CT755Cell42.leafHi ⟨185, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7472 (main, cell 42 pos 188): `deltaX > 0` on the leaf box. -/
theorem dxp_7472 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨188, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨188, by decide⟩ i)
      (CT755Cell42.leafHi ⟨188, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨188, by decide⟩ i)
      (CT755Cell42.leafHi ⟨188, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7474 (main, cell 42 pos 190): `deltaX > 0` on the leaf box. -/
theorem dxp_7474 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨190, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨190, by decide⟩ i)
      (CT755Cell42.leafHi ⟨190, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨190, by decide⟩ i)
      (CT755Cell42.leafHi ⟨190, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7476 (main, cell 42 pos 192): `deltaX > 0` on the leaf box. -/
theorem dxp_7476 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨192, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨192, by decide⟩ i)
      (CT755Cell42.leafHi ⟨192, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨192, by decide⟩ i)
      (CT755Cell42.leafHi ⟨192, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 7477 (main, cell 42 pos 193): `deltaX > 0` on the leaf box. -/
theorem dxp_7477 (x : Fin 6 → ℝ)
    (hx : (CT755Cell42.leafB ⟨193, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell42.leafLo ⟨193, by decide⟩ i)
      (CT755Cell42.leafHi ⟨193, by decide⟩ i))
    (fun i => halfQ (CT755Cell42.leafLo ⟨193, by decide⟩ i)
      (CT755Cell42.leafHi ⟨193, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- The cell leaves as one dispatch. -/
theorem all_leaves (j : Fin 194) : ∀ x : Fin 6 → ℝ,
    (CT755Cell42.leafB j).mem x → SB755.P x := by
  intro x hx
  fin_cases j
  ·
    exact disj_s45 (by
      have h := P2Ls45B3.L7284.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨1, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨1, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7285.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨2, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨2, by decide⟩ i)
        (hx i).1)
      (dxp_7286 x hx)
      (P2LmainB157.L7286.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨3, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨3, by decide⟩ i)
        (hx i).1)
      (dxp_7287 x hx)
      (P2LmainB158.L7287.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨4, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨4, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7288.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B3.L7289.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B3.L7290.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨7, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨7, by decide⟩ i)
        (hx i).1)
      (dxp_7291 x hx)
      (P2LmainB158.L7291.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨8, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨8, by decide⟩ i)
        (hx i).1)
      (dxp_7292 x hx)
      (P2LmainB158.L7292.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B3.L7293.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨10, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨10, by decide⟩ i)
        (hx i).1)
      (dxp_7294 x hx)
      (P2LmainB158.L7294.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨11, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨11, by decide⟩ i)
        (hx i).1)
      (dxp_7295 x hx)
      (P2LmainB158.L7295.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B3.L7296.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B3.L7297.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨14, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨14, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7298.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨15, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨15, by decide⟩ i)
        (hx i).1)
      (dxp_7299 x hx)
      (P2LmainB158.L7299.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨16, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨16, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7300.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B3.L7301.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨18, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨18, by decide⟩ i)
        (hx i).1)
      (dxp_7302 x hx)
      (P2LmainB158.L7302.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B3.L7303.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B3.L7304.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨21, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨21, by decide⟩ i)
        (hx i).1)
      (dxp_7305 x hx)
      (P2LmainB158.L7305.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨22, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨22, by decide⟩ i)
        (hx i).1)
      (dxp_7306 x hx)
      (P2LmainB158.L7306.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B3.L7307.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨24, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨24, by decide⟩ i)
        (hx i).1)
      (dxp_7308 x hx)
      (P2LmainB158.L7308.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨25, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨25, by decide⟩ i)
        (hx i).1)
      (dxp_7309 x hx)
      (P2LmainB158.L7309.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B3.L7310.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨27, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨27, by decide⟩ i)
        (hx i).1)
      (dxp_7311 x hx)
      (P2LmainB158.L7311.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B3.L7312.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨29, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨29, by decide⟩ i)
        (hx i).1)
      (dxp_7313 x hx)
      (P2LmainB158.L7313.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B3.L7314.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨31, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨31, by decide⟩ i)
        (hx i).1)
      (dxp_7315 x hx)
      (P2LmainB158.L7315.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨32, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨32, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7316.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨33, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨33, by decide⟩ i)
        (hx i).1)
      (dxp_7317 x hx)
      (P2LmainB158.L7317.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨34, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨34, by decide⟩ i)
        (hx i).1)
      (dxp_7318 x hx)
      (P2LmainB158.L7318.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨35, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨35, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7319.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨36, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨36, by decide⟩ i)
        (hx i).1)
      (dxp_7320 x hx)
      (P2LmainB158.L7320.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨37, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨37, by decide⟩ i)
        (hx i).1)
      (dxp_7321 x hx)
      (P2LmainB158.L7321.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨38, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨38, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7322.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨39, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨39, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7323.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨40, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨40, by decide⟩ i)
        (hx i).1)
      (dxp_7324 x hx)
      (P2LmainB158.L7324.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨41, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨41, by decide⟩ i)
        (hx i).1)
      (dxp_7325 x hx)
      (P2LmainB158.L7325.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨42, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨42, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7326.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨43, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨43, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B2.L7327.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨44, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨44, by decide⟩ i)
        (hx i).1)
      (dxp_7328 x hx)
      (P2LmainB158.L7328.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨45, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨45, by decide⟩ i)
        (hx i).1)
      (dxp_7329 x hx)
      (P2LmainB158.L7329.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨46, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨46, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7330.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨47, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨47, by decide⟩ i)
        (hx i).1)
      (dxp_7331 x hx)
      (P2LmainB158.L7331.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨48, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨48, by decide⟩ i)
        (hx i).1)
      (dxp_7332 x hx)
      (P2LmainB158.L7332.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨49, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨49, by decide⟩ i)
        (hx i).1)
      (dxp_7333 x hx)
      (P2LmainB158.L7333.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨50, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨50, by decide⟩ i)
        (hx i).1)
      (dxp_7334 x hx)
      (P2LmainB159.L7334.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨51, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨51, by decide⟩ i)
        (hx i).1)
      (dxp_7335 x hx)
      (P2LmainB159.L7335.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨52, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨52, by decide⟩ i)
        (hx i).1)
      (dxp_7336 x hx)
      (P2LmainB159.L7336.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨53, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨53, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B7.L7337.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨54, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨54, by decide⟩ i)
        (hx i).1)
      (dxp_7338 x hx)
      (P2LmainB159.L7338.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨55, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨55, by decide⟩ i)
        (hx i).1)
      (dxp_7339 x hx)
      (P2LmainB159.L7339.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨56, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨56, by decide⟩ i)
        (hx i).1)
      (dxp_7340 x hx)
      (P2LmainB159.L7340.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨57, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨57, by decide⟩ i)
        (hx i).1)
      (dxp_7341 x hx)
      (P2LmainB159.L7341.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨58, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨58, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B7.L7342.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨59, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨59, by decide⟩ i)
        (hx i).1)
      (dxp_7343 x hx)
      (P2LmainB159.L7343.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨60, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨60, by decide⟩ i)
        (hx i).1)
      (dxp_7344 x hx)
      (P2LmainB159.L7344.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨61, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨61, by decide⟩ i)
        (hx i).1)
      (dxp_7345 x hx)
      (P2LmainB159.L7345.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨62, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨62, by decide⟩ i)
        (hx i).1)
      (dxp_7346 x hx)
      (P2LmainB159.L7346.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨63, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨63, by decide⟩ i)
        (hx i).1)
      (dxp_7347 x hx)
      (P2LmainB159.L7347.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨64, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨64, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B7.L7348.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨65, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨65, by decide⟩ i)
        (hx i).1)
      (dxp_7349 x hx)
      (P2LmainB159.L7349.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨66, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨66, by decide⟩ i)
        (hx i).1)
      (dxp_7350 x hx)
      (P2LmainB159.L7350.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨67, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨67, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7351.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨68, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨68, by decide⟩ i)
        (hx i).1)
      (dxp_7352 x hx)
      (P2LmainB159.L7352.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨69, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨69, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7353.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨70, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨70, by decide⟩ i)
        (hx i).1)
      (dxp_7354 x hx)
      (P2LmainB159.L7354.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨71, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨71, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7355.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨72, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨72, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7356.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨73, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨73, by decide⟩ i)
        (hx i).1)
      (dxp_7357 x hx)
      (P2LmainB159.L7357.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨74, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨74, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7358.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨75, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨75, by decide⟩ i)
        (hx i).1)
      (dxp_7359 x hx)
      (P2LmainB159.L7359.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨76, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨76, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7360.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨77, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨77, by decide⟩ i)
        (hx i).1)
      (dxp_7361 x hx)
      (P2LmainB159.L7361.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨78, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨78, by decide⟩ i)
        (hx i).1)
      (dxp_7362 x hx)
      (P2LmainB159.L7362.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨79, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨79, by decide⟩ i)
        (hx i).1)
      (dxp_7363 x hx)
      (P2LmainB159.L7363.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨80, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨80, by decide⟩ i)
        (hx i).1)
      (dxp_7364 x hx)
      (P2LmainB159.L7364.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨81, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨81, by decide⟩ i)
        (hx i).1)
      (dxp_7365 x hx)
      (P2LmainB159.L7365.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨82, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨82, by decide⟩ i)
        (hx i).1)
      (dxp_7366 x hx)
      (P2LmainB159.L7366.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨83, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨83, by decide⟩ i)
        (hx i).1)
      (dxp_7367 x hx)
      (P2LmainB159.L7367.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨84, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨84, by decide⟩ i)
        (hx i).1)
      (dxp_7368 x hx)
      (P2LmainB160.L7368.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨85, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨85, by decide⟩ i)
        (hx i).1)
      (dxp_7369 x hx)
      (P2LmainB160.L7369.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨86, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨86, by decide⟩ i)
        (hx i).1)
      (dxp_7370 x hx)
      (P2LmainB160.L7370.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨87, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨87, by decide⟩ i)
        (hx i).1)
      (dxp_7371 x hx)
      (P2LmainB160.L7371.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨88, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨88, by decide⟩ i)
        (hx i).1)
      (dxp_7372 x hx)
      (P2LmainB160.L7372.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨89, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨89, by decide⟩ i)
        (hx i).1)
      (dxp_7373 x hx)
      (P2LmainB160.L7373.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨90, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨90, by decide⟩ i)
        (hx i).1)
      (dxp_7374 x hx)
      (P2LmainB160.L7374.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨91, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨91, by decide⟩ i)
        (hx i).1)
      (dxp_7375 x hx)
      (P2LmainB160.L7375.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨92, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨92, by decide⟩ i)
        (hx i).1)
      (dxp_7376 x hx)
      (P2LmainB160.L7376.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨93, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨93, by decide⟩ i)
        (hx i).1)
      (dxp_7377 x hx)
      (P2LmainB160.L7377.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨94, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨94, by decide⟩ i)
        (hx i).1)
      (dxp_7378 x hx)
      (P2LmainB160.L7378.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨95, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨95, by decide⟩ i)
        (hx i).1)
      (dxp_7379 x hx)
      (P2LmainB160.L7379.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨96, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨96, by decide⟩ i)
        (hx i).1)
      (dxp_7380 x hx)
      (P2LmainB160.L7380.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨97, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨97, by decide⟩ i)
        (hx i).1)
      (dxp_7381 x hx)
      (P2LmainB160.L7381.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨98, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨98, by decide⟩ i)
        (hx i).1)
      (dxp_7382 x hx)
      (P2LmainB160.L7382.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨99, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨99, by decide⟩ i)
        (hx i).1)
      (dxp_7383 x hx)
      (P2LmainB160.L7383.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨100, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨100, by decide⟩ i)
        (hx i).1)
      (dxp_7384 x hx)
      (P2LmainB160.L7384.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨101, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨101, by decide⟩ i)
        (hx i).1)
      (dxp_7385 x hx)
      (P2LmainB160.L7385.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨102, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨102, by decide⟩ i)
        (hx i).1)
      (dxp_7386 x hx)
      (P2LmainB160.L7386.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨103, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨103, by decide⟩ i)
        (hx i).1)
      (dxp_7387 x hx)
      (P2LmainB160.L7387.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨104, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨104, by decide⟩ i)
        (hx i).1)
      (dxp_7388 x hx)
      (P2LmainB160.L7388.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨105, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨105, by decide⟩ i)
        (hx i).1)
      (dxp_7389 x hx)
      (P2LmainB160.L7389.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨106, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨106, by decide⟩ i)
        (hx i).1)
      (dxp_7390 x hx)
      (P2LmainB160.L7390.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨107, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨107, by decide⟩ i)
        (hx i).1)
      (dxp_7391 x hx)
      (P2LmainB160.L7391.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨108, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨108, by decide⟩ i)
        (hx i).1)
      (dxp_7392 x hx)
      (P2LmainB160.L7392.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨109, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨109, by decide⟩ i)
        (hx i).1)
      (dxp_7393 x hx)
      (P2LmainB161.L7393.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨110, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨110, by decide⟩ i)
        (hx i).1)
      (dxp_7394 x hx)
      (P2LmainB161.L7394.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨111, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨111, by decide⟩ i)
        (hx i).1)
      (dxp_7395 x hx)
      (P2LmainB161.L7395.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨112, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨112, by decide⟩ i)
        (hx i).1)
      (dxp_7396 x hx)
      (P2LmainB161.L7396.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨113, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨113, by decide⟩ i)
        (hx i).1)
      (dxp_7397 x hx)
      (P2LmainB161.L7397.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨114, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨114, by decide⟩ i)
        (hx i).1)
      (dxp_7398 x hx)
      (P2LmainB161.L7398.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨115, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨115, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7399.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B3.L7400.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨117, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨117, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7401.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨118, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨118, by decide⟩ i)
        (hx i).1)
      (dxp_7402 x hx)
      (P2LmainB161.L7402.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨119, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨119, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7403.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B3.L7404.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨121, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨121, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7405.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨122, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨122, by decide⟩ i)
        (hx i).1)
      (dxp_7406 x hx)
      (P2LmainB161.L7406.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨123, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨123, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7407.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B3.L7408.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B3.L7409.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨126, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨126, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7410.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨127, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨127, by decide⟩ i)
        (hx i).1)
      (dxp_7411 x hx)
      (P2LmainB161.L7411.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨128, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨128, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7412.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B3.L7413.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨130, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨130, by decide⟩ i)
        (hx i).1)
      (dxp_7414 x hx)
      (P2LmainB161.L7414.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B3.L7415.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨132, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨132, by decide⟩ i)
        (hx i).1)
      (dxp_7416 x hx)
      (P2LmainB161.L7416.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B3.L7417.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨134, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨134, by decide⟩ i)
        (hx i).1)
      (dxp_7418 x hx)
      (P2LmainB161.L7418.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨135, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨135, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7419.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B3.L7420.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨137, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨137, by decide⟩ i)
        (hx i).1)
      (dxp_7421 x hx)
      (P2LmainB161.L7421.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨138, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨138, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7422.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨139, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨139, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7423.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨140, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨140, by decide⟩ i)
        (hx i).1)
      (dxp_7424 x hx)
      (P2LmainB161.L7424.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨141, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨141, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7425.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨142, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨142, by decide⟩ i)
        (hx i).1)
      (dxp_7426 x hx)
      (P2LmainB161.L7426.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨143, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨143, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7427.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨144, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨144, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7428.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨145, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨145, by decide⟩ i)
        (hx i).1)
      (dxp_7429 x hx)
      (P2LmainB161.L7429.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨146, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨146, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7430.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨147, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨147, by decide⟩ i)
        (hx i).1)
      (dxp_7431 x hx)
      (P2LmainB161.L7431.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨148, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨148, by decide⟩ i)
        (hx i).1)
      (dxp_7432 x hx)
      (P2LmainB161.L7432.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨149, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨149, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7433.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨150, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨150, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7434.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨151, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨151, by decide⟩ i)
        (hx i).1)
      (dxp_7435 x hx)
      (P2LmainB161.L7435.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨152, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨152, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7436.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨153, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨153, by decide⟩ i)
        (hx i).1)
      (dxp_7437 x hx)
      (P2LmainB161.L7437.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨154, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨154, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7438.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨155, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨155, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7439.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨156, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨156, by decide⟩ i)
        (hx i).1)
      (dxp_7440 x hx)
      (P2LmainB161.L7440.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨157, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨157, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7441.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨158, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨158, by decide⟩ i)
        (hx i).1)
      (dxp_7442 x hx)
      (P2LmainB161.L7442.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨159, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨159, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7443.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨160, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨160, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7444.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨161, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨161, by decide⟩ i)
        (hx i).1)
      (dxp_7445 x hx)
      (P2LmainB161.L7445.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨162, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨162, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7446.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨163, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨163, by decide⟩ i)
        (hx i).1)
      (dxp_7447 x hx)
      (P2LmainB161.L7447.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨164, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨164, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7448.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨165, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨165, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7449.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨166, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨166, by decide⟩ i)
        (hx i).1)
      (dxp_7450 x hx)
      (P2LmainB161.L7450.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨167, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨167, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7451.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨168, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨168, by decide⟩ i)
        (hx i).1)
      (dxp_7452 x hx)
      (P2LmainB162.L7452.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨169, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨169, by decide⟩ i)
        (hx i).1)
      (dxp_7453 x hx)
      (P2LmainB162.L7453.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨170, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨170, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7454.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨171, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨171, by decide⟩ i)
        (hx i).1)
      (dxp_7455 x hx)
      (P2LmainB162.L7455.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨172, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨172, by decide⟩ i)
        (hx i).1)
      (dxp_7456 x hx)
      (P2LmainB162.L7456.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨173, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨173, by decide⟩ i)
        (hx i).1)
      (dxp_7457 x hx)
      (P2LmainB162.L7457.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨174, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨174, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7458.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨175, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨175, by decide⟩ i)
        (hx i).1)
      (dxp_7459 x hx)
      (P2LmainB162.L7459.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨176, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨176, by decide⟩ i)
        (hx i).1)
      (dxp_7460 x hx)
      (P2LmainB162.L7460.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨177, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨177, by decide⟩ i)
        (hx i).1)
      (dxp_7461 x hx)
      (P2LmainB162.L7461.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨178, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨178, by decide⟩ i)
        (hx i).1)
      (dxp_7462 x hx)
      (P2LmainB162.L7462.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨179, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨179, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7463.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨180, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨180, by decide⟩ i)
        (hx i).1)
      (dxp_7464 x hx)
      (P2LmainB162.L7464.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨181, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨181, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7465.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨182, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨182, by decide⟩ i)
        (hx i).1)
      (dxp_7466 x hx)
      (P2LmainB162.L7466.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨183, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨183, by decide⟩ i)
        (hx i).1)
      (dxp_7467 x hx)
      (P2LmainB162.L7467.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨184, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨184, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7468.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨185, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨185, by decide⟩ i)
        (hx i).1)
      (dxp_7469 x hx)
      (P2LmainB162.L7469.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨186, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨186, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7470.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨187, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨187, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7471.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨188, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨188, by decide⟩ i)
        (hx i).1)
      (dxp_7472 x hx)
      (P2LmainB162.L7472.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨189, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨189, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7473.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨190, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨190, by decide⟩ i)
        (hx i).1)
      (dxp_7474 x hx)
      (P2LmainB162.L7474.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨191, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨191, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B12.L7475.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨192, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨192, by decide⟩ i)
        (hx i).1)
      (dxp_7476 x hx)
      (P2LmainB162.L7476.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell42.leafLo ⟨193, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨193, by decide⟩ i)
        (hx i).1)
      (dxp_7477 x hx)
      (P2LmainB162.L7477.target_pos x hx)

/-- **Cell cover**: the whole cell box satisfies the cover predicate. -/
theorem cell_cover (x : Fin 6 → ℝ) (hx : (SB755.cellBox 42).mem x) :
    SB755.P x :=
  CT755Cell42.coverTree_covers (fun j => all_leaves j) x hx

end

#print axioms cell_cover

end RT755Cell42
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
