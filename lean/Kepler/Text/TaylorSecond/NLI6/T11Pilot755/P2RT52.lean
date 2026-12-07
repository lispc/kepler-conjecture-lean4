/-
P2RT52 — lane `t11-222-land-w1` (2026-12-06).

Cell 52: 159 leaves (main:123, c234:1, c126:4, s45:15, s56:16).
Per-leaf disjunct dispatch + the cell cover through `CT755Cell52.coverTree`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.DeltaXTaylor
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Disj
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc126B7
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc234B2
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB186
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB187
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB188
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB189
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB190
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB191
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Ls45B3
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Ls56B5

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot755
namespace RT755Cell52

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero toQ_lt toQ_dZero)

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section

/-- Every cell leaf box has a strictly positive lower corner. -/
theorem leafLo_pos (j : Fin 159) (i : Fin 6) :
    (0 : ℚ) < ((CT755Cell52.leafLo j i).toQ) := by
  have h : (dZero.lt (CT755Cell52.leafLo j i)) = true := by
    revert j i
    decide +kernel
  have h2 := (toQ_lt dZero (CT755Cell52.leafLo j i)).mp h
  rwa [toQ_dZero] at h2

/-- Leaf 8238 (main, cell 52 pos 1): `deltaX > 0` on the leaf box. -/
theorem dxp_8238 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨1, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨1, by decide⟩ i)
      (CT755Cell52.leafHi ⟨1, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨1, by decide⟩ i)
      (CT755Cell52.leafHi ⟨1, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8239 (main, cell 52 pos 2): `deltaX > 0` on the leaf box. -/
theorem dxp_8239 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨2, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨2, by decide⟩ i)
      (CT755Cell52.leafHi ⟨2, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨2, by decide⟩ i)
      (CT755Cell52.leafHi ⟨2, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8241 (main, cell 52 pos 4): `deltaX > 0` on the leaf box. -/
theorem dxp_8241 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨4, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨4, by decide⟩ i)
      (CT755Cell52.leafHi ⟨4, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨4, by decide⟩ i)
      (CT755Cell52.leafHi ⟨4, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8242 (main, cell 52 pos 5): `deltaX > 0` on the leaf box. -/
theorem dxp_8242 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨5, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨5, by decide⟩ i)
      (CT755Cell52.leafHi ⟨5, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨5, by decide⟩ i)
      (CT755Cell52.leafHi ⟨5, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8244 (main, cell 52 pos 7): `deltaX > 0` on the leaf box. -/
theorem dxp_8244 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨7, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨7, by decide⟩ i)
      (CT755Cell52.leafHi ⟨7, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨7, by decide⟩ i)
      (CT755Cell52.leafHi ⟨7, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8245 (main, cell 52 pos 8): `deltaX > 0` on the leaf box. -/
theorem dxp_8245 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨8, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨8, by decide⟩ i)
      (CT755Cell52.leafHi ⟨8, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨8, by decide⟩ i)
      (CT755Cell52.leafHi ⟨8, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8247 (main, cell 52 pos 10): `deltaX > 0` on the leaf box. -/
theorem dxp_8247 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨10, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨10, by decide⟩ i)
      (CT755Cell52.leafHi ⟨10, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨10, by decide⟩ i)
      (CT755Cell52.leafHi ⟨10, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8248 (main, cell 52 pos 11): `deltaX > 0` on the leaf box. -/
theorem dxp_8248 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨11, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨11, by decide⟩ i)
      (CT755Cell52.leafHi ⟨11, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨11, by decide⟩ i)
      (CT755Cell52.leafHi ⟨11, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8250 (main, cell 52 pos 13): `deltaX > 0` on the leaf box. -/
theorem dxp_8250 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨13, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨13, by decide⟩ i)
      (CT755Cell52.leafHi ⟨13, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨13, by decide⟩ i)
      (CT755Cell52.leafHi ⟨13, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8251 (main, cell 52 pos 14): `deltaX > 0` on the leaf box. -/
theorem dxp_8251 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨14, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨14, by decide⟩ i)
      (CT755Cell52.leafHi ⟨14, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨14, by decide⟩ i)
      (CT755Cell52.leafHi ⟨14, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8252 (main, cell 52 pos 15): `deltaX > 0` on the leaf box. -/
theorem dxp_8252 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨15, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨15, by decide⟩ i)
      (CT755Cell52.leafHi ⟨15, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨15, by decide⟩ i)
      (CT755Cell52.leafHi ⟨15, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8254 (main, cell 52 pos 17): `deltaX > 0` on the leaf box. -/
theorem dxp_8254 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨17, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨17, by decide⟩ i)
      (CT755Cell52.leafHi ⟨17, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨17, by decide⟩ i)
      (CT755Cell52.leafHi ⟨17, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8255 (main, cell 52 pos 18): `deltaX > 0` on the leaf box. -/
theorem dxp_8255 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨18, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨18, by decide⟩ i)
      (CT755Cell52.leafHi ⟨18, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨18, by decide⟩ i)
      (CT755Cell52.leafHi ⟨18, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8256 (main, cell 52 pos 19): `deltaX > 0` on the leaf box. -/
theorem dxp_8256 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨19, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨19, by decide⟩ i)
      (CT755Cell52.leafHi ⟨19, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨19, by decide⟩ i)
      (CT755Cell52.leafHi ⟨19, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8258 (main, cell 52 pos 21): `deltaX > 0` on the leaf box. -/
theorem dxp_8258 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨21, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨21, by decide⟩ i)
      (CT755Cell52.leafHi ⟨21, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨21, by decide⟩ i)
      (CT755Cell52.leafHi ⟨21, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8259 (main, cell 52 pos 22): `deltaX > 0` on the leaf box. -/
theorem dxp_8259 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨22, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨22, by decide⟩ i)
      (CT755Cell52.leafHi ⟨22, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨22, by decide⟩ i)
      (CT755Cell52.leafHi ⟨22, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8260 (main, cell 52 pos 23): `deltaX > 0` on the leaf box. -/
theorem dxp_8260 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨23, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨23, by decide⟩ i)
      (CT755Cell52.leafHi ⟨23, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨23, by decide⟩ i)
      (CT755Cell52.leafHi ⟨23, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8263 (main, cell 52 pos 26): `deltaX > 0` on the leaf box. -/
theorem dxp_8263 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨26, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨26, by decide⟩ i)
      (CT755Cell52.leafHi ⟨26, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨26, by decide⟩ i)
      (CT755Cell52.leafHi ⟨26, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8264 (main, cell 52 pos 27): `deltaX > 0` on the leaf box. -/
theorem dxp_8264 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨27, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨27, by decide⟩ i)
      (CT755Cell52.leafHi ⟨27, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨27, by decide⟩ i)
      (CT755Cell52.leafHi ⟨27, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8265 (main, cell 52 pos 28): `deltaX > 0` on the leaf box. -/
theorem dxp_8265 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨28, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨28, by decide⟩ i)
      (CT755Cell52.leafHi ⟨28, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨28, by decide⟩ i)
      (CT755Cell52.leafHi ⟨28, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8268 (main, cell 52 pos 31): `deltaX > 0` on the leaf box. -/
theorem dxp_8268 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨31, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨31, by decide⟩ i)
      (CT755Cell52.leafHi ⟨31, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨31, by decide⟩ i)
      (CT755Cell52.leafHi ⟨31, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8271 (main, cell 52 pos 34): `deltaX > 0` on the leaf box. -/
theorem dxp_8271 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨34, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨34, by decide⟩ i)
      (CT755Cell52.leafHi ⟨34, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨34, by decide⟩ i)
      (CT755Cell52.leafHi ⟨34, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8274 (main, cell 52 pos 37): `deltaX > 0` on the leaf box. -/
theorem dxp_8274 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨37, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨37, by decide⟩ i)
      (CT755Cell52.leafHi ⟨37, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨37, by decide⟩ i)
      (CT755Cell52.leafHi ⟨37, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8277 (main, cell 52 pos 40): `deltaX > 0` on the leaf box. -/
theorem dxp_8277 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨40, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨40, by decide⟩ i)
      (CT755Cell52.leafHi ⟨40, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨40, by decide⟩ i)
      (CT755Cell52.leafHi ⟨40, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8279 (main, cell 52 pos 42): `deltaX > 0` on the leaf box. -/
theorem dxp_8279 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨42, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨42, by decide⟩ i)
      (CT755Cell52.leafHi ⟨42, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨42, by decide⟩ i)
      (CT755Cell52.leafHi ⟨42, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8281 (main, cell 52 pos 44): `deltaX > 0` on the leaf box. -/
theorem dxp_8281 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨44, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨44, by decide⟩ i)
      (CT755Cell52.leafHi ⟨44, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨44, by decide⟩ i)
      (CT755Cell52.leafHi ⟨44, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8284 (main, cell 52 pos 47): `deltaX > 0` on the leaf box. -/
theorem dxp_8284 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨47, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨47, by decide⟩ i)
      (CT755Cell52.leafHi ⟨47, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨47, by decide⟩ i)
      (CT755Cell52.leafHi ⟨47, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8286 (main, cell 52 pos 49): `deltaX > 0` on the leaf box. -/
theorem dxp_8286 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨49, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨49, by decide⟩ i)
      (CT755Cell52.leafHi ⟨49, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨49, by decide⟩ i)
      (CT755Cell52.leafHi ⟨49, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8287 (main, cell 52 pos 50): `deltaX > 0` on the leaf box. -/
theorem dxp_8287 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨50, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨50, by decide⟩ i)
      (CT755Cell52.leafHi ⟨50, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨50, by decide⟩ i)
      (CT755Cell52.leafHi ⟨50, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8288 (main, cell 52 pos 51): `deltaX > 0` on the leaf box. -/
theorem dxp_8288 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨51, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨51, by decide⟩ i)
      (CT755Cell52.leafHi ⟨51, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨51, by decide⟩ i)
      (CT755Cell52.leafHi ⟨51, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8290 (main, cell 52 pos 53): `deltaX > 0` on the leaf box. -/
theorem dxp_8290 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨53, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨53, by decide⟩ i)
      (CT755Cell52.leafHi ⟨53, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨53, by decide⟩ i)
      (CT755Cell52.leafHi ⟨53, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8291 (main, cell 52 pos 54): `deltaX > 0` on the leaf box. -/
theorem dxp_8291 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨54, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨54, by decide⟩ i)
      (CT755Cell52.leafHi ⟨54, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨54, by decide⟩ i)
      (CT755Cell52.leafHi ⟨54, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8292 (main, cell 52 pos 55): `deltaX > 0` on the leaf box. -/
theorem dxp_8292 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨55, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨55, by decide⟩ i)
      (CT755Cell52.leafHi ⟨55, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨55, by decide⟩ i)
      (CT755Cell52.leafHi ⟨55, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8294 (main, cell 52 pos 57): `deltaX > 0` on the leaf box. -/
theorem dxp_8294 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨57, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨57, by decide⟩ i)
      (CT755Cell52.leafHi ⟨57, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨57, by decide⟩ i)
      (CT755Cell52.leafHi ⟨57, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8295 (main, cell 52 pos 58): `deltaX > 0` on the leaf box. -/
theorem dxp_8295 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨58, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨58, by decide⟩ i)
      (CT755Cell52.leafHi ⟨58, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨58, by decide⟩ i)
      (CT755Cell52.leafHi ⟨58, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8296 (main, cell 52 pos 59): `deltaX > 0` on the leaf box. -/
theorem dxp_8296 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨59, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨59, by decide⟩ i)
      (CT755Cell52.leafHi ⟨59, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨59, by decide⟩ i)
      (CT755Cell52.leafHi ⟨59, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8298 (main, cell 52 pos 61): `deltaX > 0` on the leaf box. -/
theorem dxp_8298 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨61, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨61, by decide⟩ i)
      (CT755Cell52.leafHi ⟨61, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨61, by decide⟩ i)
      (CT755Cell52.leafHi ⟨61, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8300 (main, cell 52 pos 63): `deltaX > 0` on the leaf box. -/
theorem dxp_8300 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨63, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨63, by decide⟩ i)
      (CT755Cell52.leafHi ⟨63, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨63, by decide⟩ i)
      (CT755Cell52.leafHi ⟨63, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8302 (main, cell 52 pos 65): `deltaX > 0` on the leaf box. -/
theorem dxp_8302 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨65, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨65, by decide⟩ i)
      (CT755Cell52.leafHi ⟨65, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨65, by decide⟩ i)
      (CT755Cell52.leafHi ⟨65, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8304 (main, cell 52 pos 67): `deltaX > 0` on the leaf box. -/
theorem dxp_8304 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨67, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨67, by decide⟩ i)
      (CT755Cell52.leafHi ⟨67, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨67, by decide⟩ i)
      (CT755Cell52.leafHi ⟨67, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8306 (main, cell 52 pos 69): `deltaX > 0` on the leaf box. -/
theorem dxp_8306 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨69, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨69, by decide⟩ i)
      (CT755Cell52.leafHi ⟨69, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨69, by decide⟩ i)
      (CT755Cell52.leafHi ⟨69, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8307 (main, cell 52 pos 70): `deltaX > 0` on the leaf box. -/
theorem dxp_8307 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨70, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨70, by decide⟩ i)
      (CT755Cell52.leafHi ⟨70, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨70, by decide⟩ i)
      (CT755Cell52.leafHi ⟨70, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8309 (main, cell 52 pos 72): `deltaX > 0` on the leaf box. -/
theorem dxp_8309 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨72, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨72, by decide⟩ i)
      (CT755Cell52.leafHi ⟨72, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨72, by decide⟩ i)
      (CT755Cell52.leafHi ⟨72, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8311 (main, cell 52 pos 74): `deltaX > 0` on the leaf box. -/
theorem dxp_8311 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨74, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨74, by decide⟩ i)
      (CT755Cell52.leafHi ⟨74, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨74, by decide⟩ i)
      (CT755Cell52.leafHi ⟨74, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8312 (main, cell 52 pos 75): `deltaX > 0` on the leaf box. -/
theorem dxp_8312 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨75, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨75, by decide⟩ i)
      (CT755Cell52.leafHi ⟨75, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨75, by decide⟩ i)
      (CT755Cell52.leafHi ⟨75, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8313 (main, cell 52 pos 76): `deltaX > 0` on the leaf box. -/
theorem dxp_8313 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨76, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨76, by decide⟩ i)
      (CT755Cell52.leafHi ⟨76, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨76, by decide⟩ i)
      (CT755Cell52.leafHi ⟨76, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8314 (main, cell 52 pos 77): `deltaX > 0` on the leaf box. -/
theorem dxp_8314 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨77, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨77, by decide⟩ i)
      (CT755Cell52.leafHi ⟨77, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨77, by decide⟩ i)
      (CT755Cell52.leafHi ⟨77, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8315 (main, cell 52 pos 78): `deltaX > 0` on the leaf box. -/
theorem dxp_8315 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨78, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨78, by decide⟩ i)
      (CT755Cell52.leafHi ⟨78, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨78, by decide⟩ i)
      (CT755Cell52.leafHi ⟨78, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8316 (main, cell 52 pos 79): `deltaX > 0` on the leaf box. -/
theorem dxp_8316 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨79, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨79, by decide⟩ i)
      (CT755Cell52.leafHi ⟨79, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨79, by decide⟩ i)
      (CT755Cell52.leafHi ⟨79, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8318 (main, cell 52 pos 81): `deltaX > 0` on the leaf box. -/
theorem dxp_8318 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨81, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨81, by decide⟩ i)
      (CT755Cell52.leafHi ⟨81, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨81, by decide⟩ i)
      (CT755Cell52.leafHi ⟨81, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8319 (main, cell 52 pos 82): `deltaX > 0` on the leaf box. -/
theorem dxp_8319 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨82, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨82, by decide⟩ i)
      (CT755Cell52.leafHi ⟨82, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨82, by decide⟩ i)
      (CT755Cell52.leafHi ⟨82, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8320 (main, cell 52 pos 83): `deltaX > 0` on the leaf box. -/
theorem dxp_8320 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨83, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨83, by decide⟩ i)
      (CT755Cell52.leafHi ⟨83, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨83, by decide⟩ i)
      (CT755Cell52.leafHi ⟨83, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8321 (main, cell 52 pos 84): `deltaX > 0` on the leaf box. -/
theorem dxp_8321 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨84, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨84, by decide⟩ i)
      (CT755Cell52.leafHi ⟨84, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨84, by decide⟩ i)
      (CT755Cell52.leafHi ⟨84, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8322 (main, cell 52 pos 85): `deltaX > 0` on the leaf box. -/
theorem dxp_8322 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨85, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨85, by decide⟩ i)
      (CT755Cell52.leafHi ⟨85, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨85, by decide⟩ i)
      (CT755Cell52.leafHi ⟨85, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8324 (main, cell 52 pos 87): `deltaX > 0` on the leaf box. -/
theorem dxp_8324 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨87, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨87, by decide⟩ i)
      (CT755Cell52.leafHi ⟨87, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨87, by decide⟩ i)
      (CT755Cell52.leafHi ⟨87, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8325 (main, cell 52 pos 88): `deltaX > 0` on the leaf box. -/
theorem dxp_8325 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨88, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨88, by decide⟩ i)
      (CT755Cell52.leafHi ⟨88, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨88, by decide⟩ i)
      (CT755Cell52.leafHi ⟨88, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8326 (main, cell 52 pos 89): `deltaX > 0` on the leaf box. -/
theorem dxp_8326 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨89, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨89, by decide⟩ i)
      (CT755Cell52.leafHi ⟨89, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨89, by decide⟩ i)
      (CT755Cell52.leafHi ⟨89, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8327 (main, cell 52 pos 90): `deltaX > 0` on the leaf box. -/
theorem dxp_8327 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨90, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨90, by decide⟩ i)
      (CT755Cell52.leafHi ⟨90, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨90, by decide⟩ i)
      (CT755Cell52.leafHi ⟨90, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8328 (main, cell 52 pos 91): `deltaX > 0` on the leaf box. -/
theorem dxp_8328 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨91, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨91, by decide⟩ i)
      (CT755Cell52.leafHi ⟨91, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨91, by decide⟩ i)
      (CT755Cell52.leafHi ⟨91, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8329 (main, cell 52 pos 92): `deltaX > 0` on the leaf box. -/
theorem dxp_8329 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨92, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨92, by decide⟩ i)
      (CT755Cell52.leafHi ⟨92, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨92, by decide⟩ i)
      (CT755Cell52.leafHi ⟨92, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8330 (main, cell 52 pos 93): `deltaX > 0` on the leaf box. -/
theorem dxp_8330 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨93, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨93, by decide⟩ i)
      (CT755Cell52.leafHi ⟨93, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨93, by decide⟩ i)
      (CT755Cell52.leafHi ⟨93, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8332 (main, cell 52 pos 95): `deltaX > 0` on the leaf box. -/
theorem dxp_8332 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨95, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨95, by decide⟩ i)
      (CT755Cell52.leafHi ⟨95, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨95, by decide⟩ i)
      (CT755Cell52.leafHi ⟨95, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8333 (main, cell 52 pos 96): `deltaX > 0` on the leaf box. -/
theorem dxp_8333 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨96, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨96, by decide⟩ i)
      (CT755Cell52.leafHi ⟨96, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨96, by decide⟩ i)
      (CT755Cell52.leafHi ⟨96, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8334 (main, cell 52 pos 97): `deltaX > 0` on the leaf box. -/
theorem dxp_8334 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨97, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨97, by decide⟩ i)
      (CT755Cell52.leafHi ⟨97, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨97, by decide⟩ i)
      (CT755Cell52.leafHi ⟨97, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8336 (main, cell 52 pos 99): `deltaX > 0` on the leaf box. -/
theorem dxp_8336 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨99, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨99, by decide⟩ i)
      (CT755Cell52.leafHi ⟨99, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨99, by decide⟩ i)
      (CT755Cell52.leafHi ⟨99, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8337 (main, cell 52 pos 100): `deltaX > 0` on the leaf box. -/
theorem dxp_8337 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨100, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨100, by decide⟩ i)
      (CT755Cell52.leafHi ⟨100, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨100, by decide⟩ i)
      (CT755Cell52.leafHi ⟨100, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8338 (main, cell 52 pos 101): `deltaX > 0` on the leaf box. -/
theorem dxp_8338 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨101, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨101, by decide⟩ i)
      (CT755Cell52.leafHi ⟨101, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨101, by decide⟩ i)
      (CT755Cell52.leafHi ⟨101, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8339 (main, cell 52 pos 102): `deltaX > 0` on the leaf box. -/
theorem dxp_8339 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨102, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨102, by decide⟩ i)
      (CT755Cell52.leafHi ⟨102, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨102, by decide⟩ i)
      (CT755Cell52.leafHi ⟨102, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8341 (main, cell 52 pos 104): `deltaX > 0` on the leaf box. -/
theorem dxp_8341 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨104, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨104, by decide⟩ i)
      (CT755Cell52.leafHi ⟨104, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨104, by decide⟩ i)
      (CT755Cell52.leafHi ⟨104, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8342 (main, cell 52 pos 105): `deltaX > 0` on the leaf box. -/
theorem dxp_8342 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨105, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨105, by decide⟩ i)
      (CT755Cell52.leafHi ⟨105, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨105, by decide⟩ i)
      (CT755Cell52.leafHi ⟨105, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8343 (main, cell 52 pos 106): `deltaX > 0` on the leaf box. -/
theorem dxp_8343 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨106, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨106, by decide⟩ i)
      (CT755Cell52.leafHi ⟨106, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨106, by decide⟩ i)
      (CT755Cell52.leafHi ⟨106, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8344 (main, cell 52 pos 107): `deltaX > 0` on the leaf box. -/
theorem dxp_8344 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨107, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨107, by decide⟩ i)
      (CT755Cell52.leafHi ⟨107, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨107, by decide⟩ i)
      (CT755Cell52.leafHi ⟨107, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8345 (main, cell 52 pos 108): `deltaX > 0` on the leaf box. -/
theorem dxp_8345 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨108, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨108, by decide⟩ i)
      (CT755Cell52.leafHi ⟨108, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨108, by decide⟩ i)
      (CT755Cell52.leafHi ⟨108, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8346 (main, cell 52 pos 109): `deltaX > 0` on the leaf box. -/
theorem dxp_8346 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨109, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨109, by decide⟩ i)
      (CT755Cell52.leafHi ⟨109, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨109, by decide⟩ i)
      (CT755Cell52.leafHi ⟨109, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8347 (main, cell 52 pos 110): `deltaX > 0` on the leaf box. -/
theorem dxp_8347 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨110, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨110, by decide⟩ i)
      (CT755Cell52.leafHi ⟨110, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨110, by decide⟩ i)
      (CT755Cell52.leafHi ⟨110, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8348 (main, cell 52 pos 111): `deltaX > 0` on the leaf box. -/
theorem dxp_8348 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨111, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨111, by decide⟩ i)
      (CT755Cell52.leafHi ⟨111, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨111, by decide⟩ i)
      (CT755Cell52.leafHi ⟨111, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8349 (main, cell 52 pos 112): `deltaX > 0` on the leaf box. -/
theorem dxp_8349 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨112, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨112, by decide⟩ i)
      (CT755Cell52.leafHi ⟨112, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨112, by decide⟩ i)
      (CT755Cell52.leafHi ⟨112, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8350 (main, cell 52 pos 113): `deltaX > 0` on the leaf box. -/
theorem dxp_8350 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨113, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨113, by decide⟩ i)
      (CT755Cell52.leafHi ⟨113, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨113, by decide⟩ i)
      (CT755Cell52.leafHi ⟨113, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8351 (main, cell 52 pos 114): `deltaX > 0` on the leaf box. -/
theorem dxp_8351 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨114, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨114, by decide⟩ i)
      (CT755Cell52.leafHi ⟨114, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨114, by decide⟩ i)
      (CT755Cell52.leafHi ⟨114, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8352 (main, cell 52 pos 115): `deltaX > 0` on the leaf box. -/
theorem dxp_8352 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨115, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨115, by decide⟩ i)
      (CT755Cell52.leafHi ⟨115, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨115, by decide⟩ i)
      (CT755Cell52.leafHi ⟨115, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8353 (main, cell 52 pos 116): `deltaX > 0` on the leaf box. -/
theorem dxp_8353 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨116, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨116, by decide⟩ i)
      (CT755Cell52.leafHi ⟨116, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨116, by decide⟩ i)
      (CT755Cell52.leafHi ⟨116, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8354 (main, cell 52 pos 117): `deltaX > 0` on the leaf box. -/
theorem dxp_8354 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨117, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨117, by decide⟩ i)
      (CT755Cell52.leafHi ⟨117, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨117, by decide⟩ i)
      (CT755Cell52.leafHi ⟨117, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8355 (main, cell 52 pos 118): `deltaX > 0` on the leaf box. -/
theorem dxp_8355 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨118, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨118, by decide⟩ i)
      (CT755Cell52.leafHi ⟨118, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨118, by decide⟩ i)
      (CT755Cell52.leafHi ⟨118, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8356 (main, cell 52 pos 119): `deltaX > 0` on the leaf box. -/
theorem dxp_8356 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨119, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨119, by decide⟩ i)
      (CT755Cell52.leafHi ⟨119, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨119, by decide⟩ i)
      (CT755Cell52.leafHi ⟨119, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8357 (main, cell 52 pos 120): `deltaX > 0` on the leaf box. -/
theorem dxp_8357 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨120, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨120, by decide⟩ i)
      (CT755Cell52.leafHi ⟨120, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨120, by decide⟩ i)
      (CT755Cell52.leafHi ⟨120, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8358 (main, cell 52 pos 121): `deltaX > 0` on the leaf box. -/
theorem dxp_8358 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨121, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨121, by decide⟩ i)
      (CT755Cell52.leafHi ⟨121, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨121, by decide⟩ i)
      (CT755Cell52.leafHi ⟨121, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8359 (main, cell 52 pos 122): `deltaX > 0` on the leaf box. -/
theorem dxp_8359 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨122, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨122, by decide⟩ i)
      (CT755Cell52.leafHi ⟨122, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨122, by decide⟩ i)
      (CT755Cell52.leafHi ⟨122, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8360 (main, cell 52 pos 123): `deltaX > 0` on the leaf box. -/
theorem dxp_8360 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨123, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨123, by decide⟩ i)
      (CT755Cell52.leafHi ⟨123, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨123, by decide⟩ i)
      (CT755Cell52.leafHi ⟨123, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8361 (main, cell 52 pos 124): `deltaX > 0` on the leaf box. -/
theorem dxp_8361 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨124, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨124, by decide⟩ i)
      (CT755Cell52.leafHi ⟨124, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨124, by decide⟩ i)
      (CT755Cell52.leafHi ⟨124, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8362 (main, cell 52 pos 125): `deltaX > 0` on the leaf box. -/
theorem dxp_8362 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨125, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨125, by decide⟩ i)
      (CT755Cell52.leafHi ⟨125, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨125, by decide⟩ i)
      (CT755Cell52.leafHi ⟨125, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8363 (main, cell 52 pos 126): `deltaX > 0` on the leaf box. -/
theorem dxp_8363 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨126, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨126, by decide⟩ i)
      (CT755Cell52.leafHi ⟨126, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨126, by decide⟩ i)
      (CT755Cell52.leafHi ⟨126, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8364 (main, cell 52 pos 127): `deltaX > 0` on the leaf box. -/
theorem dxp_8364 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨127, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨127, by decide⟩ i)
      (CT755Cell52.leafHi ⟨127, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨127, by decide⟩ i)
      (CT755Cell52.leafHi ⟨127, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8365 (main, cell 52 pos 128): `deltaX > 0` on the leaf box. -/
theorem dxp_8365 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨128, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨128, by decide⟩ i)
      (CT755Cell52.leafHi ⟨128, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨128, by decide⟩ i)
      (CT755Cell52.leafHi ⟨128, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8366 (main, cell 52 pos 129): `deltaX > 0` on the leaf box. -/
theorem dxp_8366 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨129, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨129, by decide⟩ i)
      (CT755Cell52.leafHi ⟨129, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨129, by decide⟩ i)
      (CT755Cell52.leafHi ⟨129, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8367 (main, cell 52 pos 130): `deltaX > 0` on the leaf box. -/
theorem dxp_8367 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨130, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨130, by decide⟩ i)
      (CT755Cell52.leafHi ⟨130, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨130, by decide⟩ i)
      (CT755Cell52.leafHi ⟨130, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8368 (main, cell 52 pos 131): `deltaX > 0` on the leaf box. -/
theorem dxp_8368 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨131, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨131, by decide⟩ i)
      (CT755Cell52.leafHi ⟨131, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨131, by decide⟩ i)
      (CT755Cell52.leafHi ⟨131, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8369 (main, cell 52 pos 132): `deltaX > 0` on the leaf box. -/
theorem dxp_8369 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨132, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨132, by decide⟩ i)
      (CT755Cell52.leafHi ⟨132, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨132, by decide⟩ i)
      (CT755Cell52.leafHi ⟨132, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8370 (main, cell 52 pos 133): `deltaX > 0` on the leaf box. -/
theorem dxp_8370 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨133, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨133, by decide⟩ i)
      (CT755Cell52.leafHi ⟨133, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨133, by decide⟩ i)
      (CT755Cell52.leafHi ⟨133, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8371 (main, cell 52 pos 134): `deltaX > 0` on the leaf box. -/
theorem dxp_8371 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨134, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨134, by decide⟩ i)
      (CT755Cell52.leafHi ⟨134, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨134, by decide⟩ i)
      (CT755Cell52.leafHi ⟨134, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8372 (main, cell 52 pos 135): `deltaX > 0` on the leaf box. -/
theorem dxp_8372 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨135, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨135, by decide⟩ i)
      (CT755Cell52.leafHi ⟨135, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨135, by decide⟩ i)
      (CT755Cell52.leafHi ⟨135, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8373 (main, cell 52 pos 136): `deltaX > 0` on the leaf box. -/
theorem dxp_8373 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨136, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨136, by decide⟩ i)
      (CT755Cell52.leafHi ⟨136, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨136, by decide⟩ i)
      (CT755Cell52.leafHi ⟨136, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8374 (main, cell 52 pos 137): `deltaX > 0` on the leaf box. -/
theorem dxp_8374 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨137, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨137, by decide⟩ i)
      (CT755Cell52.leafHi ⟨137, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨137, by decide⟩ i)
      (CT755Cell52.leafHi ⟨137, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8375 (main, cell 52 pos 138): `deltaX > 0` on the leaf box. -/
theorem dxp_8375 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨138, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨138, by decide⟩ i)
      (CT755Cell52.leafHi ⟨138, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨138, by decide⟩ i)
      (CT755Cell52.leafHi ⟨138, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8376 (main, cell 52 pos 139): `deltaX > 0` on the leaf box. -/
theorem dxp_8376 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨139, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨139, by decide⟩ i)
      (CT755Cell52.leafHi ⟨139, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨139, by decide⟩ i)
      (CT755Cell52.leafHi ⟨139, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8377 (main, cell 52 pos 140): `deltaX > 0` on the leaf box. -/
theorem dxp_8377 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨140, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨140, by decide⟩ i)
      (CT755Cell52.leafHi ⟨140, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨140, by decide⟩ i)
      (CT755Cell52.leafHi ⟨140, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8378 (main, cell 52 pos 141): `deltaX > 0` on the leaf box. -/
theorem dxp_8378 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨141, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨141, by decide⟩ i)
      (CT755Cell52.leafHi ⟨141, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨141, by decide⟩ i)
      (CT755Cell52.leafHi ⟨141, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8379 (main, cell 52 pos 142): `deltaX > 0` on the leaf box. -/
theorem dxp_8379 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨142, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨142, by decide⟩ i)
      (CT755Cell52.leafHi ⟨142, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨142, by decide⟩ i)
      (CT755Cell52.leafHi ⟨142, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8380 (main, cell 52 pos 143): `deltaX > 0` on the leaf box. -/
theorem dxp_8380 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨143, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨143, by decide⟩ i)
      (CT755Cell52.leafHi ⟨143, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨143, by decide⟩ i)
      (CT755Cell52.leafHi ⟨143, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8381 (main, cell 52 pos 144): `deltaX > 0` on the leaf box. -/
theorem dxp_8381 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨144, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨144, by decide⟩ i)
      (CT755Cell52.leafHi ⟨144, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨144, by decide⟩ i)
      (CT755Cell52.leafHi ⟨144, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8382 (main, cell 52 pos 145): `deltaX > 0` on the leaf box. -/
theorem dxp_8382 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨145, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨145, by decide⟩ i)
      (CT755Cell52.leafHi ⟨145, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨145, by decide⟩ i)
      (CT755Cell52.leafHi ⟨145, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8383 (main, cell 52 pos 146): `deltaX > 0` on the leaf box. -/
theorem dxp_8383 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨146, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨146, by decide⟩ i)
      (CT755Cell52.leafHi ⟨146, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨146, by decide⟩ i)
      (CT755Cell52.leafHi ⟨146, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8384 (main, cell 52 pos 147): `deltaX > 0` on the leaf box. -/
theorem dxp_8384 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨147, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨147, by decide⟩ i)
      (CT755Cell52.leafHi ⟨147, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨147, by decide⟩ i)
      (CT755Cell52.leafHi ⟨147, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8385 (main, cell 52 pos 148): `deltaX > 0` on the leaf box. -/
theorem dxp_8385 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨148, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨148, by decide⟩ i)
      (CT755Cell52.leafHi ⟨148, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨148, by decide⟩ i)
      (CT755Cell52.leafHi ⟨148, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8386 (main, cell 52 pos 149): `deltaX > 0` on the leaf box. -/
theorem dxp_8386 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨149, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨149, by decide⟩ i)
      (CT755Cell52.leafHi ⟨149, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨149, by decide⟩ i)
      (CT755Cell52.leafHi ⟨149, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8387 (main, cell 52 pos 150): `deltaX > 0` on the leaf box. -/
theorem dxp_8387 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨150, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨150, by decide⟩ i)
      (CT755Cell52.leafHi ⟨150, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨150, by decide⟩ i)
      (CT755Cell52.leafHi ⟨150, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8388 (main, cell 52 pos 151): `deltaX > 0` on the leaf box. -/
theorem dxp_8388 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨151, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨151, by decide⟩ i)
      (CT755Cell52.leafHi ⟨151, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨151, by decide⟩ i)
      (CT755Cell52.leafHi ⟨151, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8389 (main, cell 52 pos 152): `deltaX > 0` on the leaf box. -/
theorem dxp_8389 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨152, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨152, by decide⟩ i)
      (CT755Cell52.leafHi ⟨152, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨152, by decide⟩ i)
      (CT755Cell52.leafHi ⟨152, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8390 (main, cell 52 pos 153): `deltaX > 0` on the leaf box. -/
theorem dxp_8390 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨153, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨153, by decide⟩ i)
      (CT755Cell52.leafHi ⟨153, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨153, by decide⟩ i)
      (CT755Cell52.leafHi ⟨153, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8391 (main, cell 52 pos 154): `deltaX > 0` on the leaf box. -/
theorem dxp_8391 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨154, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨154, by decide⟩ i)
      (CT755Cell52.leafHi ⟨154, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨154, by decide⟩ i)
      (CT755Cell52.leafHi ⟨154, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8392 (main, cell 52 pos 155): `deltaX > 0` on the leaf box. -/
theorem dxp_8392 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨155, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨155, by decide⟩ i)
      (CT755Cell52.leafHi ⟨155, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨155, by decide⟩ i)
      (CT755Cell52.leafHi ⟨155, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8393 (main, cell 52 pos 156): `deltaX > 0` on the leaf box. -/
theorem dxp_8393 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨156, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨156, by decide⟩ i)
      (CT755Cell52.leafHi ⟨156, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨156, by decide⟩ i)
      (CT755Cell52.leafHi ⟨156, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8394 (main, cell 52 pos 157): `deltaX > 0` on the leaf box. -/
theorem dxp_8394 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨157, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨157, by decide⟩ i)
      (CT755Cell52.leafHi ⟨157, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨157, by decide⟩ i)
      (CT755Cell52.leafHi ⟨157, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8395 (main, cell 52 pos 158): `deltaX > 0` on the leaf box. -/
theorem dxp_8395 (x : Fin 6 → ℝ)
    (hx : (CT755Cell52.leafB ⟨158, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell52.leafLo ⟨158, by decide⟩ i)
      (CT755Cell52.leafHi ⟨158, by decide⟩ i))
    (fun i => halfQ (CT755Cell52.leafLo ⟨158, by decide⟩ i)
      (CT755Cell52.leafHi ⟨158, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- The cell leaves as one dispatch. -/
theorem all_leaves (j : Fin 159) : ∀ x : Fin 6 → ℝ,
    (CT755Cell52.leafB j).mem x → SB755.P x := by
  intro x hx
  fin_cases j
  ·
    exact disj_s45 (by
      have h := P2Ls45B3.L8237.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨1, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨1, by decide⟩ i)
        (hx i).1)
      (dxp_8238 x hx)
      (P2LmainB186.L8238.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨2, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨2, by decide⟩ i)
        (hx i).1)
      (dxp_8239 x hx)
      (P2LmainB186.L8239.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B3.L8240.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨4, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨4, by decide⟩ i)
        (hx i).1)
      (dxp_8241 x hx)
      (P2LmainB186.L8241.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨5, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨5, by decide⟩ i)
        (hx i).1)
      (dxp_8242 x hx)
      (P2LmainB186.L8242.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B3.L8243.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨7, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨7, by decide⟩ i)
        (hx i).1)
      (dxp_8244 x hx)
      (P2LmainB186.L8244.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨8, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨8, by decide⟩ i)
        (hx i).1)
      (dxp_8245 x hx)
      (P2LmainB186.L8245.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B3.L8246.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨10, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨10, by decide⟩ i)
        (hx i).1)
      (dxp_8247 x hx)
      (P2LmainB186.L8247.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨11, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨11, by decide⟩ i)
        (hx i).1)
      (dxp_8248 x hx)
      (P2LmainB186.L8248.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B3.L8249.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨13, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨13, by decide⟩ i)
        (hx i).1)
      (dxp_8250 x hx)
      (P2LmainB186.L8250.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨14, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨14, by decide⟩ i)
        (hx i).1)
      (dxp_8251 x hx)
      (P2LmainB186.L8251.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨15, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨15, by decide⟩ i)
        (hx i).1)
      (dxp_8252 x hx)
      (P2LmainB186.L8252.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B3.L8253.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨17, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨17, by decide⟩ i)
        (hx i).1)
      (dxp_8254 x hx)
      (P2LmainB186.L8254.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨18, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨18, by decide⟩ i)
        (hx i).1)
      (dxp_8255 x hx)
      (P2LmainB186.L8255.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨19, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨19, by decide⟩ i)
        (hx i).1)
      (dxp_8256 x hx)
      (P2LmainB186.L8256.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B5.L8257.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨21, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨21, by decide⟩ i)
        (hx i).1)
      (dxp_8258 x hx)
      (P2LmainB186.L8258.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨22, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨22, by decide⟩ i)
        (hx i).1)
      (dxp_8259 x hx)
      (P2LmainB186.L8259.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨23, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨23, by decide⟩ i)
        (hx i).1)
      (dxp_8260 x hx)
      (P2LmainB186.L8260.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B5.L8261.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B5.L8262.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨26, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨26, by decide⟩ i)
        (hx i).1)
      (dxp_8263 x hx)
      (P2LmainB186.L8263.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨27, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨27, by decide⟩ i)
        (hx i).1)
      (dxp_8264 x hx)
      (P2LmainB186.L8264.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨28, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨28, by decide⟩ i)
        (hx i).1)
      (dxp_8265 x hx)
      (P2LmainB186.L8265.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B5.L8266.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B5.L8267.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨31, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨31, by decide⟩ i)
        (hx i).1)
      (dxp_8268 x hx)
      (P2LmainB186.L8268.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B5.L8269.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B5.L8270.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨34, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨34, by decide⟩ i)
        (hx i).1)
      (dxp_8271 x hx)
      (P2LmainB187.L8271.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B5.L8272.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B5.L8273.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨37, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨37, by decide⟩ i)
        (hx i).1)
      (dxp_8274 x hx)
      (P2LmainB187.L8274.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B5.L8275.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B5.L8276.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨40, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨40, by decide⟩ i)
        (hx i).1)
      (dxp_8277 x hx)
      (P2LmainB187.L8277.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B5.L8278.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨42, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨42, by decide⟩ i)
        (hx i).1)
      (dxp_8279 x hx)
      (P2LmainB187.L8279.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B5.L8280.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨44, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨44, by decide⟩ i)
        (hx i).1)
      (dxp_8281 x hx)
      (P2LmainB187.L8281.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B5.L8282.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B5.L8283.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨47, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨47, by decide⟩ i)
        (hx i).1)
      (dxp_8284 x hx)
      (P2LmainB187.L8284.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B5.L8285.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨49, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨49, by decide⟩ i)
        (hx i).1)
      (dxp_8286 x hx)
      (P2LmainB187.L8286.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨50, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨50, by decide⟩ i)
        (hx i).1)
      (dxp_8287 x hx)
      (P2LmainB187.L8287.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨51, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨51, by decide⟩ i)
        (hx i).1)
      (dxp_8288 x hx)
      (P2LmainB187.L8288.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B3.L8289.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨53, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨53, by decide⟩ i)
        (hx i).1)
      (dxp_8290 x hx)
      (P2LmainB187.L8290.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨54, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨54, by decide⟩ i)
        (hx i).1)
      (dxp_8291 x hx)
      (P2LmainB187.L8291.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨55, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨55, by decide⟩ i)
        (hx i).1)
      (dxp_8292 x hx)
      (P2LmainB187.L8292.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B3.L8293.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨57, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨57, by decide⟩ i)
        (hx i).1)
      (dxp_8294 x hx)
      (P2LmainB187.L8294.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨58, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨58, by decide⟩ i)
        (hx i).1)
      (dxp_8295 x hx)
      (P2LmainB187.L8295.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨59, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨59, by decide⟩ i)
        (hx i).1)
      (dxp_8296 x hx)
      (P2LmainB187.L8296.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B3.L8297.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨61, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨61, by decide⟩ i)
        (hx i).1)
      (dxp_8298 x hx)
      (P2LmainB187.L8298.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B3.L8299.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨63, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨63, by decide⟩ i)
        (hx i).1)
      (dxp_8300 x hx)
      (P2LmainB187.L8300.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B3.L8301.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨65, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨65, by decide⟩ i)
        (hx i).1)
      (dxp_8302 x hx)
      (P2LmainB187.L8302.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B3.L8303.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨67, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨67, by decide⟩ i)
        (hx i).1)
      (dxp_8304 x hx)
      (P2LmainB187.L8304.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B3.L8305.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨69, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨69, by decide⟩ i)
        (hx i).1)
      (dxp_8306 x hx)
      (P2LmainB187.L8306.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨70, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨70, by decide⟩ i)
        (hx i).1)
      (dxp_8307 x hx)
      (P2LmainB187.L8307.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B3.L8308.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨72, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨72, by decide⟩ i)
        (hx i).1)
      (dxp_8309 x hx)
      (P2LmainB187.L8309.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B3.L8310.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨74, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨74, by decide⟩ i)
        (hx i).1)
      (dxp_8311 x hx)
      (P2LmainB187.L8311.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨75, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨75, by decide⟩ i)
        (hx i).1)
      (dxp_8312 x hx)
      (P2LmainB187.L8312.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨76, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨76, by decide⟩ i)
        (hx i).1)
      (dxp_8313 x hx)
      (P2LmainB187.L8313.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨77, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨77, by decide⟩ i)
        (hx i).1)
      (dxp_8314 x hx)
      (P2LmainB188.L8314.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨78, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨78, by decide⟩ i)
        (hx i).1)
      (dxp_8315 x hx)
      (P2LmainB188.L8315.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨79, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨79, by decide⟩ i)
        (hx i).1)
      (dxp_8316 x hx)
      (P2LmainB188.L8316.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨80, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨80, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B7.L8317.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨81, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨81, by decide⟩ i)
        (hx i).1)
      (dxp_8318 x hx)
      (P2LmainB188.L8318.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨82, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨82, by decide⟩ i)
        (hx i).1)
      (dxp_8319 x hx)
      (P2LmainB188.L8319.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨83, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨83, by decide⟩ i)
        (hx i).1)
      (dxp_8320 x hx)
      (P2LmainB188.L8320.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨84, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨84, by decide⟩ i)
        (hx i).1)
      (dxp_8321 x hx)
      (P2LmainB188.L8321.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨85, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨85, by decide⟩ i)
        (hx i).1)
      (dxp_8322 x hx)
      (P2LmainB188.L8322.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨86, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨86, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B7.L8323.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨87, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨87, by decide⟩ i)
        (hx i).1)
      (dxp_8324 x hx)
      (P2LmainB188.L8324.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨88, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨88, by decide⟩ i)
        (hx i).1)
      (dxp_8325 x hx)
      (P2LmainB188.L8325.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨89, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨89, by decide⟩ i)
        (hx i).1)
      (dxp_8326 x hx)
      (P2LmainB188.L8326.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨90, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨90, by decide⟩ i)
        (hx i).1)
      (dxp_8327 x hx)
      (P2LmainB188.L8327.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨91, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨91, by decide⟩ i)
        (hx i).1)
      (dxp_8328 x hx)
      (P2LmainB188.L8328.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨92, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨92, by decide⟩ i)
        (hx i).1)
      (dxp_8329 x hx)
      (P2LmainB188.L8329.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨93, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨93, by decide⟩ i)
        (hx i).1)
      (dxp_8330 x hx)
      (P2LmainB188.L8330.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨94, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨94, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B7.L8331.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨95, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨95, by decide⟩ i)
        (hx i).1)
      (dxp_8332 x hx)
      (P2LmainB188.L8332.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨96, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨96, by decide⟩ i)
        (hx i).1)
      (dxp_8333 x hx)
      (P2LmainB188.L8333.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨97, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨97, by decide⟩ i)
        (hx i).1)
      (dxp_8334 x hx)
      (P2LmainB188.L8334.target_pos x hx)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨98, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨98, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B2.L8335.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨99, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨99, by decide⟩ i)
        (hx i).1)
      (dxp_8336 x hx)
      (P2LmainB188.L8336.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨100, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨100, by decide⟩ i)
        (hx i).1)
      (dxp_8337 x hx)
      (P2LmainB188.L8337.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨101, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨101, by decide⟩ i)
        (hx i).1)
      (dxp_8338 x hx)
      (P2LmainB188.L8338.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨102, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨102, by decide⟩ i)
        (hx i).1)
      (dxp_8339 x hx)
      (P2LmainB188.L8339.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨103, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨103, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B7.L8340.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨104, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨104, by decide⟩ i)
        (hx i).1)
      (dxp_8341 x hx)
      (P2LmainB188.L8341.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨105, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨105, by decide⟩ i)
        (hx i).1)
      (dxp_8342 x hx)
      (P2LmainB188.L8342.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨106, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨106, by decide⟩ i)
        (hx i).1)
      (dxp_8343 x hx)
      (P2LmainB188.L8343.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨107, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨107, by decide⟩ i)
        (hx i).1)
      (dxp_8344 x hx)
      (P2LmainB189.L8344.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨108, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨108, by decide⟩ i)
        (hx i).1)
      (dxp_8345 x hx)
      (P2LmainB189.L8345.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨109, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨109, by decide⟩ i)
        (hx i).1)
      (dxp_8346 x hx)
      (P2LmainB189.L8346.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨110, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨110, by decide⟩ i)
        (hx i).1)
      (dxp_8347 x hx)
      (P2LmainB189.L8347.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨111, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨111, by decide⟩ i)
        (hx i).1)
      (dxp_8348 x hx)
      (P2LmainB189.L8348.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨112, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨112, by decide⟩ i)
        (hx i).1)
      (dxp_8349 x hx)
      (P2LmainB189.L8349.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨113, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨113, by decide⟩ i)
        (hx i).1)
      (dxp_8350 x hx)
      (P2LmainB189.L8350.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨114, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨114, by decide⟩ i)
        (hx i).1)
      (dxp_8351 x hx)
      (P2LmainB189.L8351.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨115, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨115, by decide⟩ i)
        (hx i).1)
      (dxp_8352 x hx)
      (P2LmainB189.L8352.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨116, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨116, by decide⟩ i)
        (hx i).1)
      (dxp_8353 x hx)
      (P2LmainB189.L8353.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨117, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨117, by decide⟩ i)
        (hx i).1)
      (dxp_8354 x hx)
      (P2LmainB189.L8354.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨118, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨118, by decide⟩ i)
        (hx i).1)
      (dxp_8355 x hx)
      (P2LmainB189.L8355.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨119, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨119, by decide⟩ i)
        (hx i).1)
      (dxp_8356 x hx)
      (P2LmainB189.L8356.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨120, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨120, by decide⟩ i)
        (hx i).1)
      (dxp_8357 x hx)
      (P2LmainB189.L8357.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨121, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨121, by decide⟩ i)
        (hx i).1)
      (dxp_8358 x hx)
      (P2LmainB189.L8358.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨122, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨122, by decide⟩ i)
        (hx i).1)
      (dxp_8359 x hx)
      (P2LmainB189.L8359.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨123, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨123, by decide⟩ i)
        (hx i).1)
      (dxp_8360 x hx)
      (P2LmainB189.L8360.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨124, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨124, by decide⟩ i)
        (hx i).1)
      (dxp_8361 x hx)
      (P2LmainB189.L8361.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨125, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨125, by decide⟩ i)
        (hx i).1)
      (dxp_8362 x hx)
      (P2LmainB189.L8362.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨126, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨126, by decide⟩ i)
        (hx i).1)
      (dxp_8363 x hx)
      (P2LmainB189.L8363.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨127, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨127, by decide⟩ i)
        (hx i).1)
      (dxp_8364 x hx)
      (P2LmainB189.L8364.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨128, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨128, by decide⟩ i)
        (hx i).1)
      (dxp_8365 x hx)
      (P2LmainB189.L8365.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨129, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨129, by decide⟩ i)
        (hx i).1)
      (dxp_8366 x hx)
      (P2LmainB189.L8366.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨130, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨130, by decide⟩ i)
        (hx i).1)
      (dxp_8367 x hx)
      (P2LmainB189.L8367.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨131, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨131, by decide⟩ i)
        (hx i).1)
      (dxp_8368 x hx)
      (P2LmainB189.L8368.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨132, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨132, by decide⟩ i)
        (hx i).1)
      (dxp_8369 x hx)
      (P2LmainB190.L8369.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨133, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨133, by decide⟩ i)
        (hx i).1)
      (dxp_8370 x hx)
      (P2LmainB190.L8370.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨134, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨134, by decide⟩ i)
        (hx i).1)
      (dxp_8371 x hx)
      (P2LmainB190.L8371.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨135, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨135, by decide⟩ i)
        (hx i).1)
      (dxp_8372 x hx)
      (P2LmainB190.L8372.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨136, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨136, by decide⟩ i)
        (hx i).1)
      (dxp_8373 x hx)
      (P2LmainB190.L8373.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨137, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨137, by decide⟩ i)
        (hx i).1)
      (dxp_8374 x hx)
      (P2LmainB190.L8374.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨138, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨138, by decide⟩ i)
        (hx i).1)
      (dxp_8375 x hx)
      (P2LmainB190.L8375.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨139, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨139, by decide⟩ i)
        (hx i).1)
      (dxp_8376 x hx)
      (P2LmainB190.L8376.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨140, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨140, by decide⟩ i)
        (hx i).1)
      (dxp_8377 x hx)
      (P2LmainB190.L8377.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨141, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨141, by decide⟩ i)
        (hx i).1)
      (dxp_8378 x hx)
      (P2LmainB190.L8378.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨142, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨142, by decide⟩ i)
        (hx i).1)
      (dxp_8379 x hx)
      (P2LmainB190.L8379.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨143, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨143, by decide⟩ i)
        (hx i).1)
      (dxp_8380 x hx)
      (P2LmainB190.L8380.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨144, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨144, by decide⟩ i)
        (hx i).1)
      (dxp_8381 x hx)
      (P2LmainB190.L8381.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨145, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨145, by decide⟩ i)
        (hx i).1)
      (dxp_8382 x hx)
      (P2LmainB190.L8382.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨146, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨146, by decide⟩ i)
        (hx i).1)
      (dxp_8383 x hx)
      (P2LmainB190.L8383.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨147, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨147, by decide⟩ i)
        (hx i).1)
      (dxp_8384 x hx)
      (P2LmainB190.L8384.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨148, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨148, by decide⟩ i)
        (hx i).1)
      (dxp_8385 x hx)
      (P2LmainB190.L8385.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨149, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨149, by decide⟩ i)
        (hx i).1)
      (dxp_8386 x hx)
      (P2LmainB190.L8386.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨150, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨150, by decide⟩ i)
        (hx i).1)
      (dxp_8387 x hx)
      (P2LmainB190.L8387.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨151, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨151, by decide⟩ i)
        (hx i).1)
      (dxp_8388 x hx)
      (P2LmainB190.L8388.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨152, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨152, by decide⟩ i)
        (hx i).1)
      (dxp_8389 x hx)
      (P2LmainB190.L8389.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨153, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨153, by decide⟩ i)
        (hx i).1)
      (dxp_8390 x hx)
      (P2LmainB190.L8390.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨154, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨154, by decide⟩ i)
        (hx i).1)
      (dxp_8391 x hx)
      (P2LmainB190.L8391.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨155, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨155, by decide⟩ i)
        (hx i).1)
      (dxp_8392 x hx)
      (P2LmainB190.L8392.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨156, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨156, by decide⟩ i)
        (hx i).1)
      (dxp_8393 x hx)
      (P2LmainB190.L8393.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨157, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨157, by decide⟩ i)
        (hx i).1)
      (dxp_8394 x hx)
      (P2LmainB191.L8394.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell52.leafLo ⟨158, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨158, by decide⟩ i)
        (hx i).1)
      (dxp_8395 x hx)
      (P2LmainB191.L8395.target_pos x hx)

/-- **Cell cover**: the whole cell box satisfies the cover predicate. -/
theorem cell_cover (x : Fin 6 → ℝ) (hx : (SB755.cellBox 52).mem x) :
    SB755.P x :=
  CT755Cell52.coverTree_covers (fun j => all_leaves j) x hx

end

#print axioms cell_cover

end RT755Cell52
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
