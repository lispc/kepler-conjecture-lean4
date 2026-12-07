/-
P2RT24 — lane `t11-222-land-w1` (2026-12-06).

Cell 24: 244 leaves (main:119, c126:4, c135:74, s45:19, s56:28).
Per-leaf disjunct dispatch + the cell cover through `CT755Cell24.coverTree`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.DeltaXTaylor
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Disj
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc126B3
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc135B8
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc135B9
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB79
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB80
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB81
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB82
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB83
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB84
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Ls45B1
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Ls45B2
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Ls56B2
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Ls56B3

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot755
namespace RT755Cell24

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero toQ_lt toQ_dZero)

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section

/-- Every cell leaf box has a strictly positive lower corner. -/
theorem leafLo_pos (j : Fin 244) (i : Fin 6) :
    (0 : ℚ) < ((CT755Cell24.leafLo j i).toQ) := by
  have h : (dZero.lt (CT755Cell24.leafLo j i)) = true := by
    revert j i
    decide +kernel
  have h2 := (toQ_lt dZero (CT755Cell24.leafLo j i)).mp h
  rwa [toQ_dZero] at h2

/-- Leaf 4077 (main, cell 24 pos 1): `deltaX > 0` on the leaf box. -/
theorem dxp_4077 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨1, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨1, by decide⟩ i)
      (CT755Cell24.leafHi ⟨1, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨1, by decide⟩ i)
      (CT755Cell24.leafHi ⟨1, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4079 (main, cell 24 pos 3): `deltaX > 0` on the leaf box. -/
theorem dxp_4079 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨3, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨3, by decide⟩ i)
      (CT755Cell24.leafHi ⟨3, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨3, by decide⟩ i)
      (CT755Cell24.leafHi ⟨3, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4082 (main, cell 24 pos 6): `deltaX > 0` on the leaf box. -/
theorem dxp_4082 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨6, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨6, by decide⟩ i)
      (CT755Cell24.leafHi ⟨6, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨6, by decide⟩ i)
      (CT755Cell24.leafHi ⟨6, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4084 (main, cell 24 pos 8): `deltaX > 0` on the leaf box. -/
theorem dxp_4084 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨8, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨8, by decide⟩ i)
      (CT755Cell24.leafHi ⟨8, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨8, by decide⟩ i)
      (CT755Cell24.leafHi ⟨8, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4086 (main, cell 24 pos 10): `deltaX > 0` on the leaf box. -/
theorem dxp_4086 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨10, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨10, by decide⟩ i)
      (CT755Cell24.leafHi ⟨10, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨10, by decide⟩ i)
      (CT755Cell24.leafHi ⟨10, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4087 (main, cell 24 pos 11): `deltaX > 0` on the leaf box. -/
theorem dxp_4087 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨11, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨11, by decide⟩ i)
      (CT755Cell24.leafHi ⟨11, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨11, by decide⟩ i)
      (CT755Cell24.leafHi ⟨11, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4088 (main, cell 24 pos 12): `deltaX > 0` on the leaf box. -/
theorem dxp_4088 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨12, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨12, by decide⟩ i)
      (CT755Cell24.leafHi ⟨12, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨12, by decide⟩ i)
      (CT755Cell24.leafHi ⟨12, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4089 (main, cell 24 pos 13): `deltaX > 0` on the leaf box. -/
theorem dxp_4089 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨13, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨13, by decide⟩ i)
      (CT755Cell24.leafHi ⟨13, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨13, by decide⟩ i)
      (CT755Cell24.leafHi ⟨13, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4090 (main, cell 24 pos 14): `deltaX > 0` on the leaf box. -/
theorem dxp_4090 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨14, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨14, by decide⟩ i)
      (CT755Cell24.leafHi ⟨14, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨14, by decide⟩ i)
      (CT755Cell24.leafHi ⟨14, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4091 (main, cell 24 pos 15): `deltaX > 0` on the leaf box. -/
theorem dxp_4091 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨15, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨15, by decide⟩ i)
      (CT755Cell24.leafHi ⟨15, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨15, by decide⟩ i)
      (CT755Cell24.leafHi ⟨15, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4093 (main, cell 24 pos 17): `deltaX > 0` on the leaf box. -/
theorem dxp_4093 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨17, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨17, by decide⟩ i)
      (CT755Cell24.leafHi ⟨17, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨17, by decide⟩ i)
      (CT755Cell24.leafHi ⟨17, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4094 (main, cell 24 pos 18): `deltaX > 0` on the leaf box. -/
theorem dxp_4094 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨18, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨18, by decide⟩ i)
      (CT755Cell24.leafHi ⟨18, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨18, by decide⟩ i)
      (CT755Cell24.leafHi ⟨18, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4096 (main, cell 24 pos 20): `deltaX > 0` on the leaf box. -/
theorem dxp_4096 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨20, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨20, by decide⟩ i)
      (CT755Cell24.leafHi ⟨20, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨20, by decide⟩ i)
      (CT755Cell24.leafHi ⟨20, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4097 (main, cell 24 pos 21): `deltaX > 0` on the leaf box. -/
theorem dxp_4097 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨21, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨21, by decide⟩ i)
      (CT755Cell24.leafHi ⟨21, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨21, by decide⟩ i)
      (CT755Cell24.leafHi ⟨21, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4098 (main, cell 24 pos 22): `deltaX > 0` on the leaf box. -/
theorem dxp_4098 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨22, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨22, by decide⟩ i)
      (CT755Cell24.leafHi ⟨22, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨22, by decide⟩ i)
      (CT755Cell24.leafHi ⟨22, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4099 (main, cell 24 pos 23): `deltaX > 0` on the leaf box. -/
theorem dxp_4099 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨23, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨23, by decide⟩ i)
      (CT755Cell24.leafHi ⟨23, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨23, by decide⟩ i)
      (CT755Cell24.leafHi ⟨23, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4100 (main, cell 24 pos 24): `deltaX > 0` on the leaf box. -/
theorem dxp_4100 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨24, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨24, by decide⟩ i)
      (CT755Cell24.leafHi ⟨24, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨24, by decide⟩ i)
      (CT755Cell24.leafHi ⟨24, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4101 (main, cell 24 pos 25): `deltaX > 0` on the leaf box. -/
theorem dxp_4101 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨25, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨25, by decide⟩ i)
      (CT755Cell24.leafHi ⟨25, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨25, by decide⟩ i)
      (CT755Cell24.leafHi ⟨25, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4102 (main, cell 24 pos 26): `deltaX > 0` on the leaf box. -/
theorem dxp_4102 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨26, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨26, by decide⟩ i)
      (CT755Cell24.leafHi ⟨26, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨26, by decide⟩ i)
      (CT755Cell24.leafHi ⟨26, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4103 (main, cell 24 pos 27): `deltaX > 0` on the leaf box. -/
theorem dxp_4103 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨27, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨27, by decide⟩ i)
      (CT755Cell24.leafHi ⟨27, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨27, by decide⟩ i)
      (CT755Cell24.leafHi ⟨27, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4104 (main, cell 24 pos 28): `deltaX > 0` on the leaf box. -/
theorem dxp_4104 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨28, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨28, by decide⟩ i)
      (CT755Cell24.leafHi ⟨28, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨28, by decide⟩ i)
      (CT755Cell24.leafHi ⟨28, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4110 (main, cell 24 pos 34): `deltaX > 0` on the leaf box. -/
theorem dxp_4110 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨34, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨34, by decide⟩ i)
      (CT755Cell24.leafHi ⟨34, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨34, by decide⟩ i)
      (CT755Cell24.leafHi ⟨34, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4113 (main, cell 24 pos 37): `deltaX > 0` on the leaf box. -/
theorem dxp_4113 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨37, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨37, by decide⟩ i)
      (CT755Cell24.leafHi ⟨37, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨37, by decide⟩ i)
      (CT755Cell24.leafHi ⟨37, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4114 (main, cell 24 pos 38): `deltaX > 0` on the leaf box. -/
theorem dxp_4114 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨38, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨38, by decide⟩ i)
      (CT755Cell24.leafHi ⟨38, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨38, by decide⟩ i)
      (CT755Cell24.leafHi ⟨38, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4120 (main, cell 24 pos 44): `deltaX > 0` on the leaf box. -/
theorem dxp_4120 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨44, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨44, by decide⟩ i)
      (CT755Cell24.leafHi ⟨44, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨44, by decide⟩ i)
      (CT755Cell24.leafHi ⟨44, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4121 (main, cell 24 pos 45): `deltaX > 0` on the leaf box. -/
theorem dxp_4121 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨45, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨45, by decide⟩ i)
      (CT755Cell24.leafHi ⟨45, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨45, by decide⟩ i)
      (CT755Cell24.leafHi ⟨45, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4123 (main, cell 24 pos 47): `deltaX > 0` on the leaf box. -/
theorem dxp_4123 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨47, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨47, by decide⟩ i)
      (CT755Cell24.leafHi ⟨47, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨47, by decide⟩ i)
      (CT755Cell24.leafHi ⟨47, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4126 (main, cell 24 pos 50): `deltaX > 0` on the leaf box. -/
theorem dxp_4126 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨50, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨50, by decide⟩ i)
      (CT755Cell24.leafHi ⟨50, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨50, by decide⟩ i)
      (CT755Cell24.leafHi ⟨50, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4127 (main, cell 24 pos 51): `deltaX > 0` on the leaf box. -/
theorem dxp_4127 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨51, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨51, by decide⟩ i)
      (CT755Cell24.leafHi ⟨51, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨51, by decide⟩ i)
      (CT755Cell24.leafHi ⟨51, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4129 (main, cell 24 pos 53): `deltaX > 0` on the leaf box. -/
theorem dxp_4129 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨53, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨53, by decide⟩ i)
      (CT755Cell24.leafHi ⟨53, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨53, by decide⟩ i)
      (CT755Cell24.leafHi ⟨53, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4130 (main, cell 24 pos 54): `deltaX > 0` on the leaf box. -/
theorem dxp_4130 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨54, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨54, by decide⟩ i)
      (CT755Cell24.leafHi ⟨54, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨54, by decide⟩ i)
      (CT755Cell24.leafHi ⟨54, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4131 (main, cell 24 pos 55): `deltaX > 0` on the leaf box. -/
theorem dxp_4131 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨55, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨55, by decide⟩ i)
      (CT755Cell24.leafHi ⟨55, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨55, by decide⟩ i)
      (CT755Cell24.leafHi ⟨55, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4132 (main, cell 24 pos 56): `deltaX > 0` on the leaf box. -/
theorem dxp_4132 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨56, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨56, by decide⟩ i)
      (CT755Cell24.leafHi ⟨56, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨56, by decide⟩ i)
      (CT755Cell24.leafHi ⟨56, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4134 (main, cell 24 pos 58): `deltaX > 0` on the leaf box. -/
theorem dxp_4134 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨58, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨58, by decide⟩ i)
      (CT755Cell24.leafHi ⟨58, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨58, by decide⟩ i)
      (CT755Cell24.leafHi ⟨58, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4135 (main, cell 24 pos 59): `deltaX > 0` on the leaf box. -/
theorem dxp_4135 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨59, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨59, by decide⟩ i)
      (CT755Cell24.leafHi ⟨59, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨59, by decide⟩ i)
      (CT755Cell24.leafHi ⟨59, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4137 (main, cell 24 pos 61): `deltaX > 0` on the leaf box. -/
theorem dxp_4137 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨61, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨61, by decide⟩ i)
      (CT755Cell24.leafHi ⟨61, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨61, by decide⟩ i)
      (CT755Cell24.leafHi ⟨61, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4139 (main, cell 24 pos 63): `deltaX > 0` on the leaf box. -/
theorem dxp_4139 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨63, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨63, by decide⟩ i)
      (CT755Cell24.leafHi ⟨63, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨63, by decide⟩ i)
      (CT755Cell24.leafHi ⟨63, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4142 (main, cell 24 pos 66): `deltaX > 0` on the leaf box. -/
theorem dxp_4142 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨66, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨66, by decide⟩ i)
      (CT755Cell24.leafHi ⟨66, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨66, by decide⟩ i)
      (CT755Cell24.leafHi ⟨66, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4144 (main, cell 24 pos 68): `deltaX > 0` on the leaf box. -/
theorem dxp_4144 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨68, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨68, by decide⟩ i)
      (CT755Cell24.leafHi ⟨68, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨68, by decide⟩ i)
      (CT755Cell24.leafHi ⟨68, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4146 (main, cell 24 pos 70): `deltaX > 0` on the leaf box. -/
theorem dxp_4146 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨70, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨70, by decide⟩ i)
      (CT755Cell24.leafHi ⟨70, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨70, by decide⟩ i)
      (CT755Cell24.leafHi ⟨70, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4147 (main, cell 24 pos 71): `deltaX > 0` on the leaf box. -/
theorem dxp_4147 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨71, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨71, by decide⟩ i)
      (CT755Cell24.leafHi ⟨71, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨71, by decide⟩ i)
      (CT755Cell24.leafHi ⟨71, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4149 (main, cell 24 pos 73): `deltaX > 0` on the leaf box. -/
theorem dxp_4149 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨73, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨73, by decide⟩ i)
      (CT755Cell24.leafHi ⟨73, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨73, by decide⟩ i)
      (CT755Cell24.leafHi ⟨73, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4151 (main, cell 24 pos 75): `deltaX > 0` on the leaf box. -/
theorem dxp_4151 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨75, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨75, by decide⟩ i)
      (CT755Cell24.leafHi ⟨75, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨75, by decide⟩ i)
      (CT755Cell24.leafHi ⟨75, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4153 (main, cell 24 pos 77): `deltaX > 0` on the leaf box. -/
theorem dxp_4153 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨77, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨77, by decide⟩ i)
      (CT755Cell24.leafHi ⟨77, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨77, by decide⟩ i)
      (CT755Cell24.leafHi ⟨77, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4154 (main, cell 24 pos 78): `deltaX > 0` on the leaf box. -/
theorem dxp_4154 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨78, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨78, by decide⟩ i)
      (CT755Cell24.leafHi ⟨78, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨78, by decide⟩ i)
      (CT755Cell24.leafHi ⟨78, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4155 (main, cell 24 pos 79): `deltaX > 0` on the leaf box. -/
theorem dxp_4155 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨79, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨79, by decide⟩ i)
      (CT755Cell24.leafHi ⟨79, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨79, by decide⟩ i)
      (CT755Cell24.leafHi ⟨79, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4157 (main, cell 24 pos 81): `deltaX > 0` on the leaf box. -/
theorem dxp_4157 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨81, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨81, by decide⟩ i)
      (CT755Cell24.leafHi ⟨81, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨81, by decide⟩ i)
      (CT755Cell24.leafHi ⟨81, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4160 (main, cell 24 pos 84): `deltaX > 0` on the leaf box. -/
theorem dxp_4160 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨84, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨84, by decide⟩ i)
      (CT755Cell24.leafHi ⟨84, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨84, by decide⟩ i)
      (CT755Cell24.leafHi ⟨84, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4162 (main, cell 24 pos 86): `deltaX > 0` on the leaf box. -/
theorem dxp_4162 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨86, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨86, by decide⟩ i)
      (CT755Cell24.leafHi ⟨86, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨86, by decide⟩ i)
      (CT755Cell24.leafHi ⟨86, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4165 (main, cell 24 pos 89): `deltaX > 0` on the leaf box. -/
theorem dxp_4165 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨89, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨89, by decide⟩ i)
      (CT755Cell24.leafHi ⟨89, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨89, by decide⟩ i)
      (CT755Cell24.leafHi ⟨89, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4167 (main, cell 24 pos 91): `deltaX > 0` on the leaf box. -/
theorem dxp_4167 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨91, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨91, by decide⟩ i)
      (CT755Cell24.leafHi ⟨91, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨91, by decide⟩ i)
      (CT755Cell24.leafHi ⟨91, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4170 (main, cell 24 pos 94): `deltaX > 0` on the leaf box. -/
theorem dxp_4170 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨94, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨94, by decide⟩ i)
      (CT755Cell24.leafHi ⟨94, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨94, by decide⟩ i)
      (CT755Cell24.leafHi ⟨94, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4172 (main, cell 24 pos 96): `deltaX > 0` on the leaf box. -/
theorem dxp_4172 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨96, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨96, by decide⟩ i)
      (CT755Cell24.leafHi ⟨96, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨96, by decide⟩ i)
      (CT755Cell24.leafHi ⟨96, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4175 (main, cell 24 pos 99): `deltaX > 0` on the leaf box. -/
theorem dxp_4175 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨99, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨99, by decide⟩ i)
      (CT755Cell24.leafHi ⟨99, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨99, by decide⟩ i)
      (CT755Cell24.leafHi ⟨99, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4177 (main, cell 24 pos 101): `deltaX > 0` on the leaf box. -/
theorem dxp_4177 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨101, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨101, by decide⟩ i)
      (CT755Cell24.leafHi ⟨101, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨101, by decide⟩ i)
      (CT755Cell24.leafHi ⟨101, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4180 (main, cell 24 pos 104): `deltaX > 0` on the leaf box. -/
theorem dxp_4180 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨104, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨104, by decide⟩ i)
      (CT755Cell24.leafHi ⟨104, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨104, by decide⟩ i)
      (CT755Cell24.leafHi ⟨104, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4182 (main, cell 24 pos 106): `deltaX > 0` on the leaf box. -/
theorem dxp_4182 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨106, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨106, by decide⟩ i)
      (CT755Cell24.leafHi ⟨106, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨106, by decide⟩ i)
      (CT755Cell24.leafHi ⟨106, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4184 (main, cell 24 pos 108): `deltaX > 0` on the leaf box. -/
theorem dxp_4184 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨108, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨108, by decide⟩ i)
      (CT755Cell24.leafHi ⟨108, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨108, by decide⟩ i)
      (CT755Cell24.leafHi ⟨108, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4185 (main, cell 24 pos 109): `deltaX > 0` on the leaf box. -/
theorem dxp_4185 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨109, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨109, by decide⟩ i)
      (CT755Cell24.leafHi ⟨109, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨109, by decide⟩ i)
      (CT755Cell24.leafHi ⟨109, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4186 (main, cell 24 pos 110): `deltaX > 0` on the leaf box. -/
theorem dxp_4186 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨110, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨110, by decide⟩ i)
      (CT755Cell24.leafHi ⟨110, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨110, by decide⟩ i)
      (CT755Cell24.leafHi ⟨110, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4187 (main, cell 24 pos 111): `deltaX > 0` on the leaf box. -/
theorem dxp_4187 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨111, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨111, by decide⟩ i)
      (CT755Cell24.leafHi ⟨111, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨111, by decide⟩ i)
      (CT755Cell24.leafHi ⟨111, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4189 (main, cell 24 pos 113): `deltaX > 0` on the leaf box. -/
theorem dxp_4189 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨113, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨113, by decide⟩ i)
      (CT755Cell24.leafHi ⟨113, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨113, by decide⟩ i)
      (CT755Cell24.leafHi ⟨113, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4191 (main, cell 24 pos 115): `deltaX > 0` on the leaf box. -/
theorem dxp_4191 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨115, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨115, by decide⟩ i)
      (CT755Cell24.leafHi ⟨115, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨115, by decide⟩ i)
      (CT755Cell24.leafHi ⟨115, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4194 (main, cell 24 pos 118): `deltaX > 0` on the leaf box. -/
theorem dxp_4194 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨118, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨118, by decide⟩ i)
      (CT755Cell24.leafHi ⟨118, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨118, by decide⟩ i)
      (CT755Cell24.leafHi ⟨118, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4198 (main, cell 24 pos 122): `deltaX > 0` on the leaf box. -/
theorem dxp_4198 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨122, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨122, by decide⟩ i)
      (CT755Cell24.leafHi ⟨122, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨122, by decide⟩ i)
      (CT755Cell24.leafHi ⟨122, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4200 (main, cell 24 pos 124): `deltaX > 0` on the leaf box. -/
theorem dxp_4200 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨124, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨124, by decide⟩ i)
      (CT755Cell24.leafHi ⟨124, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨124, by decide⟩ i)
      (CT755Cell24.leafHi ⟨124, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4201 (main, cell 24 pos 125): `deltaX > 0` on the leaf box. -/
theorem dxp_4201 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨125, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨125, by decide⟩ i)
      (CT755Cell24.leafHi ⟨125, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨125, by decide⟩ i)
      (CT755Cell24.leafHi ⟨125, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4205 (main, cell 24 pos 129): `deltaX > 0` on the leaf box. -/
theorem dxp_4205 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨129, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨129, by decide⟩ i)
      (CT755Cell24.leafHi ⟨129, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨129, by decide⟩ i)
      (CT755Cell24.leafHi ⟨129, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4208 (main, cell 24 pos 132): `deltaX > 0` on the leaf box. -/
theorem dxp_4208 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨132, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨132, by decide⟩ i)
      (CT755Cell24.leafHi ⟨132, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨132, by decide⟩ i)
      (CT755Cell24.leafHi ⟨132, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4211 (main, cell 24 pos 135): `deltaX > 0` on the leaf box. -/
theorem dxp_4211 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨135, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨135, by decide⟩ i)
      (CT755Cell24.leafHi ⟨135, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨135, by decide⟩ i)
      (CT755Cell24.leafHi ⟨135, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4213 (main, cell 24 pos 137): `deltaX > 0` on the leaf box. -/
theorem dxp_4213 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨137, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨137, by decide⟩ i)
      (CT755Cell24.leafHi ⟨137, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨137, by decide⟩ i)
      (CT755Cell24.leafHi ⟨137, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4214 (main, cell 24 pos 138): `deltaX > 0` on the leaf box. -/
theorem dxp_4214 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨138, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨138, by decide⟩ i)
      (CT755Cell24.leafHi ⟨138, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨138, by decide⟩ i)
      (CT755Cell24.leafHi ⟨138, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4216 (main, cell 24 pos 140): `deltaX > 0` on the leaf box. -/
theorem dxp_4216 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨140, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨140, by decide⟩ i)
      (CT755Cell24.leafHi ⟨140, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨140, by decide⟩ i)
      (CT755Cell24.leafHi ⟨140, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4217 (main, cell 24 pos 141): `deltaX > 0` on the leaf box. -/
theorem dxp_4217 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨141, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨141, by decide⟩ i)
      (CT755Cell24.leafHi ⟨141, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨141, by decide⟩ i)
      (CT755Cell24.leafHi ⟨141, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4219 (main, cell 24 pos 143): `deltaX > 0` on the leaf box. -/
theorem dxp_4219 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨143, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨143, by decide⟩ i)
      (CT755Cell24.leafHi ⟨143, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨143, by decide⟩ i)
      (CT755Cell24.leafHi ⟨143, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4225 (main, cell 24 pos 149): `deltaX > 0` on the leaf box. -/
theorem dxp_4225 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨149, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨149, by decide⟩ i)
      (CT755Cell24.leafHi ⟨149, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨149, by decide⟩ i)
      (CT755Cell24.leafHi ⟨149, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4226 (main, cell 24 pos 150): `deltaX > 0` on the leaf box. -/
theorem dxp_4226 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨150, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨150, by decide⟩ i)
      (CT755Cell24.leafHi ⟨150, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨150, by decide⟩ i)
      (CT755Cell24.leafHi ⟨150, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4229 (main, cell 24 pos 153): `deltaX > 0` on the leaf box. -/
theorem dxp_4229 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨153, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨153, by decide⟩ i)
      (CT755Cell24.leafHi ⟨153, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨153, by decide⟩ i)
      (CT755Cell24.leafHi ⟨153, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4230 (main, cell 24 pos 154): `deltaX > 0` on the leaf box. -/
theorem dxp_4230 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨154, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨154, by decide⟩ i)
      (CT755Cell24.leafHi ⟨154, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨154, by decide⟩ i)
      (CT755Cell24.leafHi ⟨154, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4237 (main, cell 24 pos 161): `deltaX > 0` on the leaf box. -/
theorem dxp_4237 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨161, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨161, by decide⟩ i)
      (CT755Cell24.leafHi ⟨161, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨161, by decide⟩ i)
      (CT755Cell24.leafHi ⟨161, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4239 (main, cell 24 pos 163): `deltaX > 0` on the leaf box. -/
theorem dxp_4239 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨163, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨163, by decide⟩ i)
      (CT755Cell24.leafHi ⟨163, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨163, by decide⟩ i)
      (CT755Cell24.leafHi ⟨163, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4241 (main, cell 24 pos 165): `deltaX > 0` on the leaf box. -/
theorem dxp_4241 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨165, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨165, by decide⟩ i)
      (CT755Cell24.leafHi ⟨165, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨165, by decide⟩ i)
      (CT755Cell24.leafHi ⟨165, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4242 (main, cell 24 pos 166): `deltaX > 0` on the leaf box. -/
theorem dxp_4242 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨166, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨166, by decide⟩ i)
      (CT755Cell24.leafHi ⟨166, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨166, by decide⟩ i)
      (CT755Cell24.leafHi ⟨166, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4245 (main, cell 24 pos 169): `deltaX > 0` on the leaf box. -/
theorem dxp_4245 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨169, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨169, by decide⟩ i)
      (CT755Cell24.leafHi ⟨169, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨169, by decide⟩ i)
      (CT755Cell24.leafHi ⟨169, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4246 (main, cell 24 pos 170): `deltaX > 0` on the leaf box. -/
theorem dxp_4246 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨170, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨170, by decide⟩ i)
      (CT755Cell24.leafHi ⟨170, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨170, by decide⟩ i)
      (CT755Cell24.leafHi ⟨170, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4248 (main, cell 24 pos 172): `deltaX > 0` on the leaf box. -/
theorem dxp_4248 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨172, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨172, by decide⟩ i)
      (CT755Cell24.leafHi ⟨172, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨172, by decide⟩ i)
      (CT755Cell24.leafHi ⟨172, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4249 (main, cell 24 pos 173): `deltaX > 0` on the leaf box. -/
theorem dxp_4249 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨173, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨173, by decide⟩ i)
      (CT755Cell24.leafHi ⟨173, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨173, by decide⟩ i)
      (CT755Cell24.leafHi ⟨173, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4251 (main, cell 24 pos 175): `deltaX > 0` on the leaf box. -/
theorem dxp_4251 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨175, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨175, by decide⟩ i)
      (CT755Cell24.leafHi ⟨175, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨175, by decide⟩ i)
      (CT755Cell24.leafHi ⟨175, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4253 (main, cell 24 pos 177): `deltaX > 0` on the leaf box. -/
theorem dxp_4253 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨177, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨177, by decide⟩ i)
      (CT755Cell24.leafHi ⟨177, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨177, by decide⟩ i)
      (CT755Cell24.leafHi ⟨177, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4254 (main, cell 24 pos 178): `deltaX > 0` on the leaf box. -/
theorem dxp_4254 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨178, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨178, by decide⟩ i)
      (CT755Cell24.leafHi ⟨178, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨178, by decide⟩ i)
      (CT755Cell24.leafHi ⟨178, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4258 (main, cell 24 pos 182): `deltaX > 0` on the leaf box. -/
theorem dxp_4258 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨182, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨182, by decide⟩ i)
      (CT755Cell24.leafHi ⟨182, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨182, by decide⟩ i)
      (CT755Cell24.leafHi ⟨182, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4262 (main, cell 24 pos 186): `deltaX > 0` on the leaf box. -/
theorem dxp_4262 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨186, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨186, by decide⟩ i)
      (CT755Cell24.leafHi ⟨186, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨186, by decide⟩ i)
      (CT755Cell24.leafHi ⟨186, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4267 (main, cell 24 pos 191): `deltaX > 0` on the leaf box. -/
theorem dxp_4267 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨191, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨191, by decide⟩ i)
      (CT755Cell24.leafHi ⟨191, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨191, by decide⟩ i)
      (CT755Cell24.leafHi ⟨191, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4270 (main, cell 24 pos 194): `deltaX > 0` on the leaf box. -/
theorem dxp_4270 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨194, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨194, by decide⟩ i)
      (CT755Cell24.leafHi ⟨194, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨194, by decide⟩ i)
      (CT755Cell24.leafHi ⟨194, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4272 (main, cell 24 pos 196): `deltaX > 0` on the leaf box. -/
theorem dxp_4272 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨196, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨196, by decide⟩ i)
      (CT755Cell24.leafHi ⟨196, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨196, by decide⟩ i)
      (CT755Cell24.leafHi ⟨196, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4275 (main, cell 24 pos 199): `deltaX > 0` on the leaf box. -/
theorem dxp_4275 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨199, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨199, by decide⟩ i)
      (CT755Cell24.leafHi ⟨199, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨199, by decide⟩ i)
      (CT755Cell24.leafHi ⟨199, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4278 (main, cell 24 pos 202): `deltaX > 0` on the leaf box. -/
theorem dxp_4278 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨202, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨202, by decide⟩ i)
      (CT755Cell24.leafHi ⟨202, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨202, by decide⟩ i)
      (CT755Cell24.leafHi ⟨202, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4280 (main, cell 24 pos 204): `deltaX > 0` on the leaf box. -/
theorem dxp_4280 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨204, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨204, by decide⟩ i)
      (CT755Cell24.leafHi ⟨204, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨204, by decide⟩ i)
      (CT755Cell24.leafHi ⟨204, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4283 (main, cell 24 pos 207): `deltaX > 0` on the leaf box. -/
theorem dxp_4283 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨207, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨207, by decide⟩ i)
      (CT755Cell24.leafHi ⟨207, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨207, by decide⟩ i)
      (CT755Cell24.leafHi ⟨207, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4285 (main, cell 24 pos 209): `deltaX > 0` on the leaf box. -/
theorem dxp_4285 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨209, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨209, by decide⟩ i)
      (CT755Cell24.leafHi ⟨209, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨209, by decide⟩ i)
      (CT755Cell24.leafHi ⟨209, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4288 (main, cell 24 pos 212): `deltaX > 0` on the leaf box. -/
theorem dxp_4288 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨212, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨212, by decide⟩ i)
      (CT755Cell24.leafHi ⟨212, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨212, by decide⟩ i)
      (CT755Cell24.leafHi ⟨212, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4289 (main, cell 24 pos 213): `deltaX > 0` on the leaf box. -/
theorem dxp_4289 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨213, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨213, by decide⟩ i)
      (CT755Cell24.leafHi ⟨213, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨213, by decide⟩ i)
      (CT755Cell24.leafHi ⟨213, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4291 (main, cell 24 pos 215): `deltaX > 0` on the leaf box. -/
theorem dxp_4291 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨215, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨215, by decide⟩ i)
      (CT755Cell24.leafHi ⟨215, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨215, by decide⟩ i)
      (CT755Cell24.leafHi ⟨215, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4293 (main, cell 24 pos 217): `deltaX > 0` on the leaf box. -/
theorem dxp_4293 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨217, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨217, by decide⟩ i)
      (CT755Cell24.leafHi ⟨217, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨217, by decide⟩ i)
      (CT755Cell24.leafHi ⟨217, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4296 (main, cell 24 pos 220): `deltaX > 0` on the leaf box. -/
theorem dxp_4296 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨220, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨220, by decide⟩ i)
      (CT755Cell24.leafHi ⟨220, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨220, by decide⟩ i)
      (CT755Cell24.leafHi ⟨220, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4298 (main, cell 24 pos 222): `deltaX > 0` on the leaf box. -/
theorem dxp_4298 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨222, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨222, by decide⟩ i)
      (CT755Cell24.leafHi ⟨222, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨222, by decide⟩ i)
      (CT755Cell24.leafHi ⟨222, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4301 (main, cell 24 pos 225): `deltaX > 0` on the leaf box. -/
theorem dxp_4301 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨225, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨225, by decide⟩ i)
      (CT755Cell24.leafHi ⟨225, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨225, by decide⟩ i)
      (CT755Cell24.leafHi ⟨225, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4303 (main, cell 24 pos 227): `deltaX > 0` on the leaf box. -/
theorem dxp_4303 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨227, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨227, by decide⟩ i)
      (CT755Cell24.leafHi ⟨227, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨227, by decide⟩ i)
      (CT755Cell24.leafHi ⟨227, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4305 (main, cell 24 pos 229): `deltaX > 0` on the leaf box. -/
theorem dxp_4305 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨229, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨229, by decide⟩ i)
      (CT755Cell24.leafHi ⟨229, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨229, by decide⟩ i)
      (CT755Cell24.leafHi ⟨229, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4306 (main, cell 24 pos 230): `deltaX > 0` on the leaf box. -/
theorem dxp_4306 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨230, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨230, by decide⟩ i)
      (CT755Cell24.leafHi ⟨230, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨230, by decide⟩ i)
      (CT755Cell24.leafHi ⟨230, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4307 (main, cell 24 pos 231): `deltaX > 0` on the leaf box. -/
theorem dxp_4307 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨231, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨231, by decide⟩ i)
      (CT755Cell24.leafHi ⟨231, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨231, by decide⟩ i)
      (CT755Cell24.leafHi ⟨231, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4308 (main, cell 24 pos 232): `deltaX > 0` on the leaf box. -/
theorem dxp_4308 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨232, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨232, by decide⟩ i)
      (CT755Cell24.leafHi ⟨232, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨232, by decide⟩ i)
      (CT755Cell24.leafHi ⟨232, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4309 (main, cell 24 pos 233): `deltaX > 0` on the leaf box. -/
theorem dxp_4309 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨233, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨233, by decide⟩ i)
      (CT755Cell24.leafHi ⟨233, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨233, by decide⟩ i)
      (CT755Cell24.leafHi ⟨233, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4311 (main, cell 24 pos 235): `deltaX > 0` on the leaf box. -/
theorem dxp_4311 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨235, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨235, by decide⟩ i)
      (CT755Cell24.leafHi ⟨235, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨235, by decide⟩ i)
      (CT755Cell24.leafHi ⟨235, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4312 (main, cell 24 pos 236): `deltaX > 0` on the leaf box. -/
theorem dxp_4312 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨236, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨236, by decide⟩ i)
      (CT755Cell24.leafHi ⟨236, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨236, by decide⟩ i)
      (CT755Cell24.leafHi ⟨236, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4313 (main, cell 24 pos 237): `deltaX > 0` on the leaf box. -/
theorem dxp_4313 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨237, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨237, by decide⟩ i)
      (CT755Cell24.leafHi ⟨237, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨237, by decide⟩ i)
      (CT755Cell24.leafHi ⟨237, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4315 (main, cell 24 pos 239): `deltaX > 0` on the leaf box. -/
theorem dxp_4315 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨239, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨239, by decide⟩ i)
      (CT755Cell24.leafHi ⟨239, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨239, by decide⟩ i)
      (CT755Cell24.leafHi ⟨239, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4317 (main, cell 24 pos 241): `deltaX > 0` on the leaf box. -/
theorem dxp_4317 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨241, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨241, by decide⟩ i)
      (CT755Cell24.leafHi ⟨241, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨241, by decide⟩ i)
      (CT755Cell24.leafHi ⟨241, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 4319 (main, cell 24 pos 243): `deltaX > 0` on the leaf box. -/
theorem dxp_4319 (x : Fin 6 → ℝ)
    (hx : (CT755Cell24.leafB ⟨243, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell24.leafLo ⟨243, by decide⟩ i)
      (CT755Cell24.leafHi ⟨243, by decide⟩ i))
    (fun i => halfQ (CT755Cell24.leafLo ⟨243, by decide⟩ i)
      (CT755Cell24.leafHi ⟨243, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- The cell leaves as one dispatch. -/
theorem all_leaves (j : Fin 244) : ∀ x : Fin 6 → ℝ,
    (CT755Cell24.leafB j).mem x → SB755.P x := by
  intro x hx
  fin_cases j
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨0, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨0, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L4076.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨1, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨1, by decide⟩ i)
        (hx i).1)
      (dxp_4077 x hx)
      (P2LmainB79.L4077.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨2, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨2, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L4078.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨3, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨3, by decide⟩ i)
        (hx i).1)
      (dxp_4079 x hx)
      (P2LmainB80.L4079.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨4, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨4, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L4080.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨5, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨5, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L4081.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨6, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨6, by decide⟩ i)
        (hx i).1)
      (dxp_4082 x hx)
      (P2LmainB80.L4082.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨7, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨7, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L4083.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨8, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨8, by decide⟩ i)
        (hx i).1)
      (dxp_4084 x hx)
      (P2LmainB80.L4084.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨9, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨9, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L4085.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨10, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨10, by decide⟩ i)
        (hx i).1)
      (dxp_4086 x hx)
      (P2LmainB80.L4086.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨11, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨11, by decide⟩ i)
        (hx i).1)
      (dxp_4087 x hx)
      (P2LmainB80.L4087.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨12, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨12, by decide⟩ i)
        (hx i).1)
      (dxp_4088 x hx)
      (P2LmainB80.L4088.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨13, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨13, by decide⟩ i)
        (hx i).1)
      (dxp_4089 x hx)
      (P2LmainB80.L4089.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨14, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨14, by decide⟩ i)
        (hx i).1)
      (dxp_4090 x hx)
      (P2LmainB80.L4090.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨15, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨15, by decide⟩ i)
        (hx i).1)
      (dxp_4091 x hx)
      (P2LmainB80.L4091.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨16, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨16, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L4092.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨17, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨17, by decide⟩ i)
        (hx i).1)
      (dxp_4093 x hx)
      (P2LmainB80.L4093.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨18, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨18, by decide⟩ i)
        (hx i).1)
      (dxp_4094 x hx)
      (P2LmainB80.L4094.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨19, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨19, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L4095.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨20, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨20, by decide⟩ i)
        (hx i).1)
      (dxp_4096 x hx)
      (P2LmainB80.L4096.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨21, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨21, by decide⟩ i)
        (hx i).1)
      (dxp_4097 x hx)
      (P2LmainB80.L4097.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨22, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨22, by decide⟩ i)
        (hx i).1)
      (dxp_4098 x hx)
      (P2LmainB80.L4098.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨23, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨23, by decide⟩ i)
        (hx i).1)
      (dxp_4099 x hx)
      (P2LmainB80.L4099.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨24, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨24, by decide⟩ i)
        (hx i).1)
      (dxp_4100 x hx)
      (P2LmainB80.L4100.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨25, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨25, by decide⟩ i)
        (hx i).1)
      (dxp_4101 x hx)
      (P2LmainB80.L4101.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨26, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨26, by decide⟩ i)
        (hx i).1)
      (dxp_4102 x hx)
      (P2LmainB80.L4102.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨27, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨27, by decide⟩ i)
        (hx i).1)
      (dxp_4103 x hx)
      (P2LmainB80.L4103.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨28, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨28, by decide⟩ i)
        (hx i).1)
      (dxp_4104 x hx)
      (P2LmainB80.L4104.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L4105.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨30, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨30, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L4106.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L4107.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨32, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨32, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L4108.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L4109.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨34, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨34, by decide⟩ i)
        (hx i).1)
      (dxp_4110 x hx)
      (P2LmainB80.L4110.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L4111.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L4112.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨37, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨37, by decide⟩ i)
        (hx i).1)
      (dxp_4113 x hx)
      (P2LmainB80.L4113.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨38, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨38, by decide⟩ i)
        (hx i).1)
      (dxp_4114 x hx)
      (P2LmainB80.L4114.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L4115.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L4116.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨41, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨41, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L4117.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L4118.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨43, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨43, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L4119.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨44, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨44, by decide⟩ i)
        (hx i).1)
      (dxp_4120 x hx)
      (P2LmainB80.L4120.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨45, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨45, by decide⟩ i)
        (hx i).1)
      (dxp_4121 x hx)
      (P2LmainB80.L4121.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L4122.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨47, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨47, by decide⟩ i)
        (hx i).1)
      (dxp_4123 x hx)
      (P2LmainB81.L4123.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L4124.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L4125.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨50, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨50, by decide⟩ i)
        (hx i).1)
      (dxp_4126 x hx)
      (P2LmainB81.L4126.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨51, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨51, by decide⟩ i)
        (hx i).1)
      (dxp_4127 x hx)
      (P2LmainB81.L4127.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L4128.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨53, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨53, by decide⟩ i)
        (hx i).1)
      (dxp_4129 x hx)
      (P2LmainB81.L4129.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨54, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨54, by decide⟩ i)
        (hx i).1)
      (dxp_4130 x hx)
      (P2LmainB81.L4130.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨55, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨55, by decide⟩ i)
        (hx i).1)
      (dxp_4131 x hx)
      (P2LmainB81.L4131.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨56, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨56, by decide⟩ i)
        (hx i).1)
      (dxp_4132 x hx)
      (P2LmainB81.L4132.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨57, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨57, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L4133.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨58, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨58, by decide⟩ i)
        (hx i).1)
      (dxp_4134 x hx)
      (P2LmainB81.L4134.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨59, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨59, by decide⟩ i)
        (hx i).1)
      (dxp_4135 x hx)
      (P2LmainB81.L4135.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨60, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨60, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L4136.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨61, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨61, by decide⟩ i)
        (hx i).1)
      (dxp_4137 x hx)
      (P2LmainB81.L4137.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨62, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨62, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L4138.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨63, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨63, by decide⟩ i)
        (hx i).1)
      (dxp_4139 x hx)
      (P2LmainB81.L4139.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨64, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨64, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L4140.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨65, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨65, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L4141.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨66, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨66, by decide⟩ i)
        (hx i).1)
      (dxp_4142 x hx)
      (P2LmainB81.L4142.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨67, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨67, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L4143.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨68, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨68, by decide⟩ i)
        (hx i).1)
      (dxp_4144 x hx)
      (P2LmainB81.L4144.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨69, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨69, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L4145.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨70, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨70, by decide⟩ i)
        (hx i).1)
      (dxp_4146 x hx)
      (P2LmainB81.L4146.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨71, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨71, by decide⟩ i)
        (hx i).1)
      (dxp_4147 x hx)
      (P2LmainB81.L4147.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨72, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨72, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L4148.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨73, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨73, by decide⟩ i)
        (hx i).1)
      (dxp_4149 x hx)
      (P2LmainB81.L4149.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨74, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨74, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L4150.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨75, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨75, by decide⟩ i)
        (hx i).1)
      (dxp_4151 x hx)
      (P2LmainB81.L4151.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨76, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨76, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L4152.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨77, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨77, by decide⟩ i)
        (hx i).1)
      (dxp_4153 x hx)
      (P2LmainB81.L4153.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨78, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨78, by decide⟩ i)
        (hx i).1)
      (dxp_4154 x hx)
      (P2LmainB81.L4154.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨79, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨79, by decide⟩ i)
        (hx i).1)
      (dxp_4155 x hx)
      (P2LmainB81.L4155.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨80, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨80, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L4156.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨81, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨81, by decide⟩ i)
        (hx i).1)
      (dxp_4157 x hx)
      (P2LmainB81.L4157.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨82, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨82, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L4158.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨83, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨83, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L4159.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨84, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨84, by decide⟩ i)
        (hx i).1)
      (dxp_4160 x hx)
      (P2LmainB81.L4160.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨85, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨85, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4161.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨86, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨86, by decide⟩ i)
        (hx i).1)
      (dxp_4162 x hx)
      (P2LmainB81.L4162.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨87, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨87, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L4163.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨88, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨88, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L4164.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨89, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨89, by decide⟩ i)
        (hx i).1)
      (dxp_4165 x hx)
      (P2LmainB81.L4165.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨90, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨90, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4166.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨91, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨91, by decide⟩ i)
        (hx i).1)
      (dxp_4167 x hx)
      (P2LmainB81.L4167.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨92, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨92, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L4168.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨93, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨93, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L4169.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨94, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨94, by decide⟩ i)
        (hx i).1)
      (dxp_4170 x hx)
      (P2LmainB82.L4170.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨95, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨95, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L4171.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨96, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨96, by decide⟩ i)
        (hx i).1)
      (dxp_4172 x hx)
      (P2LmainB82.L4172.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨97, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨97, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L4173.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨98, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨98, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L4174.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨99, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨99, by decide⟩ i)
        (hx i).1)
      (dxp_4175 x hx)
      (P2LmainB82.L4175.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨100, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨100, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L4176.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨101, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨101, by decide⟩ i)
        (hx i).1)
      (dxp_4177 x hx)
      (P2LmainB82.L4177.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨102, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨102, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L4178.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨103, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨103, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L4179.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨104, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨104, by decide⟩ i)
        (hx i).1)
      (dxp_4180 x hx)
      (P2LmainB82.L4180.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨105, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨105, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4181.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨106, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨106, by decide⟩ i)
        (hx i).1)
      (dxp_4182 x hx)
      (P2LmainB82.L4182.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨107, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨107, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4183.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨108, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨108, by decide⟩ i)
        (hx i).1)
      (dxp_4184 x hx)
      (P2LmainB82.L4184.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨109, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨109, by decide⟩ i)
        (hx i).1)
      (dxp_4185 x hx)
      (P2LmainB82.L4185.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨110, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨110, by decide⟩ i)
        (hx i).1)
      (dxp_4186 x hx)
      (P2LmainB82.L4186.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨111, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨111, by decide⟩ i)
        (hx i).1)
      (dxp_4187 x hx)
      (P2LmainB82.L4187.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨112, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨112, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4188.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨113, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨113, by decide⟩ i)
        (hx i).1)
      (dxp_4189 x hx)
      (P2LmainB82.L4189.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨114, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨114, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4190.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨115, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨115, by decide⟩ i)
        (hx i).1)
      (dxp_4191 x hx)
      (P2LmainB82.L4191.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L4192.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨117, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨117, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4193.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨118, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨118, by decide⟩ i)
        (hx i).1)
      (dxp_4194 x hx)
      (P2LmainB82.L4194.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨119, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨119, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4195.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L4196.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L4197.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨122, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨122, by decide⟩ i)
        (hx i).1)
      (dxp_4198 x hx)
      (P2LmainB82.L4198.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L4199.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨124, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨124, by decide⟩ i)
        (hx i).1)
      (dxp_4200 x hx)
      (P2LmainB82.L4200.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨125, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨125, by decide⟩ i)
        (hx i).1)
      (dxp_4201 x hx)
      (P2LmainB82.L4201.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L4202.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L4203.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨128, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨128, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4204.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨129, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨129, by decide⟩ i)
        (hx i).1)
      (dxp_4205 x hx)
      (P2LmainB82.L4205.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨130, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨130, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4206.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L4207.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨132, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨132, by decide⟩ i)
        (hx i).1)
      (dxp_4208 x hx)
      (P2LmainB82.L4208.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L4209.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L4210.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨135, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨135, by decide⟩ i)
        (hx i).1)
      (dxp_4211 x hx)
      (P2LmainB82.L4211.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L4212.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨137, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨137, by decide⟩ i)
        (hx i).1)
      (dxp_4213 x hx)
      (P2LmainB82.L4213.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨138, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨138, by decide⟩ i)
        (hx i).1)
      (dxp_4214 x hx)
      (P2LmainB82.L4214.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L4215.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨140, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨140, by decide⟩ i)
        (hx i).1)
      (dxp_4216 x hx)
      (P2LmainB82.L4216.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨141, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨141, by decide⟩ i)
        (hx i).1)
      (dxp_4217 x hx)
      (P2LmainB82.L4217.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B1.L4218.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨143, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨143, by decide⟩ i)
        (hx i).1)
      (dxp_4219 x hx)
      (P2LmainB82.L4219.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L4220.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨145, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨145, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4221.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L4222.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨147, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨147, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4223.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L4224.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨149, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨149, by decide⟩ i)
        (hx i).1)
      (dxp_4225 x hx)
      (P2LmainB82.L4225.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨150, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨150, by decide⟩ i)
        (hx i).1)
      (dxp_4226 x hx)
      (P2LmainB83.L4226.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L4227.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L4228.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨153, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨153, by decide⟩ i)
        (hx i).1)
      (dxp_4229 x hx)
      (P2LmainB83.L4229.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨154, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨154, by decide⟩ i)
        (hx i).1)
      (dxp_4230 x hx)
      (P2LmainB83.L4230.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L4231.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L4232.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨157, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨157, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4233.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L4234.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨159, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨159, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4235.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L4236.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨161, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨161, by decide⟩ i)
        (hx i).1)
      (dxp_4237 x hx)
      (P2LmainB83.L4237.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L4238.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨163, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨163, by decide⟩ i)
        (hx i).1)
      (dxp_4239 x hx)
      (P2LmainB83.L4239.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L4240.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨165, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨165, by decide⟩ i)
        (hx i).1)
      (dxp_4241 x hx)
      (P2LmainB83.L4241.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨166, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨166, by decide⟩ i)
        (hx i).1)
      (dxp_4242 x hx)
      (P2LmainB83.L4242.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L4243.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L4244.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨169, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨169, by decide⟩ i)
        (hx i).1)
      (dxp_4245 x hx)
      (P2LmainB83.L4245.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨170, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨170, by decide⟩ i)
        (hx i).1)
      (dxp_4246 x hx)
      (P2LmainB83.L4246.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L4247.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨172, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨172, by decide⟩ i)
        (hx i).1)
      (dxp_4248 x hx)
      (P2LmainB83.L4248.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨173, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨173, by decide⟩ i)
        (hx i).1)
      (dxp_4249 x hx)
      (P2LmainB83.L4249.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L4250.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨175, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨175, by decide⟩ i)
        (hx i).1)
      (dxp_4251 x hx)
      (P2LmainB83.L4251.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L4252.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨177, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨177, by decide⟩ i)
        (hx i).1)
      (dxp_4253 x hx)
      (P2LmainB83.L4253.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨178, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨178, by decide⟩ i)
        (hx i).1)
      (dxp_4254 x hx)
      (P2LmainB83.L4254.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨179, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨179, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4255.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L4256.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨181, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨181, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4257.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨182, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨182, by decide⟩ i)
        (hx i).1)
      (dxp_4258 x hx)
      (P2LmainB83.L4258.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨183, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨183, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4259.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L4260.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨185, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨185, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4261.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨186, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨186, by decide⟩ i)
        (hx i).1)
      (dxp_4262 x hx)
      (P2LmainB83.L4262.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨187, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨187, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4263.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L4264.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L4265.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨190, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨190, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4266.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨191, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨191, by decide⟩ i)
        (hx i).1)
      (dxp_4267 x hx)
      (P2LmainB83.L4267.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨192, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨192, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4268.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L4269.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨194, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨194, by decide⟩ i)
        (hx i).1)
      (dxp_4270 x hx)
      (P2LmainB83.L4270.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L4271.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨196, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨196, by decide⟩ i)
        (hx i).1)
      (dxp_4272 x hx)
      (P2LmainB83.L4272.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨197, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨197, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4273.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L4274.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨199, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨199, by decide⟩ i)
        (hx i).1)
      (dxp_4275 x hx)
      (P2LmainB83.L4275.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨200, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨200, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4276.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨201, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨201, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4277.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨202, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨202, by decide⟩ i)
        (hx i).1)
      (dxp_4278 x hx)
      (P2LmainB83.L4278.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨203, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨203, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4279.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨204, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨204, by decide⟩ i)
        (hx i).1)
      (dxp_4280 x hx)
      (P2LmainB83.L4280.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨205, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨205, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4281.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨206, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨206, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4282.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨207, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨207, by decide⟩ i)
        (hx i).1)
      (dxp_4283 x hx)
      (P2LmainB83.L4283.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨208, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨208, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B3.L4284.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨209, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨209, by decide⟩ i)
        (hx i).1)
      (dxp_4285 x hx)
      (P2LmainB83.L4285.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨210, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨210, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4286.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨211, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨211, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4287.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨212, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨212, by decide⟩ i)
        (hx i).1)
      (dxp_4288 x hx)
      (P2LmainB83.L4288.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨213, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨213, by decide⟩ i)
        (hx i).1)
      (dxp_4289 x hx)
      (P2LmainB84.L4289.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨214, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨214, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4290.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨215, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨215, by decide⟩ i)
        (hx i).1)
      (dxp_4291 x hx)
      (P2LmainB84.L4291.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨216, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨216, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4292.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨217, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨217, by decide⟩ i)
        (hx i).1)
      (dxp_4293 x hx)
      (P2LmainB84.L4293.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨218, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨218, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4294.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨219, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨219, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4295.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨220, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨220, by decide⟩ i)
        (hx i).1)
      (dxp_4296 x hx)
      (P2LmainB84.L4296.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨221, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨221, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4297.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨222, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨222, by decide⟩ i)
        (hx i).1)
      (dxp_4298 x hx)
      (P2LmainB84.L4298.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨223, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨223, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4299.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨224, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨224, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4300.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨225, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨225, by decide⟩ i)
        (hx i).1)
      (dxp_4301 x hx)
      (P2LmainB84.L4301.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨226, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨226, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4302.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨227, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨227, by decide⟩ i)
        (hx i).1)
      (dxp_4303 x hx)
      (P2LmainB84.L4303.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨228, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨228, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4304.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨229, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨229, by decide⟩ i)
        (hx i).1)
      (dxp_4305 x hx)
      (P2LmainB84.L4305.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨230, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨230, by decide⟩ i)
        (hx i).1)
      (dxp_4306 x hx)
      (P2LmainB84.L4306.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨231, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨231, by decide⟩ i)
        (hx i).1)
      (dxp_4307 x hx)
      (P2LmainB84.L4307.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨232, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨232, by decide⟩ i)
        (hx i).1)
      (dxp_4308 x hx)
      (P2LmainB84.L4308.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨233, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨233, by decide⟩ i)
        (hx i).1)
      (dxp_4309 x hx)
      (P2LmainB84.L4309.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨234, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨234, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4310.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨235, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨235, by decide⟩ i)
        (hx i).1)
      (dxp_4311 x hx)
      (P2LmainB84.L4311.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨236, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨236, by decide⟩ i)
        (hx i).1)
      (dxp_4312 x hx)
      (P2LmainB84.L4312.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨237, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨237, by decide⟩ i)
        (hx i).1)
      (dxp_4313 x hx)
      (P2LmainB84.L4313.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨238, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨238, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4314.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨239, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨239, by decide⟩ i)
        (hx i).1)
      (dxp_4315 x hx)
      (P2LmainB84.L4315.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨240, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨240, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4316.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨241, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨241, by decide⟩ i)
        (hx i).1)
      (dxp_4317 x hx)
      (P2LmainB84.L4317.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨242, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨242, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B9.L4318.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell24.leafLo ⟨243, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨243, by decide⟩ i)
        (hx i).1)
      (dxp_4319 x hx)
      (P2LmainB84.L4319.target_pos x hx)

/-- **Cell cover**: the whole cell box satisfies the cover predicate. -/
theorem cell_cover (x : Fin 6 → ℝ) (hx : (SB755.cellBox 24).mem x) :
    SB755.P x :=
  CT755Cell24.coverTree_covers (fun j => all_leaves j) x hx

end

#print axioms cell_cover

end RT755Cell24
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
