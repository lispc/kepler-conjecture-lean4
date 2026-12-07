/-
P2RT27 — lane `t11-222-land-w1` (2026-12-06).

Cell 27: 260 leaves (main:125, c234:10, c126:6, s45:26, s56:93).
Per-leaf disjunct dispatch + the cell cover through `CT755Cell27.coverTree`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.DeltaXTaylor
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Disj
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc126B5
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc234B2
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB100
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB101
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB102
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB97
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB98
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB99
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Ls45B2
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Ls56B3
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Ls56B4

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot755
namespace RT755Cell27

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero toQ_lt toQ_dZero)

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section

/-- Every cell leaf box has a strictly positive lower corner. -/
theorem leafLo_pos (j : Fin 260) (i : Fin 6) :
    (0 : ℚ) < ((CT755Cell27.leafLo j i).toQ) := by
  have h : (dZero.lt (CT755Cell27.leafLo j i)) = true := by
    revert j i
    decide +kernel
  have h2 := (toQ_lt dZero (CT755Cell27.leafLo j i)).mp h
  rwa [toQ_dZero] at h2

/-- Leaf 5065 (main, cell 27 pos 4): `deltaX > 0` on the leaf box. -/
theorem dxp_5065 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨4, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨4, by decide⟩ i)
      (CT755Cell27.leafHi ⟨4, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨4, by decide⟩ i)
      (CT755Cell27.leafHi ⟨4, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5070 (main, cell 27 pos 9): `deltaX > 0` on the leaf box. -/
theorem dxp_5070 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨9, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨9, by decide⟩ i)
      (CT755Cell27.leafHi ⟨9, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨9, by decide⟩ i)
      (CT755Cell27.leafHi ⟨9, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5075 (main, cell 27 pos 14): `deltaX > 0` on the leaf box. -/
theorem dxp_5075 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨14, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨14, by decide⟩ i)
      (CT755Cell27.leafHi ⟨14, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨14, by decide⟩ i)
      (CT755Cell27.leafHi ⟨14, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5078 (main, cell 27 pos 17): `deltaX > 0` on the leaf box. -/
theorem dxp_5078 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨17, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨17, by decide⟩ i)
      (CT755Cell27.leafHi ⟨17, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨17, by decide⟩ i)
      (CT755Cell27.leafHi ⟨17, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5079 (main, cell 27 pos 18): `deltaX > 0` on the leaf box. -/
theorem dxp_5079 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨18, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨18, by decide⟩ i)
      (CT755Cell27.leafHi ⟨18, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨18, by decide⟩ i)
      (CT755Cell27.leafHi ⟨18, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5080 (main, cell 27 pos 19): `deltaX > 0` on the leaf box. -/
theorem dxp_5080 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨19, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨19, by decide⟩ i)
      (CT755Cell27.leafHi ⟨19, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨19, by decide⟩ i)
      (CT755Cell27.leafHi ⟨19, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5083 (main, cell 27 pos 22): `deltaX > 0` on the leaf box. -/
theorem dxp_5083 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨22, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨22, by decide⟩ i)
      (CT755Cell27.leafHi ⟨22, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨22, by decide⟩ i)
      (CT755Cell27.leafHi ⟨22, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5084 (main, cell 27 pos 23): `deltaX > 0` on the leaf box. -/
theorem dxp_5084 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨23, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨23, by decide⟩ i)
      (CT755Cell27.leafHi ⟨23, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨23, by decide⟩ i)
      (CT755Cell27.leafHi ⟨23, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5085 (main, cell 27 pos 24): `deltaX > 0` on the leaf box. -/
theorem dxp_5085 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨24, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨24, by decide⟩ i)
      (CT755Cell27.leafHi ⟨24, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨24, by decide⟩ i)
      (CT755Cell27.leafHi ⟨24, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5086 (main, cell 27 pos 25): `deltaX > 0` on the leaf box. -/
theorem dxp_5086 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨25, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨25, by decide⟩ i)
      (CT755Cell27.leafHi ⟨25, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨25, by decide⟩ i)
      (CT755Cell27.leafHi ⟨25, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5089 (main, cell 27 pos 28): `deltaX > 0` on the leaf box. -/
theorem dxp_5089 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨28, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨28, by decide⟩ i)
      (CT755Cell27.leafHi ⟨28, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨28, by decide⟩ i)
      (CT755Cell27.leafHi ⟨28, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5092 (main, cell 27 pos 31): `deltaX > 0` on the leaf box. -/
theorem dxp_5092 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨31, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨31, by decide⟩ i)
      (CT755Cell27.leafHi ⟨31, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨31, by decide⟩ i)
      (CT755Cell27.leafHi ⟨31, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5093 (main, cell 27 pos 32): `deltaX > 0` on the leaf box. -/
theorem dxp_5093 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨32, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨32, by decide⟩ i)
      (CT755Cell27.leafHi ⟨32, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨32, by decide⟩ i)
      (CT755Cell27.leafHi ⟨32, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5097 (main, cell 27 pos 36): `deltaX > 0` on the leaf box. -/
theorem dxp_5097 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨36, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨36, by decide⟩ i)
      (CT755Cell27.leafHi ⟨36, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨36, by decide⟩ i)
      (CT755Cell27.leafHi ⟨36, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5098 (main, cell 27 pos 37): `deltaX > 0` on the leaf box. -/
theorem dxp_5098 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨37, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨37, by decide⟩ i)
      (CT755Cell27.leafHi ⟨37, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨37, by decide⟩ i)
      (CT755Cell27.leafHi ⟨37, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5102 (main, cell 27 pos 41): `deltaX > 0` on the leaf box. -/
theorem dxp_5102 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨41, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨41, by decide⟩ i)
      (CT755Cell27.leafHi ⟨41, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨41, by decide⟩ i)
      (CT755Cell27.leafHi ⟨41, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5105 (main, cell 27 pos 44): `deltaX > 0` on the leaf box. -/
theorem dxp_5105 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨44, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨44, by decide⟩ i)
      (CT755Cell27.leafHi ⟨44, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨44, by decide⟩ i)
      (CT755Cell27.leafHi ⟨44, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5106 (main, cell 27 pos 45): `deltaX > 0` on the leaf box. -/
theorem dxp_5106 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨45, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨45, by decide⟩ i)
      (CT755Cell27.leafHi ⟨45, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨45, by decide⟩ i)
      (CT755Cell27.leafHi ⟨45, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5109 (main, cell 27 pos 48): `deltaX > 0` on the leaf box. -/
theorem dxp_5109 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨48, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨48, by decide⟩ i)
      (CT755Cell27.leafHi ⟨48, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨48, by decide⟩ i)
      (CT755Cell27.leafHi ⟨48, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5112 (main, cell 27 pos 51): `deltaX > 0` on the leaf box. -/
theorem dxp_5112 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨51, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨51, by decide⟩ i)
      (CT755Cell27.leafHi ⟨51, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨51, by decide⟩ i)
      (CT755Cell27.leafHi ⟨51, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5113 (main, cell 27 pos 52): `deltaX > 0` on the leaf box. -/
theorem dxp_5113 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨52, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨52, by decide⟩ i)
      (CT755Cell27.leafHi ⟨52, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨52, by decide⟩ i)
      (CT755Cell27.leafHi ⟨52, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5115 (main, cell 27 pos 54): `deltaX > 0` on the leaf box. -/
theorem dxp_5115 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨54, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨54, by decide⟩ i)
      (CT755Cell27.leafHi ⟨54, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨54, by decide⟩ i)
      (CT755Cell27.leafHi ⟨54, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5140 (main, cell 27 pos 79): `deltaX > 0` on the leaf box. -/
theorem dxp_5140 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨79, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨79, by decide⟩ i)
      (CT755Cell27.leafHi ⟨79, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨79, by decide⟩ i)
      (CT755Cell27.leafHi ⟨79, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5146 (main, cell 27 pos 85): `deltaX > 0` on the leaf box. -/
theorem dxp_5146 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨85, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨85, by decide⟩ i)
      (CT755Cell27.leafHi ⟨85, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨85, by decide⟩ i)
      (CT755Cell27.leafHi ⟨85, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5150 (main, cell 27 pos 89): `deltaX > 0` on the leaf box. -/
theorem dxp_5150 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨89, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨89, by decide⟩ i)
      (CT755Cell27.leafHi ⟨89, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨89, by decide⟩ i)
      (CT755Cell27.leafHi ⟨89, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5153 (main, cell 27 pos 92): `deltaX > 0` on the leaf box. -/
theorem dxp_5153 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨92, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨92, by decide⟩ i)
      (CT755Cell27.leafHi ⟨92, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨92, by decide⟩ i)
      (CT755Cell27.leafHi ⟨92, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5155 (main, cell 27 pos 94): `deltaX > 0` on the leaf box. -/
theorem dxp_5155 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨94, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨94, by decide⟩ i)
      (CT755Cell27.leafHi ⟨94, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨94, by decide⟩ i)
      (CT755Cell27.leafHi ⟨94, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5157 (main, cell 27 pos 96): `deltaX > 0` on the leaf box. -/
theorem dxp_5157 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨96, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨96, by decide⟩ i)
      (CT755Cell27.leafHi ⟨96, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨96, by decide⟩ i)
      (CT755Cell27.leafHi ⟨96, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5158 (main, cell 27 pos 97): `deltaX > 0` on the leaf box. -/
theorem dxp_5158 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨97, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨97, by decide⟩ i)
      (CT755Cell27.leafHi ⟨97, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨97, by decide⟩ i)
      (CT755Cell27.leafHi ⟨97, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5159 (main, cell 27 pos 98): `deltaX > 0` on the leaf box. -/
theorem dxp_5159 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨98, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨98, by decide⟩ i)
      (CT755Cell27.leafHi ⟨98, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨98, by decide⟩ i)
      (CT755Cell27.leafHi ⟨98, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5160 (main, cell 27 pos 99): `deltaX > 0` on the leaf box. -/
theorem dxp_5160 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨99, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨99, by decide⟩ i)
      (CT755Cell27.leafHi ⟨99, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨99, by decide⟩ i)
      (CT755Cell27.leafHi ⟨99, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5161 (main, cell 27 pos 100): `deltaX > 0` on the leaf box. -/
theorem dxp_5161 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨100, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨100, by decide⟩ i)
      (CT755Cell27.leafHi ⟨100, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨100, by decide⟩ i)
      (CT755Cell27.leafHi ⟨100, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5162 (main, cell 27 pos 101): `deltaX > 0` on the leaf box. -/
theorem dxp_5162 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨101, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨101, by decide⟩ i)
      (CT755Cell27.leafHi ⟨101, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨101, by decide⟩ i)
      (CT755Cell27.leafHi ⟨101, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5163 (main, cell 27 pos 102): `deltaX > 0` on the leaf box. -/
theorem dxp_5163 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨102, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨102, by decide⟩ i)
      (CT755Cell27.leafHi ⟨102, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨102, by decide⟩ i)
      (CT755Cell27.leafHi ⟨102, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5164 (main, cell 27 pos 103): `deltaX > 0` on the leaf box. -/
theorem dxp_5164 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨103, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨103, by decide⟩ i)
      (CT755Cell27.leafHi ⟨103, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨103, by decide⟩ i)
      (CT755Cell27.leafHi ⟨103, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5176 (main, cell 27 pos 115): `deltaX > 0` on the leaf box. -/
theorem dxp_5176 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨115, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨115, by decide⟩ i)
      (CT755Cell27.leafHi ⟨115, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨115, by decide⟩ i)
      (CT755Cell27.leafHi ⟨115, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5178 (main, cell 27 pos 117): `deltaX > 0` on the leaf box. -/
theorem dxp_5178 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨117, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨117, by decide⟩ i)
      (CT755Cell27.leafHi ⟨117, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨117, by decide⟩ i)
      (CT755Cell27.leafHi ⟨117, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5180 (main, cell 27 pos 119): `deltaX > 0` on the leaf box. -/
theorem dxp_5180 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨119, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨119, by decide⟩ i)
      (CT755Cell27.leafHi ⟨119, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨119, by decide⟩ i)
      (CT755Cell27.leafHi ⟨119, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5182 (main, cell 27 pos 121): `deltaX > 0` on the leaf box. -/
theorem dxp_5182 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨121, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨121, by decide⟩ i)
      (CT755Cell27.leafHi ⟨121, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨121, by decide⟩ i)
      (CT755Cell27.leafHi ⟨121, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5183 (main, cell 27 pos 122): `deltaX > 0` on the leaf box. -/
theorem dxp_5183 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨122, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨122, by decide⟩ i)
      (CT755Cell27.leafHi ⟨122, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨122, by decide⟩ i)
      (CT755Cell27.leafHi ⟨122, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5184 (main, cell 27 pos 123): `deltaX > 0` on the leaf box. -/
theorem dxp_5184 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨123, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨123, by decide⟩ i)
      (CT755Cell27.leafHi ⟨123, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨123, by decide⟩ i)
      (CT755Cell27.leafHi ⟨123, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5188 (main, cell 27 pos 127): `deltaX > 0` on the leaf box. -/
theorem dxp_5188 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨127, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨127, by decide⟩ i)
      (CT755Cell27.leafHi ⟨127, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨127, by decide⟩ i)
      (CT755Cell27.leafHi ⟨127, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5189 (main, cell 27 pos 128): `deltaX > 0` on the leaf box. -/
theorem dxp_5189 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨128, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨128, by decide⟩ i)
      (CT755Cell27.leafHi ⟨128, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨128, by decide⟩ i)
      (CT755Cell27.leafHi ⟨128, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5192 (main, cell 27 pos 131): `deltaX > 0` on the leaf box. -/
theorem dxp_5192 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨131, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨131, by decide⟩ i)
      (CT755Cell27.leafHi ⟨131, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨131, by decide⟩ i)
      (CT755Cell27.leafHi ⟨131, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5193 (main, cell 27 pos 132): `deltaX > 0` on the leaf box. -/
theorem dxp_5193 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨132, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨132, by decide⟩ i)
      (CT755Cell27.leafHi ⟨132, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨132, by decide⟩ i)
      (CT755Cell27.leafHi ⟨132, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5195 (main, cell 27 pos 134): `deltaX > 0` on the leaf box. -/
theorem dxp_5195 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨134, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨134, by decide⟩ i)
      (CT755Cell27.leafHi ⟨134, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨134, by decide⟩ i)
      (CT755Cell27.leafHi ⟨134, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5196 (main, cell 27 pos 135): `deltaX > 0` on the leaf box. -/
theorem dxp_5196 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨135, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨135, by decide⟩ i)
      (CT755Cell27.leafHi ⟨135, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨135, by decide⟩ i)
      (CT755Cell27.leafHi ⟨135, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5197 (main, cell 27 pos 136): `deltaX > 0` on the leaf box. -/
theorem dxp_5197 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨136, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨136, by decide⟩ i)
      (CT755Cell27.leafHi ⟨136, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨136, by decide⟩ i)
      (CT755Cell27.leafHi ⟨136, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5199 (main, cell 27 pos 138): `deltaX > 0` on the leaf box. -/
theorem dxp_5199 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨138, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨138, by decide⟩ i)
      (CT755Cell27.leafHi ⟨138, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨138, by decide⟩ i)
      (CT755Cell27.leafHi ⟨138, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5200 (main, cell 27 pos 139): `deltaX > 0` on the leaf box. -/
theorem dxp_5200 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨139, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨139, by decide⟩ i)
      (CT755Cell27.leafHi ⟨139, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨139, by decide⟩ i)
      (CT755Cell27.leafHi ⟨139, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5201 (main, cell 27 pos 140): `deltaX > 0` on the leaf box. -/
theorem dxp_5201 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨140, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨140, by decide⟩ i)
      (CT755Cell27.leafHi ⟨140, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨140, by decide⟩ i)
      (CT755Cell27.leafHi ⟨140, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5202 (main, cell 27 pos 141): `deltaX > 0` on the leaf box. -/
theorem dxp_5202 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨141, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨141, by decide⟩ i)
      (CT755Cell27.leafHi ⟨141, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨141, by decide⟩ i)
      (CT755Cell27.leafHi ⟨141, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5203 (main, cell 27 pos 142): `deltaX > 0` on the leaf box. -/
theorem dxp_5203 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨142, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨142, by decide⟩ i)
      (CT755Cell27.leafHi ⟨142, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨142, by decide⟩ i)
      (CT755Cell27.leafHi ⟨142, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5204 (main, cell 27 pos 143): `deltaX > 0` on the leaf box. -/
theorem dxp_5204 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨143, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨143, by decide⟩ i)
      (CT755Cell27.leafHi ⟨143, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨143, by decide⟩ i)
      (CT755Cell27.leafHi ⟨143, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5205 (main, cell 27 pos 144): `deltaX > 0` on the leaf box. -/
theorem dxp_5205 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨144, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨144, by decide⟩ i)
      (CT755Cell27.leafHi ⟨144, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨144, by decide⟩ i)
      (CT755Cell27.leafHi ⟨144, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5213 (main, cell 27 pos 152): `deltaX > 0` on the leaf box. -/
theorem dxp_5213 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨152, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨152, by decide⟩ i)
      (CT755Cell27.leafHi ⟨152, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨152, by decide⟩ i)
      (CT755Cell27.leafHi ⟨152, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5216 (main, cell 27 pos 155): `deltaX > 0` on the leaf box. -/
theorem dxp_5216 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨155, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨155, by decide⟩ i)
      (CT755Cell27.leafHi ⟨155, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨155, by decide⟩ i)
      (CT755Cell27.leafHi ⟨155, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5218 (main, cell 27 pos 157): `deltaX > 0` on the leaf box. -/
theorem dxp_5218 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨157, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨157, by decide⟩ i)
      (CT755Cell27.leafHi ⟨157, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨157, by decide⟩ i)
      (CT755Cell27.leafHi ⟨157, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5220 (main, cell 27 pos 159): `deltaX > 0` on the leaf box. -/
theorem dxp_5220 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨159, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨159, by decide⟩ i)
      (CT755Cell27.leafHi ⟨159, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨159, by decide⟩ i)
      (CT755Cell27.leafHi ⟨159, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5222 (main, cell 27 pos 161): `deltaX > 0` on the leaf box. -/
theorem dxp_5222 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨161, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨161, by decide⟩ i)
      (CT755Cell27.leafHi ⟨161, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨161, by decide⟩ i)
      (CT755Cell27.leafHi ⟨161, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5223 (main, cell 27 pos 162): `deltaX > 0` on the leaf box. -/
theorem dxp_5223 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨162, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨162, by decide⟩ i)
      (CT755Cell27.leafHi ⟨162, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨162, by decide⟩ i)
      (CT755Cell27.leafHi ⟨162, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5224 (main, cell 27 pos 163): `deltaX > 0` on the leaf box. -/
theorem dxp_5224 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨163, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨163, by decide⟩ i)
      (CT755Cell27.leafHi ⟨163, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨163, by decide⟩ i)
      (CT755Cell27.leafHi ⟨163, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5227 (main, cell 27 pos 166): `deltaX > 0` on the leaf box. -/
theorem dxp_5227 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨166, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨166, by decide⟩ i)
      (CT755Cell27.leafHi ⟨166, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨166, by decide⟩ i)
      (CT755Cell27.leafHi ⟨166, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5228 (main, cell 27 pos 167): `deltaX > 0` on the leaf box. -/
theorem dxp_5228 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨167, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨167, by decide⟩ i)
      (CT755Cell27.leafHi ⟨167, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨167, by decide⟩ i)
      (CT755Cell27.leafHi ⟨167, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5229 (main, cell 27 pos 168): `deltaX > 0` on the leaf box. -/
theorem dxp_5229 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨168, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨168, by decide⟩ i)
      (CT755Cell27.leafHi ⟨168, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨168, by decide⟩ i)
      (CT755Cell27.leafHi ⟨168, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5230 (main, cell 27 pos 169): `deltaX > 0` on the leaf box. -/
theorem dxp_5230 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨169, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨169, by decide⟩ i)
      (CT755Cell27.leafHi ⟨169, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨169, by decide⟩ i)
      (CT755Cell27.leafHi ⟨169, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5231 (main, cell 27 pos 170): `deltaX > 0` on the leaf box. -/
theorem dxp_5231 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨170, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨170, by decide⟩ i)
      (CT755Cell27.leafHi ⟨170, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨170, by decide⟩ i)
      (CT755Cell27.leafHi ⟨170, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5234 (main, cell 27 pos 173): `deltaX > 0` on the leaf box. -/
theorem dxp_5234 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨173, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨173, by decide⟩ i)
      (CT755Cell27.leafHi ⟨173, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨173, by decide⟩ i)
      (CT755Cell27.leafHi ⟨173, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5235 (main, cell 27 pos 174): `deltaX > 0` on the leaf box. -/
theorem dxp_5235 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨174, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨174, by decide⟩ i)
      (CT755Cell27.leafHi ⟨174, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨174, by decide⟩ i)
      (CT755Cell27.leafHi ⟨174, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5236 (main, cell 27 pos 175): `deltaX > 0` on the leaf box. -/
theorem dxp_5236 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨175, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨175, by decide⟩ i)
      (CT755Cell27.leafHi ⟨175, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨175, by decide⟩ i)
      (CT755Cell27.leafHi ⟨175, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5237 (main, cell 27 pos 176): `deltaX > 0` on the leaf box. -/
theorem dxp_5237 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨176, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨176, by decide⟩ i)
      (CT755Cell27.leafHi ⟨176, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨176, by decide⟩ i)
      (CT755Cell27.leafHi ⟨176, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5238 (main, cell 27 pos 177): `deltaX > 0` on the leaf box. -/
theorem dxp_5238 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨177, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨177, by decide⟩ i)
      (CT755Cell27.leafHi ⟨177, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨177, by decide⟩ i)
      (CT755Cell27.leafHi ⟨177, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5242 (main, cell 27 pos 181): `deltaX > 0` on the leaf box. -/
theorem dxp_5242 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨181, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨181, by decide⟩ i)
      (CT755Cell27.leafHi ⟨181, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨181, by decide⟩ i)
      (CT755Cell27.leafHi ⟨181, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5243 (main, cell 27 pos 182): `deltaX > 0` on the leaf box. -/
theorem dxp_5243 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨182, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨182, by decide⟩ i)
      (CT755Cell27.leafHi ⟨182, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨182, by decide⟩ i)
      (CT755Cell27.leafHi ⟨182, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5246 (main, cell 27 pos 185): `deltaX > 0` on the leaf box. -/
theorem dxp_5246 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨185, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨185, by decide⟩ i)
      (CT755Cell27.leafHi ⟨185, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨185, by decide⟩ i)
      (CT755Cell27.leafHi ⟨185, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5247 (main, cell 27 pos 186): `deltaX > 0` on the leaf box. -/
theorem dxp_5247 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨186, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨186, by decide⟩ i)
      (CT755Cell27.leafHi ⟨186, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨186, by decide⟩ i)
      (CT755Cell27.leafHi ⟨186, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5248 (main, cell 27 pos 187): `deltaX > 0` on the leaf box. -/
theorem dxp_5248 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨187, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨187, by decide⟩ i)
      (CT755Cell27.leafHi ⟨187, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨187, by decide⟩ i)
      (CT755Cell27.leafHi ⟨187, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5249 (main, cell 27 pos 188): `deltaX > 0` on the leaf box. -/
theorem dxp_5249 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨188, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨188, by decide⟩ i)
      (CT755Cell27.leafHi ⟨188, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨188, by decide⟩ i)
      (CT755Cell27.leafHi ⟨188, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5250 (main, cell 27 pos 189): `deltaX > 0` on the leaf box. -/
theorem dxp_5250 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨189, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨189, by decide⟩ i)
      (CT755Cell27.leafHi ⟨189, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨189, by decide⟩ i)
      (CT755Cell27.leafHi ⟨189, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5251 (main, cell 27 pos 190): `deltaX > 0` on the leaf box. -/
theorem dxp_5251 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨190, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨190, by decide⟩ i)
      (CT755Cell27.leafHi ⟨190, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨190, by decide⟩ i)
      (CT755Cell27.leafHi ⟨190, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5253 (main, cell 27 pos 192): `deltaX > 0` on the leaf box. -/
theorem dxp_5253 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨192, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨192, by decide⟩ i)
      (CT755Cell27.leafHi ⟨192, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨192, by decide⟩ i)
      (CT755Cell27.leafHi ⟨192, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5254 (main, cell 27 pos 193): `deltaX > 0` on the leaf box. -/
theorem dxp_5254 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨193, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨193, by decide⟩ i)
      (CT755Cell27.leafHi ⟨193, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨193, by decide⟩ i)
      (CT755Cell27.leafHi ⟨193, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5255 (main, cell 27 pos 194): `deltaX > 0` on the leaf box. -/
theorem dxp_5255 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨194, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨194, by decide⟩ i)
      (CT755Cell27.leafHi ⟨194, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨194, by decide⟩ i)
      (CT755Cell27.leafHi ⟨194, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5260 (main, cell 27 pos 199): `deltaX > 0` on the leaf box. -/
theorem dxp_5260 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨199, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨199, by decide⟩ i)
      (CT755Cell27.leafHi ⟨199, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨199, by decide⟩ i)
      (CT755Cell27.leafHi ⟨199, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5263 (main, cell 27 pos 202): `deltaX > 0` on the leaf box. -/
theorem dxp_5263 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨202, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨202, by decide⟩ i)
      (CT755Cell27.leafHi ⟨202, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨202, by decide⟩ i)
      (CT755Cell27.leafHi ⟨202, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5265 (main, cell 27 pos 204): `deltaX > 0` on the leaf box. -/
theorem dxp_5265 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨204, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨204, by decide⟩ i)
      (CT755Cell27.leafHi ⟨204, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨204, by decide⟩ i)
      (CT755Cell27.leafHi ⟨204, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5267 (main, cell 27 pos 206): `deltaX > 0` on the leaf box. -/
theorem dxp_5267 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨206, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨206, by decide⟩ i)
      (CT755Cell27.leafHi ⟨206, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨206, by decide⟩ i)
      (CT755Cell27.leafHi ⟨206, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5269 (main, cell 27 pos 208): `deltaX > 0` on the leaf box. -/
theorem dxp_5269 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨208, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨208, by decide⟩ i)
      (CT755Cell27.leafHi ⟨208, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨208, by decide⟩ i)
      (CT755Cell27.leafHi ⟨208, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5271 (main, cell 27 pos 210): `deltaX > 0` on the leaf box. -/
theorem dxp_5271 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨210, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨210, by decide⟩ i)
      (CT755Cell27.leafHi ⟨210, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨210, by decide⟩ i)
      (CT755Cell27.leafHi ⟨210, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5274 (main, cell 27 pos 213): `deltaX > 0` on the leaf box. -/
theorem dxp_5274 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨213, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨213, by decide⟩ i)
      (CT755Cell27.leafHi ⟨213, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨213, by decide⟩ i)
      (CT755Cell27.leafHi ⟨213, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5275 (main, cell 27 pos 214): `deltaX > 0` on the leaf box. -/
theorem dxp_5275 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨214, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨214, by decide⟩ i)
      (CT755Cell27.leafHi ⟨214, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨214, by decide⟩ i)
      (CT755Cell27.leafHi ⟨214, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5276 (main, cell 27 pos 215): `deltaX > 0` on the leaf box. -/
theorem dxp_5276 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨215, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨215, by decide⟩ i)
      (CT755Cell27.leafHi ⟨215, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨215, by decide⟩ i)
      (CT755Cell27.leafHi ⟨215, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5277 (main, cell 27 pos 216): `deltaX > 0` on the leaf box. -/
theorem dxp_5277 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨216, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨216, by decide⟩ i)
      (CT755Cell27.leafHi ⟨216, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨216, by decide⟩ i)
      (CT755Cell27.leafHi ⟨216, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5278 (main, cell 27 pos 217): `deltaX > 0` on the leaf box. -/
theorem dxp_5278 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨217, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨217, by decide⟩ i)
      (CT755Cell27.leafHi ⟨217, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨217, by decide⟩ i)
      (CT755Cell27.leafHi ⟨217, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5279 (main, cell 27 pos 218): `deltaX > 0` on the leaf box. -/
theorem dxp_5279 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨218, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨218, by decide⟩ i)
      (CT755Cell27.leafHi ⟨218, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨218, by decide⟩ i)
      (CT755Cell27.leafHi ⟨218, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5282 (main, cell 27 pos 221): `deltaX > 0` on the leaf box. -/
theorem dxp_5282 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨221, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨221, by decide⟩ i)
      (CT755Cell27.leafHi ⟨221, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨221, by decide⟩ i)
      (CT755Cell27.leafHi ⟨221, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5283 (main, cell 27 pos 222): `deltaX > 0` on the leaf box. -/
theorem dxp_5283 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨222, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨222, by decide⟩ i)
      (CT755Cell27.leafHi ⟨222, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨222, by decide⟩ i)
      (CT755Cell27.leafHi ⟨222, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5284 (main, cell 27 pos 223): `deltaX > 0` on the leaf box. -/
theorem dxp_5284 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨223, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨223, by decide⟩ i)
      (CT755Cell27.leafHi ⟨223, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨223, by decide⟩ i)
      (CT755Cell27.leafHi ⟨223, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5285 (main, cell 27 pos 224): `deltaX > 0` on the leaf box. -/
theorem dxp_5285 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨224, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨224, by decide⟩ i)
      (CT755Cell27.leafHi ⟨224, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨224, by decide⟩ i)
      (CT755Cell27.leafHi ⟨224, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5286 (main, cell 27 pos 225): `deltaX > 0` on the leaf box. -/
theorem dxp_5286 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨225, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨225, by decide⟩ i)
      (CT755Cell27.leafHi ⟨225, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨225, by decide⟩ i)
      (CT755Cell27.leafHi ⟨225, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5287 (main, cell 27 pos 226): `deltaX > 0` on the leaf box. -/
theorem dxp_5287 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨226, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨226, by decide⟩ i)
      (CT755Cell27.leafHi ⟨226, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨226, by decide⟩ i)
      (CT755Cell27.leafHi ⟨226, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5288 (main, cell 27 pos 227): `deltaX > 0` on the leaf box. -/
theorem dxp_5288 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨227, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨227, by decide⟩ i)
      (CT755Cell27.leafHi ⟨227, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨227, by decide⟩ i)
      (CT755Cell27.leafHi ⟨227, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5291 (main, cell 27 pos 230): `deltaX > 0` on the leaf box. -/
theorem dxp_5291 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨230, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨230, by decide⟩ i)
      (CT755Cell27.leafHi ⟨230, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨230, by decide⟩ i)
      (CT755Cell27.leafHi ⟨230, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5292 (main, cell 27 pos 231): `deltaX > 0` on the leaf box. -/
theorem dxp_5292 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨231, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨231, by decide⟩ i)
      (CT755Cell27.leafHi ⟨231, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨231, by decide⟩ i)
      (CT755Cell27.leafHi ⟨231, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5293 (main, cell 27 pos 232): `deltaX > 0` on the leaf box. -/
theorem dxp_5293 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨232, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨232, by decide⟩ i)
      (CT755Cell27.leafHi ⟨232, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨232, by decide⟩ i)
      (CT755Cell27.leafHi ⟨232, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5294 (main, cell 27 pos 233): `deltaX > 0` on the leaf box. -/
theorem dxp_5294 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨233, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨233, by decide⟩ i)
      (CT755Cell27.leafHi ⟨233, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨233, by decide⟩ i)
      (CT755Cell27.leafHi ⟨233, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5295 (main, cell 27 pos 234): `deltaX > 0` on the leaf box. -/
theorem dxp_5295 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨234, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨234, by decide⟩ i)
      (CT755Cell27.leafHi ⟨234, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨234, by decide⟩ i)
      (CT755Cell27.leafHi ⟨234, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5296 (main, cell 27 pos 235): `deltaX > 0` on the leaf box. -/
theorem dxp_5296 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨235, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨235, by decide⟩ i)
      (CT755Cell27.leafHi ⟨235, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨235, by decide⟩ i)
      (CT755Cell27.leafHi ⟨235, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5297 (main, cell 27 pos 236): `deltaX > 0` on the leaf box. -/
theorem dxp_5297 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨236, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨236, by decide⟩ i)
      (CT755Cell27.leafHi ⟨236, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨236, by decide⟩ i)
      (CT755Cell27.leafHi ⟨236, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5300 (main, cell 27 pos 239): `deltaX > 0` on the leaf box. -/
theorem dxp_5300 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨239, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨239, by decide⟩ i)
      (CT755Cell27.leafHi ⟨239, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨239, by decide⟩ i)
      (CT755Cell27.leafHi ⟨239, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5301 (main, cell 27 pos 240): `deltaX > 0` on the leaf box. -/
theorem dxp_5301 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨240, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨240, by decide⟩ i)
      (CT755Cell27.leafHi ⟨240, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨240, by decide⟩ i)
      (CT755Cell27.leafHi ⟨240, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5302 (main, cell 27 pos 241): `deltaX > 0` on the leaf box. -/
theorem dxp_5302 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨241, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨241, by decide⟩ i)
      (CT755Cell27.leafHi ⟨241, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨241, by decide⟩ i)
      (CT755Cell27.leafHi ⟨241, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5303 (main, cell 27 pos 242): `deltaX > 0` on the leaf box. -/
theorem dxp_5303 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨242, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨242, by decide⟩ i)
      (CT755Cell27.leafHi ⟨242, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨242, by decide⟩ i)
      (CT755Cell27.leafHi ⟨242, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5304 (main, cell 27 pos 243): `deltaX > 0` on the leaf box. -/
theorem dxp_5304 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨243, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨243, by decide⟩ i)
      (CT755Cell27.leafHi ⟨243, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨243, by decide⟩ i)
      (CT755Cell27.leafHi ⟨243, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5305 (main, cell 27 pos 244): `deltaX > 0` on the leaf box. -/
theorem dxp_5305 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨244, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨244, by decide⟩ i)
      (CT755Cell27.leafHi ⟨244, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨244, by decide⟩ i)
      (CT755Cell27.leafHi ⟨244, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5306 (main, cell 27 pos 245): `deltaX > 0` on the leaf box. -/
theorem dxp_5306 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨245, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨245, by decide⟩ i)
      (CT755Cell27.leafHi ⟨245, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨245, by decide⟩ i)
      (CT755Cell27.leafHi ⟨245, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5307 (main, cell 27 pos 246): `deltaX > 0` on the leaf box. -/
theorem dxp_5307 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨246, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨246, by decide⟩ i)
      (CT755Cell27.leafHi ⟨246, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨246, by decide⟩ i)
      (CT755Cell27.leafHi ⟨246, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5310 (main, cell 27 pos 249): `deltaX > 0` on the leaf box. -/
theorem dxp_5310 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨249, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨249, by decide⟩ i)
      (CT755Cell27.leafHi ⟨249, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨249, by decide⟩ i)
      (CT755Cell27.leafHi ⟨249, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5311 (main, cell 27 pos 250): `deltaX > 0` on the leaf box. -/
theorem dxp_5311 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨250, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨250, by decide⟩ i)
      (CT755Cell27.leafHi ⟨250, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨250, by decide⟩ i)
      (CT755Cell27.leafHi ⟨250, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5312 (main, cell 27 pos 251): `deltaX > 0` on the leaf box. -/
theorem dxp_5312 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨251, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨251, by decide⟩ i)
      (CT755Cell27.leafHi ⟨251, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨251, by decide⟩ i)
      (CT755Cell27.leafHi ⟨251, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5313 (main, cell 27 pos 252): `deltaX > 0` on the leaf box. -/
theorem dxp_5313 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨252, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨252, by decide⟩ i)
      (CT755Cell27.leafHi ⟨252, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨252, by decide⟩ i)
      (CT755Cell27.leafHi ⟨252, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5316 (main, cell 27 pos 255): `deltaX > 0` on the leaf box. -/
theorem dxp_5316 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨255, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨255, by decide⟩ i)
      (CT755Cell27.leafHi ⟨255, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨255, by decide⟩ i)
      (CT755Cell27.leafHi ⟨255, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5317 (main, cell 27 pos 256): `deltaX > 0` on the leaf box. -/
theorem dxp_5317 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨256, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨256, by decide⟩ i)
      (CT755Cell27.leafHi ⟨256, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨256, by decide⟩ i)
      (CT755Cell27.leafHi ⟨256, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5318 (main, cell 27 pos 257): `deltaX > 0` on the leaf box. -/
theorem dxp_5318 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨257, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨257, by decide⟩ i)
      (CT755Cell27.leafHi ⟨257, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨257, by decide⟩ i)
      (CT755Cell27.leafHi ⟨257, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 5319 (main, cell 27 pos 258): `deltaX > 0` on the leaf box. -/
theorem dxp_5319 (x : Fin 6 → ℝ)
    (hx : (CT755Cell27.leafB ⟨258, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell27.leafLo ⟨258, by decide⟩ i)
      (CT755Cell27.leafHi ⟨258, by decide⟩ i))
    (fun i => halfQ (CT755Cell27.leafLo ⟨258, by decide⟩ i)
      (CT755Cell27.leafHi ⟨258, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- The cell leaves as one dispatch. -/
theorem all_leaves (j : Fin 260) : ∀ x : Fin 6 → ℝ,
    (CT755Cell27.leafB j).mem x → SB755.P x := by
  intro x hx
  fin_cases j
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5061.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5062.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨2, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨2, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L5063.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨3, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨3, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B2.L5064.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨4, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨4, by decide⟩ i)
        (hx i).1)
      (dxp_5065 x hx)
      (P2LmainB97.L5065.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5066.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨6, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨6, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B2.L5067.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5068.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨8, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨8, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L5069.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨9, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨9, by decide⟩ i)
        (hx i).1)
      (dxp_5070 x hx)
      (P2LmainB97.L5070.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5071.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5072.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨12, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨12, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L5073.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨13, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨13, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L5074.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨14, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨14, by decide⟩ i)
        (hx i).1)
      (dxp_5075 x hx)
      (P2LmainB97.L5075.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5076.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5077.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨17, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨17, by decide⟩ i)
        (hx i).1)
      (dxp_5078 x hx)
      (P2LmainB97.L5078.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨18, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨18, by decide⟩ i)
        (hx i).1)
      (dxp_5079 x hx)
      (P2LmainB97.L5079.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨19, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨19, by decide⟩ i)
        (hx i).1)
      (dxp_5080 x hx)
      (P2LmainB97.L5080.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5081.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5082.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨22, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨22, by decide⟩ i)
        (hx i).1)
      (dxp_5083 x hx)
      (P2LmainB97.L5083.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨23, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨23, by decide⟩ i)
        (hx i).1)
      (dxp_5084 x hx)
      (P2LmainB97.L5084.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨24, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨24, by decide⟩ i)
        (hx i).1)
      (dxp_5085 x hx)
      (P2LmainB97.L5085.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨25, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨25, by decide⟩ i)
        (hx i).1)
      (dxp_5086 x hx)
      (P2LmainB97.L5086.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5087.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5088.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨28, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨28, by decide⟩ i)
        (hx i).1)
      (dxp_5089 x hx)
      (P2LmainB97.L5089.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5090.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5091.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨31, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨31, by decide⟩ i)
        (hx i).1)
      (dxp_5092 x hx)
      (P2LmainB97.L5092.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨32, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨32, by decide⟩ i)
        (hx i).1)
      (dxp_5093 x hx)
      (P2LmainB97.L5093.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5094.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5095.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨35, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨35, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B2.L5096.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨36, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨36, by decide⟩ i)
        (hx i).1)
      (dxp_5097 x hx)
      (P2LmainB98.L5097.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨37, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨37, by decide⟩ i)
        (hx i).1)
      (dxp_5098 x hx)
      (P2LmainB98.L5098.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5099.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨39, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨39, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B2.L5100.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5101.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨41, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨41, by decide⟩ i)
        (hx i).1)
      (dxp_5102 x hx)
      (P2LmainB98.L5102.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5103.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5104.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨44, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨44, by decide⟩ i)
        (hx i).1)
      (dxp_5105 x hx)
      (P2LmainB98.L5105.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨45, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨45, by decide⟩ i)
        (hx i).1)
      (dxp_5106 x hx)
      (P2LmainB98.L5106.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5107.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5108.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨48, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨48, by decide⟩ i)
        (hx i).1)
      (dxp_5109 x hx)
      (P2LmainB98.L5109.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5110.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5111.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨51, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨51, by decide⟩ i)
        (hx i).1)
      (dxp_5112 x hx)
      (P2LmainB98.L5112.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨52, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨52, by decide⟩ i)
        (hx i).1)
      (dxp_5113 x hx)
      (P2LmainB98.L5113.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5114.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨54, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨54, by decide⟩ i)
        (hx i).1)
      (dxp_5115 x hx)
      (P2LmainB98.L5115.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5116.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5117.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨57, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨57, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B2.L5118.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5119.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5120.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5121.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5122.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5123.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5124.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5125.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5126.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5127.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5128.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5129.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5130.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨70, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨70, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B2.L5131.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5132.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5133.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5134.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5135.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5136.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5137.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5138.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5139.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨79, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨79, by decide⟩ i)
        (hx i).1)
      (dxp_5140 x hx)
      (P2LmainB98.L5140.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5141.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5142.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5143.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5144.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨84, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨84, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L5145.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨85, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨85, by decide⟩ i)
        (hx i).1)
      (dxp_5146 x hx)
      (P2LmainB98.L5146.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5147.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5148.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨88, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨88, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B5.L5149.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨89, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨89, by decide⟩ i)
        (hx i).1)
      (dxp_5150 x hx)
      (P2LmainB98.L5150.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5151.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5152.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨92, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨92, by decide⟩ i)
        (hx i).1)
      (dxp_5153 x hx)
      (P2LmainB98.L5153.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5154.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨94, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨94, by decide⟩ i)
        (hx i).1)
      (dxp_5155 x hx)
      (P2LmainB98.L5155.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5156.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨96, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨96, by decide⟩ i)
        (hx i).1)
      (dxp_5157 x hx)
      (P2LmainB98.L5157.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨97, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨97, by decide⟩ i)
        (hx i).1)
      (dxp_5158 x hx)
      (P2LmainB98.L5158.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨98, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨98, by decide⟩ i)
        (hx i).1)
      (dxp_5159 x hx)
      (P2LmainB98.L5159.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨99, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨99, by decide⟩ i)
        (hx i).1)
      (dxp_5160 x hx)
      (P2LmainB98.L5160.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨100, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨100, by decide⟩ i)
        (hx i).1)
      (dxp_5161 x hx)
      (P2LmainB98.L5161.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨101, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨101, by decide⟩ i)
        (hx i).1)
      (dxp_5162 x hx)
      (P2LmainB98.L5162.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨102, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨102, by decide⟩ i)
        (hx i).1)
      (dxp_5163 x hx)
      (P2LmainB98.L5163.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨103, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨103, by decide⟩ i)
        (hx i).1)
      (dxp_5164 x hx)
      (P2LmainB98.L5164.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5165.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5166.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5167.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5168.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5169.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5170.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5171.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5172.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5173.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5174.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5175.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨115, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨115, by decide⟩ i)
        (hx i).1)
      (dxp_5176 x hx)
      (P2LmainB98.L5176.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5177.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨117, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨117, by decide⟩ i)
        (hx i).1)
      (dxp_5178 x hx)
      (P2LmainB98.L5178.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5179.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨119, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨119, by decide⟩ i)
        (hx i).1)
      (dxp_5180 x hx)
      (P2LmainB98.L5180.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5181.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨121, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨121, by decide⟩ i)
        (hx i).1)
      (dxp_5182 x hx)
      (P2LmainB99.L5182.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨122, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨122, by decide⟩ i)
        (hx i).1)
      (dxp_5183 x hx)
      (P2LmainB99.L5183.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨123, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨123, by decide⟩ i)
        (hx i).1)
      (dxp_5184 x hx)
      (P2LmainB99.L5184.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5185.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5186.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5187.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨127, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨127, by decide⟩ i)
        (hx i).1)
      (dxp_5188 x hx)
      (P2LmainB99.L5188.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨128, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨128, by decide⟩ i)
        (hx i).1)
      (dxp_5189 x hx)
      (P2LmainB99.L5189.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5190.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5191.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨131, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨131, by decide⟩ i)
        (hx i).1)
      (dxp_5192 x hx)
      (P2LmainB99.L5192.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨132, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨132, by decide⟩ i)
        (hx i).1)
      (dxp_5193 x hx)
      (P2LmainB99.L5193.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5194.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨134, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨134, by decide⟩ i)
        (hx i).1)
      (dxp_5195 x hx)
      (P2LmainB99.L5195.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨135, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨135, by decide⟩ i)
        (hx i).1)
      (dxp_5196 x hx)
      (P2LmainB99.L5196.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨136, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨136, by decide⟩ i)
        (hx i).1)
      (dxp_5197 x hx)
      (P2LmainB99.L5197.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5198.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨138, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨138, by decide⟩ i)
        (hx i).1)
      (dxp_5199 x hx)
      (P2LmainB99.L5199.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨139, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨139, by decide⟩ i)
        (hx i).1)
      (dxp_5200 x hx)
      (P2LmainB99.L5200.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨140, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨140, by decide⟩ i)
        (hx i).1)
      (dxp_5201 x hx)
      (P2LmainB99.L5201.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨141, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨141, by decide⟩ i)
        (hx i).1)
      (dxp_5202 x hx)
      (P2LmainB99.L5202.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨142, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨142, by decide⟩ i)
        (hx i).1)
      (dxp_5203 x hx)
      (P2LmainB99.L5203.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨143, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨143, by decide⟩ i)
        (hx i).1)
      (dxp_5204 x hx)
      (P2LmainB99.L5204.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨144, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨144, by decide⟩ i)
        (hx i).1)
      (dxp_5205 x hx)
      (P2LmainB99.L5205.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5206.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5207.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5208.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5209.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5210.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5211.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5212.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨152, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨152, by decide⟩ i)
        (hx i).1)
      (dxp_5213 x hx)
      (P2LmainB99.L5213.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5214.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5215.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨155, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨155, by decide⟩ i)
        (hx i).1)
      (dxp_5216 x hx)
      (P2LmainB99.L5216.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5217.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨157, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨157, by decide⟩ i)
        (hx i).1)
      (dxp_5218 x hx)
      (P2LmainB99.L5218.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5219.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨159, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨159, by decide⟩ i)
        (hx i).1)
      (dxp_5220 x hx)
      (P2LmainB99.L5220.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5221.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨161, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨161, by decide⟩ i)
        (hx i).1)
      (dxp_5222 x hx)
      (P2LmainB99.L5222.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨162, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨162, by decide⟩ i)
        (hx i).1)
      (dxp_5223 x hx)
      (P2LmainB99.L5223.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨163, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨163, by decide⟩ i)
        (hx i).1)
      (dxp_5224 x hx)
      (P2LmainB99.L5224.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5225.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5226.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨166, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨166, by decide⟩ i)
        (hx i).1)
      (dxp_5227 x hx)
      (P2LmainB99.L5227.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨167, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨167, by decide⟩ i)
        (hx i).1)
      (dxp_5228 x hx)
      (P2LmainB100.L5228.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨168, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨168, by decide⟩ i)
        (hx i).1)
      (dxp_5229 x hx)
      (P2LmainB100.L5229.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨169, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨169, by decide⟩ i)
        (hx i).1)
      (dxp_5230 x hx)
      (P2LmainB100.L5230.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨170, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨170, by decide⟩ i)
        (hx i).1)
      (dxp_5231 x hx)
      (P2LmainB100.L5231.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5232.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5233.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨173, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨173, by decide⟩ i)
        (hx i).1)
      (dxp_5234 x hx)
      (P2LmainB100.L5234.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨174, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨174, by decide⟩ i)
        (hx i).1)
      (dxp_5235 x hx)
      (P2LmainB100.L5235.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨175, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨175, by decide⟩ i)
        (hx i).1)
      (dxp_5236 x hx)
      (P2LmainB100.L5236.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨176, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨176, by decide⟩ i)
        (hx i).1)
      (dxp_5237 x hx)
      (P2LmainB100.L5237.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨177, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨177, by decide⟩ i)
        (hx i).1)
      (dxp_5238 x hx)
      (P2LmainB100.L5238.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5239.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5240.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5241.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨181, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨181, by decide⟩ i)
        (hx i).1)
      (dxp_5242 x hx)
      (P2LmainB100.L5242.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨182, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨182, by decide⟩ i)
        (hx i).1)
      (dxp_5243 x hx)
      (P2LmainB100.L5243.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5244.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨184, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨184, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B2.L5245.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨185, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨185, by decide⟩ i)
        (hx i).1)
      (dxp_5246 x hx)
      (P2LmainB100.L5246.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨186, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨186, by decide⟩ i)
        (hx i).1)
      (dxp_5247 x hx)
      (P2LmainB100.L5247.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨187, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨187, by decide⟩ i)
        (hx i).1)
      (dxp_5248 x hx)
      (P2LmainB100.L5248.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨188, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨188, by decide⟩ i)
        (hx i).1)
      (dxp_5249 x hx)
      (P2LmainB100.L5249.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨189, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨189, by decide⟩ i)
        (hx i).1)
      (dxp_5250 x hx)
      (P2LmainB100.L5250.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨190, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨190, by decide⟩ i)
        (hx i).1)
      (dxp_5251 x hx)
      (P2LmainB100.L5251.target_pos x hx)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨191, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨191, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B2.L5252.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨192, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨192, by decide⟩ i)
        (hx i).1)
      (dxp_5253 x hx)
      (P2LmainB100.L5253.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨193, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨193, by decide⟩ i)
        (hx i).1)
      (dxp_5254 x hx)
      (P2LmainB100.L5254.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨194, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨194, by decide⟩ i)
        (hx i).1)
      (dxp_5255 x hx)
      (P2LmainB100.L5255.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5256.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5257.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨197, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨197, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B2.L5258.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5259.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨199, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨199, by decide⟩ i)
        (hx i).1)
      (dxp_5260 x hx)
      (P2LmainB100.L5260.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5261.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5262.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨202, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨202, by decide⟩ i)
        (hx i).1)
      (dxp_5263 x hx)
      (P2LmainB100.L5263.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5264.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨204, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨204, by decide⟩ i)
        (hx i).1)
      (dxp_5265 x hx)
      (P2LmainB100.L5265.target_pos x hx)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨205, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨205, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B2.L5266.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨206, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨206, by decide⟩ i)
        (hx i).1)
      (dxp_5267 x hx)
      (P2LmainB100.L5267.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5268.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨208, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨208, by decide⟩ i)
        (hx i).1)
      (dxp_5269 x hx)
      (P2LmainB100.L5269.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B2.L5270.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨210, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨210, by decide⟩ i)
        (hx i).1)
      (dxp_5271 x hx)
      (P2LmainB101.L5271.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5272.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5273.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨213, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨213, by decide⟩ i)
        (hx i).1)
      (dxp_5274 x hx)
      (P2LmainB101.L5274.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨214, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨214, by decide⟩ i)
        (hx i).1)
      (dxp_5275 x hx)
      (P2LmainB101.L5275.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨215, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨215, by decide⟩ i)
        (hx i).1)
      (dxp_5276 x hx)
      (P2LmainB101.L5276.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨216, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨216, by decide⟩ i)
        (hx i).1)
      (dxp_5277 x hx)
      (P2LmainB101.L5277.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨217, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨217, by decide⟩ i)
        (hx i).1)
      (dxp_5278 x hx)
      (P2LmainB101.L5278.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨218, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨218, by decide⟩ i)
        (hx i).1)
      (dxp_5279 x hx)
      (P2LmainB101.L5279.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5280.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5281.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨221, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨221, by decide⟩ i)
        (hx i).1)
      (dxp_5282 x hx)
      (P2LmainB101.L5282.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨222, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨222, by decide⟩ i)
        (hx i).1)
      (dxp_5283 x hx)
      (P2LmainB101.L5283.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨223, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨223, by decide⟩ i)
        (hx i).1)
      (dxp_5284 x hx)
      (P2LmainB101.L5284.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨224, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨224, by decide⟩ i)
        (hx i).1)
      (dxp_5285 x hx)
      (P2LmainB101.L5285.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨225, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨225, by decide⟩ i)
        (hx i).1)
      (dxp_5286 x hx)
      (P2LmainB101.L5286.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨226, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨226, by decide⟩ i)
        (hx i).1)
      (dxp_5287 x hx)
      (P2LmainB101.L5287.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨227, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨227, by decide⟩ i)
        (hx i).1)
      (dxp_5288 x hx)
      (P2LmainB101.L5288.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B3.L5289.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L5290.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨230, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨230, by decide⟩ i)
        (hx i).1)
      (dxp_5291 x hx)
      (P2LmainB101.L5291.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨231, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨231, by decide⟩ i)
        (hx i).1)
      (dxp_5292 x hx)
      (P2LmainB101.L5292.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨232, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨232, by decide⟩ i)
        (hx i).1)
      (dxp_5293 x hx)
      (P2LmainB101.L5293.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨233, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨233, by decide⟩ i)
        (hx i).1)
      (dxp_5294 x hx)
      (P2LmainB101.L5294.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨234, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨234, by decide⟩ i)
        (hx i).1)
      (dxp_5295 x hx)
      (P2LmainB101.L5295.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨235, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨235, by decide⟩ i)
        (hx i).1)
      (dxp_5296 x hx)
      (P2LmainB101.L5296.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨236, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨236, by decide⟩ i)
        (hx i).1)
      (dxp_5297 x hx)
      (P2LmainB101.L5297.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L5298.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L5299.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨239, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨239, by decide⟩ i)
        (hx i).1)
      (dxp_5300 x hx)
      (P2LmainB101.L5300.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨240, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨240, by decide⟩ i)
        (hx i).1)
      (dxp_5301 x hx)
      (P2LmainB101.L5301.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨241, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨241, by decide⟩ i)
        (hx i).1)
      (dxp_5302 x hx)
      (P2LmainB101.L5302.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨242, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨242, by decide⟩ i)
        (hx i).1)
      (dxp_5303 x hx)
      (P2LmainB101.L5303.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨243, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨243, by decide⟩ i)
        (hx i).1)
      (dxp_5304 x hx)
      (P2LmainB102.L5304.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨244, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨244, by decide⟩ i)
        (hx i).1)
      (dxp_5305 x hx)
      (P2LmainB102.L5305.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨245, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨245, by decide⟩ i)
        (hx i).1)
      (dxp_5306 x hx)
      (P2LmainB102.L5306.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨246, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨246, by decide⟩ i)
        (hx i).1)
      (dxp_5307 x hx)
      (P2LmainB102.L5307.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L5308.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L5309.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨249, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨249, by decide⟩ i)
        (hx i).1)
      (dxp_5310 x hx)
      (P2LmainB102.L5310.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨250, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨250, by decide⟩ i)
        (hx i).1)
      (dxp_5311 x hx)
      (P2LmainB102.L5311.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨251, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨251, by decide⟩ i)
        (hx i).1)
      (dxp_5312 x hx)
      (P2LmainB102.L5312.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨252, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨252, by decide⟩ i)
        (hx i).1)
      (dxp_5313 x hx)
      (P2LmainB102.L5313.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L5314.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L5315.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨255, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨255, by decide⟩ i)
        (hx i).1)
      (dxp_5316 x hx)
      (P2LmainB102.L5316.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨256, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨256, by decide⟩ i)
        (hx i).1)
      (dxp_5317 x hx)
      (P2LmainB102.L5317.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨257, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨257, by decide⟩ i)
        (hx i).1)
      (dxp_5318 x hx)
      (P2LmainB102.L5318.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell27.leafLo ⟨258, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨258, by decide⟩ i)
        (hx i).1)
      (dxp_5319 x hx)
      (P2LmainB102.L5319.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B4.L5320.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)

/-- **Cell cover**: the whole cell box satisfies the cover predicate. -/
theorem cell_cover (x : Fin 6 → ℝ) (hx : (SB755.cellBox 27).mem x) :
    SB755.P x :=
  CT755Cell27.coverTree_covers (fun j => all_leaves j) x hx

end

#print axioms cell_cover

end RT755Cell27
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
