/-
P2RT17 — lane `t11-222-land-w1` (2026-12-06).

Cell 17: 222 leaves (main:122, c234:5, c126:24, c135:18, s56:53).
Per-leaf disjunct dispatch + the cell cover through `CT755Cell17.coverTree`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.DeltaXTaylor
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Disj
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc126B2
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc135B8
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc234B1
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB52
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB53
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB54
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB55
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB56
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB57
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Ls56B2

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot755
namespace RT755Cell17

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero toQ_lt toQ_dZero)

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section

/-- Every cell leaf box has a strictly positive lower corner. -/
theorem leafLo_pos (j : Fin 222) (i : Fin 6) :
    (0 : ℚ) < ((CT755Cell17.leafLo j i).toQ) := by
  have h : (dZero.lt (CT755Cell17.leafLo j i)) = true := by
    revert j i
    decide +kernel
  have h2 := (toQ_lt dZero (CT755Cell17.leafLo j i)).mp h
  rwa [toQ_dZero] at h2

/-- Leaf 3068 (main, cell 17 pos 5): `deltaX > 0` on the leaf box. -/
theorem dxp_3068 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨5, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨5, by decide⟩ i)
      (CT755Cell17.leafHi ⟨5, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨5, by decide⟩ i)
      (CT755Cell17.leafHi ⟨5, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3073 (main, cell 17 pos 10): `deltaX > 0` on the leaf box. -/
theorem dxp_3073 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨10, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨10, by decide⟩ i)
      (CT755Cell17.leafHi ⟨10, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨10, by decide⟩ i)
      (CT755Cell17.leafHi ⟨10, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3074 (main, cell 17 pos 11): `deltaX > 0` on the leaf box. -/
theorem dxp_3074 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨11, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨11, by decide⟩ i)
      (CT755Cell17.leafHi ⟨11, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨11, by decide⟩ i)
      (CT755Cell17.leafHi ⟨11, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3075 (main, cell 17 pos 12): `deltaX > 0` on the leaf box. -/
theorem dxp_3075 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨12, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨12, by decide⟩ i)
      (CT755Cell17.leafHi ⟨12, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨12, by decide⟩ i)
      (CT755Cell17.leafHi ⟨12, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3079 (main, cell 17 pos 16): `deltaX > 0` on the leaf box. -/
theorem dxp_3079 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨16, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨16, by decide⟩ i)
      (CT755Cell17.leafHi ⟨16, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨16, by decide⟩ i)
      (CT755Cell17.leafHi ⟨16, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3080 (main, cell 17 pos 17): `deltaX > 0` on the leaf box. -/
theorem dxp_3080 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨17, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨17, by decide⟩ i)
      (CT755Cell17.leafHi ⟨17, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨17, by decide⟩ i)
      (CT755Cell17.leafHi ⟨17, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3085 (main, cell 17 pos 22): `deltaX > 0` on the leaf box. -/
theorem dxp_3085 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨22, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨22, by decide⟩ i)
      (CT755Cell17.leafHi ⟨22, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨22, by decide⟩ i)
      (CT755Cell17.leafHi ⟨22, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3086 (main, cell 17 pos 23): `deltaX > 0` on the leaf box. -/
theorem dxp_3086 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨23, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨23, by decide⟩ i)
      (CT755Cell17.leafHi ⟨23, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨23, by decide⟩ i)
      (CT755Cell17.leafHi ⟨23, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3087 (main, cell 17 pos 24): `deltaX > 0` on the leaf box. -/
theorem dxp_3087 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨24, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨24, by decide⟩ i)
      (CT755Cell17.leafHi ⟨24, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨24, by decide⟩ i)
      (CT755Cell17.leafHi ⟨24, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3090 (main, cell 17 pos 27): `deltaX > 0` on the leaf box. -/
theorem dxp_3090 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨27, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨27, by decide⟩ i)
      (CT755Cell17.leafHi ⟨27, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨27, by decide⟩ i)
      (CT755Cell17.leafHi ⟨27, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3091 (main, cell 17 pos 28): `deltaX > 0` on the leaf box. -/
theorem dxp_3091 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨28, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨28, by decide⟩ i)
      (CT755Cell17.leafHi ⟨28, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨28, by decide⟩ i)
      (CT755Cell17.leafHi ⟨28, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3092 (main, cell 17 pos 29): `deltaX > 0` on the leaf box. -/
theorem dxp_3092 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨29, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨29, by decide⟩ i)
      (CT755Cell17.leafHi ⟨29, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨29, by decide⟩ i)
      (CT755Cell17.leafHi ⟨29, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3093 (main, cell 17 pos 30): `deltaX > 0` on the leaf box. -/
theorem dxp_3093 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨30, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨30, by decide⟩ i)
      (CT755Cell17.leafHi ⟨30, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨30, by decide⟩ i)
      (CT755Cell17.leafHi ⟨30, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3096 (main, cell 17 pos 33): `deltaX > 0` on the leaf box. -/
theorem dxp_3096 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨33, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨33, by decide⟩ i)
      (CT755Cell17.leafHi ⟨33, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨33, by decide⟩ i)
      (CT755Cell17.leafHi ⟨33, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3097 (main, cell 17 pos 34): `deltaX > 0` on the leaf box. -/
theorem dxp_3097 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨34, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨34, by decide⟩ i)
      (CT755Cell17.leafHi ⟨34, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨34, by decide⟩ i)
      (CT755Cell17.leafHi ⟨34, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3098 (main, cell 17 pos 35): `deltaX > 0` on the leaf box. -/
theorem dxp_3098 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨35, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨35, by decide⟩ i)
      (CT755Cell17.leafHi ⟨35, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨35, by decide⟩ i)
      (CT755Cell17.leafHi ⟨35, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3099 (main, cell 17 pos 36): `deltaX > 0` on the leaf box. -/
theorem dxp_3099 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨36, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨36, by decide⟩ i)
      (CT755Cell17.leafHi ⟨36, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨36, by decide⟩ i)
      (CT755Cell17.leafHi ⟨36, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3102 (main, cell 17 pos 39): `deltaX > 0` on the leaf box. -/
theorem dxp_3102 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨39, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨39, by decide⟩ i)
      (CT755Cell17.leafHi ⟨39, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨39, by decide⟩ i)
      (CT755Cell17.leafHi ⟨39, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3103 (main, cell 17 pos 40): `deltaX > 0` on the leaf box. -/
theorem dxp_3103 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨40, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨40, by decide⟩ i)
      (CT755Cell17.leafHi ⟨40, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨40, by decide⟩ i)
      (CT755Cell17.leafHi ⟨40, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3104 (main, cell 17 pos 41): `deltaX > 0` on the leaf box. -/
theorem dxp_3104 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨41, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨41, by decide⟩ i)
      (CT755Cell17.leafHi ⟨41, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨41, by decide⟩ i)
      (CT755Cell17.leafHi ⟨41, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3105 (main, cell 17 pos 42): `deltaX > 0` on the leaf box. -/
theorem dxp_3105 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨42, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨42, by decide⟩ i)
      (CT755Cell17.leafHi ⟨42, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨42, by decide⟩ i)
      (CT755Cell17.leafHi ⟨42, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3106 (main, cell 17 pos 43): `deltaX > 0` on the leaf box. -/
theorem dxp_3106 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨43, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨43, by decide⟩ i)
      (CT755Cell17.leafHi ⟨43, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨43, by decide⟩ i)
      (CT755Cell17.leafHi ⟨43, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3107 (main, cell 17 pos 44): `deltaX > 0` on the leaf box. -/
theorem dxp_3107 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨44, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨44, by decide⟩ i)
      (CT755Cell17.leafHi ⟨44, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨44, by decide⟩ i)
      (CT755Cell17.leafHi ⟨44, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3108 (main, cell 17 pos 45): `deltaX > 0` on the leaf box. -/
theorem dxp_3108 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨45, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨45, by decide⟩ i)
      (CT755Cell17.leafHi ⟨45, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨45, by decide⟩ i)
      (CT755Cell17.leafHi ⟨45, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3109 (main, cell 17 pos 46): `deltaX > 0` on the leaf box. -/
theorem dxp_3109 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨46, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨46, by decide⟩ i)
      (CT755Cell17.leafHi ⟨46, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨46, by decide⟩ i)
      (CT755Cell17.leafHi ⟨46, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3113 (main, cell 17 pos 50): `deltaX > 0` on the leaf box. -/
theorem dxp_3113 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨50, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨50, by decide⟩ i)
      (CT755Cell17.leafHi ⟨50, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨50, by decide⟩ i)
      (CT755Cell17.leafHi ⟨50, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3116 (main, cell 17 pos 53): `deltaX > 0` on the leaf box. -/
theorem dxp_3116 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨53, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨53, by decide⟩ i)
      (CT755Cell17.leafHi ⟨53, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨53, by decide⟩ i)
      (CT755Cell17.leafHi ⟨53, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3117 (main, cell 17 pos 54): `deltaX > 0` on the leaf box. -/
theorem dxp_3117 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨54, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨54, by decide⟩ i)
      (CT755Cell17.leafHi ⟨54, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨54, by decide⟩ i)
      (CT755Cell17.leafHi ⟨54, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3119 (main, cell 17 pos 56): `deltaX > 0` on the leaf box. -/
theorem dxp_3119 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨56, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨56, by decide⟩ i)
      (CT755Cell17.leafHi ⟨56, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨56, by decide⟩ i)
      (CT755Cell17.leafHi ⟨56, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3122 (main, cell 17 pos 59): `deltaX > 0` on the leaf box. -/
theorem dxp_3122 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨59, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨59, by decide⟩ i)
      (CT755Cell17.leafHi ⟨59, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨59, by decide⟩ i)
      (CT755Cell17.leafHi ⟨59, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3123 (main, cell 17 pos 60): `deltaX > 0` on the leaf box. -/
theorem dxp_3123 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨60, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨60, by decide⟩ i)
      (CT755Cell17.leafHi ⟨60, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨60, by decide⟩ i)
      (CT755Cell17.leafHi ⟨60, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3124 (main, cell 17 pos 61): `deltaX > 0` on the leaf box. -/
theorem dxp_3124 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨61, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨61, by decide⟩ i)
      (CT755Cell17.leafHi ⟨61, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨61, by decide⟩ i)
      (CT755Cell17.leafHi ⟨61, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3125 (main, cell 17 pos 62): `deltaX > 0` on the leaf box. -/
theorem dxp_3125 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨62, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨62, by decide⟩ i)
      (CT755Cell17.leafHi ⟨62, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨62, by decide⟩ i)
      (CT755Cell17.leafHi ⟨62, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3128 (main, cell 17 pos 65): `deltaX > 0` on the leaf box. -/
theorem dxp_3128 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨65, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨65, by decide⟩ i)
      (CT755Cell17.leafHi ⟨65, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨65, by decide⟩ i)
      (CT755Cell17.leafHi ⟨65, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3129 (main, cell 17 pos 66): `deltaX > 0` on the leaf box. -/
theorem dxp_3129 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨66, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨66, by decide⟩ i)
      (CT755Cell17.leafHi ⟨66, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨66, by decide⟩ i)
      (CT755Cell17.leafHi ⟨66, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3130 (main, cell 17 pos 67): `deltaX > 0` on the leaf box. -/
theorem dxp_3130 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨67, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨67, by decide⟩ i)
      (CT755Cell17.leafHi ⟨67, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨67, by decide⟩ i)
      (CT755Cell17.leafHi ⟨67, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3133 (main, cell 17 pos 70): `deltaX > 0` on the leaf box. -/
theorem dxp_3133 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨70, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨70, by decide⟩ i)
      (CT755Cell17.leafHi ⟨70, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨70, by decide⟩ i)
      (CT755Cell17.leafHi ⟨70, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3134 (main, cell 17 pos 71): `deltaX > 0` on the leaf box. -/
theorem dxp_3134 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨71, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨71, by decide⟩ i)
      (CT755Cell17.leafHi ⟨71, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨71, by decide⟩ i)
      (CT755Cell17.leafHi ⟨71, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3135 (main, cell 17 pos 72): `deltaX > 0` on the leaf box. -/
theorem dxp_3135 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨72, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨72, by decide⟩ i)
      (CT755Cell17.leafHi ⟨72, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨72, by decide⟩ i)
      (CT755Cell17.leafHi ⟨72, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3137 (main, cell 17 pos 74): `deltaX > 0` on the leaf box. -/
theorem dxp_3137 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨74, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨74, by decide⟩ i)
      (CT755Cell17.leafHi ⟨74, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨74, by decide⟩ i)
      (CT755Cell17.leafHi ⟨74, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3138 (main, cell 17 pos 75): `deltaX > 0` on the leaf box. -/
theorem dxp_3138 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨75, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨75, by decide⟩ i)
      (CT755Cell17.leafHi ⟨75, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨75, by decide⟩ i)
      (CT755Cell17.leafHi ⟨75, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3139 (main, cell 17 pos 76): `deltaX > 0` on the leaf box. -/
theorem dxp_3139 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨76, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨76, by decide⟩ i)
      (CT755Cell17.leafHi ⟨76, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨76, by decide⟩ i)
      (CT755Cell17.leafHi ⟨76, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3140 (main, cell 17 pos 77): `deltaX > 0` on the leaf box. -/
theorem dxp_3140 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨77, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨77, by decide⟩ i)
      (CT755Cell17.leafHi ⟨77, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨77, by decide⟩ i)
      (CT755Cell17.leafHi ⟨77, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3141 (main, cell 17 pos 78): `deltaX > 0` on the leaf box. -/
theorem dxp_3141 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨78, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨78, by decide⟩ i)
      (CT755Cell17.leafHi ⟨78, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨78, by decide⟩ i)
      (CT755Cell17.leafHi ⟨78, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3142 (main, cell 17 pos 79): `deltaX > 0` on the leaf box. -/
theorem dxp_3142 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨79, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨79, by decide⟩ i)
      (CT755Cell17.leafHi ⟨79, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨79, by decide⟩ i)
      (CT755Cell17.leafHi ⟨79, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3144 (main, cell 17 pos 81): `deltaX > 0` on the leaf box. -/
theorem dxp_3144 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨81, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨81, by decide⟩ i)
      (CT755Cell17.leafHi ⟨81, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨81, by decide⟩ i)
      (CT755Cell17.leafHi ⟨81, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3145 (main, cell 17 pos 82): `deltaX > 0` on the leaf box. -/
theorem dxp_3145 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨82, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨82, by decide⟩ i)
      (CT755Cell17.leafHi ⟨82, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨82, by decide⟩ i)
      (CT755Cell17.leafHi ⟨82, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3146 (main, cell 17 pos 83): `deltaX > 0` on the leaf box. -/
theorem dxp_3146 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨83, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨83, by decide⟩ i)
      (CT755Cell17.leafHi ⟨83, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨83, by decide⟩ i)
      (CT755Cell17.leafHi ⟨83, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3147 (main, cell 17 pos 84): `deltaX > 0` on the leaf box. -/
theorem dxp_3147 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨84, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨84, by decide⟩ i)
      (CT755Cell17.leafHi ⟨84, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨84, by decide⟩ i)
      (CT755Cell17.leafHi ⟨84, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3148 (main, cell 17 pos 85): `deltaX > 0` on the leaf box. -/
theorem dxp_3148 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨85, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨85, by decide⟩ i)
      (CT755Cell17.leafHi ⟨85, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨85, by decide⟩ i)
      (CT755Cell17.leafHi ⟨85, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3149 (main, cell 17 pos 86): `deltaX > 0` on the leaf box. -/
theorem dxp_3149 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨86, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨86, by decide⟩ i)
      (CT755Cell17.leafHi ⟨86, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨86, by decide⟩ i)
      (CT755Cell17.leafHi ⟨86, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3150 (main, cell 17 pos 87): `deltaX > 0` on the leaf box. -/
theorem dxp_3150 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨87, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨87, by decide⟩ i)
      (CT755Cell17.leafHi ⟨87, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨87, by decide⟩ i)
      (CT755Cell17.leafHi ⟨87, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3152 (main, cell 17 pos 89): `deltaX > 0` on the leaf box. -/
theorem dxp_3152 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨89, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨89, by decide⟩ i)
      (CT755Cell17.leafHi ⟨89, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨89, by decide⟩ i)
      (CT755Cell17.leafHi ⟨89, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3153 (main, cell 17 pos 90): `deltaX > 0` on the leaf box. -/
theorem dxp_3153 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨90, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨90, by decide⟩ i)
      (CT755Cell17.leafHi ⟨90, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨90, by decide⟩ i)
      (CT755Cell17.leafHi ⟨90, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3154 (main, cell 17 pos 91): `deltaX > 0` on the leaf box. -/
theorem dxp_3154 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨91, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨91, by decide⟩ i)
      (CT755Cell17.leafHi ⟨91, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨91, by decide⟩ i)
      (CT755Cell17.leafHi ⟨91, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3156 (main, cell 17 pos 93): `deltaX > 0` on the leaf box. -/
theorem dxp_3156 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨93, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨93, by decide⟩ i)
      (CT755Cell17.leafHi ⟨93, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨93, by decide⟩ i)
      (CT755Cell17.leafHi ⟨93, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3157 (main, cell 17 pos 94): `deltaX > 0` on the leaf box. -/
theorem dxp_3157 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨94, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨94, by decide⟩ i)
      (CT755Cell17.leafHi ⟨94, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨94, by decide⟩ i)
      (CT755Cell17.leafHi ⟨94, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3158 (main, cell 17 pos 95): `deltaX > 0` on the leaf box. -/
theorem dxp_3158 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨95, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨95, by decide⟩ i)
      (CT755Cell17.leafHi ⟨95, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨95, by decide⟩ i)
      (CT755Cell17.leafHi ⟨95, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3164 (main, cell 17 pos 101): `deltaX > 0` on the leaf box. -/
theorem dxp_3164 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨101, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨101, by decide⟩ i)
      (CT755Cell17.leafHi ⟨101, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨101, by decide⟩ i)
      (CT755Cell17.leafHi ⟨101, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3171 (main, cell 17 pos 108): `deltaX > 0` on the leaf box. -/
theorem dxp_3171 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨108, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨108, by decide⟩ i)
      (CT755Cell17.leafHi ⟨108, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨108, by decide⟩ i)
      (CT755Cell17.leafHi ⟨108, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3172 (main, cell 17 pos 109): `deltaX > 0` on the leaf box. -/
theorem dxp_3172 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨109, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨109, by decide⟩ i)
      (CT755Cell17.leafHi ⟨109, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨109, by decide⟩ i)
      (CT755Cell17.leafHi ⟨109, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3175 (main, cell 17 pos 112): `deltaX > 0` on the leaf box. -/
theorem dxp_3175 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨112, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨112, by decide⟩ i)
      (CT755Cell17.leafHi ⟨112, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨112, by decide⟩ i)
      (CT755Cell17.leafHi ⟨112, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3187 (main, cell 17 pos 124): `deltaX > 0` on the leaf box. -/
theorem dxp_3187 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨124, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨124, by decide⟩ i)
      (CT755Cell17.leafHi ⟨124, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨124, by decide⟩ i)
      (CT755Cell17.leafHi ⟨124, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3189 (main, cell 17 pos 126): `deltaX > 0` on the leaf box. -/
theorem dxp_3189 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨126, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨126, by decide⟩ i)
      (CT755Cell17.leafHi ⟨126, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨126, by decide⟩ i)
      (CT755Cell17.leafHi ⟨126, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3194 (main, cell 17 pos 131): `deltaX > 0` on the leaf box. -/
theorem dxp_3194 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨131, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨131, by decide⟩ i)
      (CT755Cell17.leafHi ⟨131, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨131, by decide⟩ i)
      (CT755Cell17.leafHi ⟨131, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3197 (main, cell 17 pos 134): `deltaX > 0` on the leaf box. -/
theorem dxp_3197 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨134, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨134, by decide⟩ i)
      (CT755Cell17.leafHi ⟨134, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨134, by decide⟩ i)
      (CT755Cell17.leafHi ⟨134, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3198 (main, cell 17 pos 135): `deltaX > 0` on the leaf box. -/
theorem dxp_3198 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨135, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨135, by decide⟩ i)
      (CT755Cell17.leafHi ⟨135, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨135, by decide⟩ i)
      (CT755Cell17.leafHi ⟨135, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3199 (main, cell 17 pos 136): `deltaX > 0` on the leaf box. -/
theorem dxp_3199 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨136, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨136, by decide⟩ i)
      (CT755Cell17.leafHi ⟨136, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨136, by decide⟩ i)
      (CT755Cell17.leafHi ⟨136, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3200 (main, cell 17 pos 137): `deltaX > 0` on the leaf box. -/
theorem dxp_3200 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨137, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨137, by decide⟩ i)
      (CT755Cell17.leafHi ⟨137, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨137, by decide⟩ i)
      (CT755Cell17.leafHi ⟨137, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3201 (main, cell 17 pos 138): `deltaX > 0` on the leaf box. -/
theorem dxp_3201 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨138, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨138, by decide⟩ i)
      (CT755Cell17.leafHi ⟨138, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨138, by decide⟩ i)
      (CT755Cell17.leafHi ⟨138, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3204 (main, cell 17 pos 141): `deltaX > 0` on the leaf box. -/
theorem dxp_3204 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨141, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨141, by decide⟩ i)
      (CT755Cell17.leafHi ⟨141, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨141, by decide⟩ i)
      (CT755Cell17.leafHi ⟨141, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3205 (main, cell 17 pos 142): `deltaX > 0` on the leaf box. -/
theorem dxp_3205 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨142, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨142, by decide⟩ i)
      (CT755Cell17.leafHi ⟨142, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨142, by decide⟩ i)
      (CT755Cell17.leafHi ⟨142, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3206 (main, cell 17 pos 143): `deltaX > 0` on the leaf box. -/
theorem dxp_3206 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨143, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨143, by decide⟩ i)
      (CT755Cell17.leafHi ⟨143, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨143, by decide⟩ i)
      (CT755Cell17.leafHi ⟨143, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3207 (main, cell 17 pos 144): `deltaX > 0` on the leaf box. -/
theorem dxp_3207 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨144, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨144, by decide⟩ i)
      (CT755Cell17.leafHi ⟨144, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨144, by decide⟩ i)
      (CT755Cell17.leafHi ⟨144, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3208 (main, cell 17 pos 145): `deltaX > 0` on the leaf box. -/
theorem dxp_3208 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨145, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨145, by decide⟩ i)
      (CT755Cell17.leafHi ⟨145, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨145, by decide⟩ i)
      (CT755Cell17.leafHi ⟨145, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3213 (main, cell 17 pos 150): `deltaX > 0` on the leaf box. -/
theorem dxp_3213 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨150, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨150, by decide⟩ i)
      (CT755Cell17.leafHi ⟨150, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨150, by decide⟩ i)
      (CT755Cell17.leafHi ⟨150, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3216 (main, cell 17 pos 153): `deltaX > 0` on the leaf box. -/
theorem dxp_3216 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨153, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨153, by decide⟩ i)
      (CT755Cell17.leafHi ⟨153, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨153, by decide⟩ i)
      (CT755Cell17.leafHi ⟨153, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3217 (main, cell 17 pos 154): `deltaX > 0` on the leaf box. -/
theorem dxp_3217 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨154, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨154, by decide⟩ i)
      (CT755Cell17.leafHi ⟨154, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨154, by decide⟩ i)
      (CT755Cell17.leafHi ⟨154, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3220 (main, cell 17 pos 157): `deltaX > 0` on the leaf box. -/
theorem dxp_3220 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨157, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨157, by decide⟩ i)
      (CT755Cell17.leafHi ⟨157, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨157, by decide⟩ i)
      (CT755Cell17.leafHi ⟨157, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3222 (main, cell 17 pos 159): `deltaX > 0` on the leaf box. -/
theorem dxp_3222 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨159, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨159, by decide⟩ i)
      (CT755Cell17.leafHi ⟨159, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨159, by decide⟩ i)
      (CT755Cell17.leafHi ⟨159, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3223 (main, cell 17 pos 160): `deltaX > 0` on the leaf box. -/
theorem dxp_3223 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨160, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨160, by decide⟩ i)
      (CT755Cell17.leafHi ⟨160, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨160, by decide⟩ i)
      (CT755Cell17.leafHi ⟨160, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3224 (main, cell 17 pos 161): `deltaX > 0` on the leaf box. -/
theorem dxp_3224 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨161, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨161, by decide⟩ i)
      (CT755Cell17.leafHi ⟨161, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨161, by decide⟩ i)
      (CT755Cell17.leafHi ⟨161, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3225 (main, cell 17 pos 162): `deltaX > 0` on the leaf box. -/
theorem dxp_3225 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨162, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨162, by decide⟩ i)
      (CT755Cell17.leafHi ⟨162, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨162, by decide⟩ i)
      (CT755Cell17.leafHi ⟨162, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3226 (main, cell 17 pos 163): `deltaX > 0` on the leaf box. -/
theorem dxp_3226 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨163, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨163, by decide⟩ i)
      (CT755Cell17.leafHi ⟨163, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨163, by decide⟩ i)
      (CT755Cell17.leafHi ⟨163, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3231 (main, cell 17 pos 168): `deltaX > 0` on the leaf box. -/
theorem dxp_3231 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨168, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨168, by decide⟩ i)
      (CT755Cell17.leafHi ⟨168, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨168, by decide⟩ i)
      (CT755Cell17.leafHi ⟨168, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3233 (main, cell 17 pos 170): `deltaX > 0` on the leaf box. -/
theorem dxp_3233 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨170, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨170, by decide⟩ i)
      (CT755Cell17.leafHi ⟨170, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨170, by decide⟩ i)
      (CT755Cell17.leafHi ⟨170, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3235 (main, cell 17 pos 172): `deltaX > 0` on the leaf box. -/
theorem dxp_3235 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨172, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨172, by decide⟩ i)
      (CT755Cell17.leafHi ⟨172, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨172, by decide⟩ i)
      (CT755Cell17.leafHi ⟨172, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3238 (main, cell 17 pos 175): `deltaX > 0` on the leaf box. -/
theorem dxp_3238 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨175, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨175, by decide⟩ i)
      (CT755Cell17.leafHi ⟨175, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨175, by decide⟩ i)
      (CT755Cell17.leafHi ⟨175, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3241 (main, cell 17 pos 178): `deltaX > 0` on the leaf box. -/
theorem dxp_3241 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨178, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨178, by decide⟩ i)
      (CT755Cell17.leafHi ⟨178, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨178, by decide⟩ i)
      (CT755Cell17.leafHi ⟨178, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3243 (main, cell 17 pos 180): `deltaX > 0` on the leaf box. -/
theorem dxp_3243 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨180, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨180, by decide⟩ i)
      (CT755Cell17.leafHi ⟨180, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨180, by decide⟩ i)
      (CT755Cell17.leafHi ⟨180, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3246 (main, cell 17 pos 183): `deltaX > 0` on the leaf box. -/
theorem dxp_3246 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨183, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨183, by decide⟩ i)
      (CT755Cell17.leafHi ⟨183, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨183, by decide⟩ i)
      (CT755Cell17.leafHi ⟨183, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3247 (main, cell 17 pos 184): `deltaX > 0` on the leaf box. -/
theorem dxp_3247 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨184, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨184, by decide⟩ i)
      (CT755Cell17.leafHi ⟨184, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨184, by decide⟩ i)
      (CT755Cell17.leafHi ⟨184, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3248 (main, cell 17 pos 185): `deltaX > 0` on the leaf box. -/
theorem dxp_3248 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨185, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨185, by decide⟩ i)
      (CT755Cell17.leafHi ⟨185, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨185, by decide⟩ i)
      (CT755Cell17.leafHi ⟨185, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3249 (main, cell 17 pos 186): `deltaX > 0` on the leaf box. -/
theorem dxp_3249 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨186, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨186, by decide⟩ i)
      (CT755Cell17.leafHi ⟨186, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨186, by decide⟩ i)
      (CT755Cell17.leafHi ⟨186, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3250 (main, cell 17 pos 187): `deltaX > 0` on the leaf box. -/
theorem dxp_3250 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨187, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨187, by decide⟩ i)
      (CT755Cell17.leafHi ⟨187, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨187, by decide⟩ i)
      (CT755Cell17.leafHi ⟨187, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3253 (main, cell 17 pos 190): `deltaX > 0` on the leaf box. -/
theorem dxp_3253 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨190, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨190, by decide⟩ i)
      (CT755Cell17.leafHi ⟨190, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨190, by decide⟩ i)
      (CT755Cell17.leafHi ⟨190, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3254 (main, cell 17 pos 191): `deltaX > 0` on the leaf box. -/
theorem dxp_3254 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨191, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨191, by decide⟩ i)
      (CT755Cell17.leafHi ⟨191, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨191, by decide⟩ i)
      (CT755Cell17.leafHi ⟨191, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3255 (main, cell 17 pos 192): `deltaX > 0` on the leaf box. -/
theorem dxp_3255 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨192, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨192, by decide⟩ i)
      (CT755Cell17.leafHi ⟨192, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨192, by decide⟩ i)
      (CT755Cell17.leafHi ⟨192, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3256 (main, cell 17 pos 193): `deltaX > 0` on the leaf box. -/
theorem dxp_3256 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨193, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨193, by decide⟩ i)
      (CT755Cell17.leafHi ⟨193, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨193, by decide⟩ i)
      (CT755Cell17.leafHi ⟨193, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3257 (main, cell 17 pos 194): `deltaX > 0` on the leaf box. -/
theorem dxp_3257 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨194, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨194, by decide⟩ i)
      (CT755Cell17.leafHi ⟨194, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨194, by decide⟩ i)
      (CT755Cell17.leafHi ⟨194, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3259 (main, cell 17 pos 196): `deltaX > 0` on the leaf box. -/
theorem dxp_3259 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨196, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨196, by decide⟩ i)
      (CT755Cell17.leafHi ⟨196, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨196, by decide⟩ i)
      (CT755Cell17.leafHi ⟨196, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3260 (main, cell 17 pos 197): `deltaX > 0` on the leaf box. -/
theorem dxp_3260 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨197, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨197, by decide⟩ i)
      (CT755Cell17.leafHi ⟨197, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨197, by decide⟩ i)
      (CT755Cell17.leafHi ⟨197, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3261 (main, cell 17 pos 198): `deltaX > 0` on the leaf box. -/
theorem dxp_3261 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨198, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨198, by decide⟩ i)
      (CT755Cell17.leafHi ⟨198, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨198, by decide⟩ i)
      (CT755Cell17.leafHi ⟨198, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3262 (main, cell 17 pos 199): `deltaX > 0` on the leaf box. -/
theorem dxp_3262 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨199, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨199, by decide⟩ i)
      (CT755Cell17.leafHi ⟨199, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨199, by decide⟩ i)
      (CT755Cell17.leafHi ⟨199, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3263 (main, cell 17 pos 200): `deltaX > 0` on the leaf box. -/
theorem dxp_3263 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨200, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨200, by decide⟩ i)
      (CT755Cell17.leafHi ⟨200, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨200, by decide⟩ i)
      (CT755Cell17.leafHi ⟨200, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3264 (main, cell 17 pos 201): `deltaX > 0` on the leaf box. -/
theorem dxp_3264 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨201, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨201, by decide⟩ i)
      (CT755Cell17.leafHi ⟨201, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨201, by decide⟩ i)
      (CT755Cell17.leafHi ⟨201, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3265 (main, cell 17 pos 202): `deltaX > 0` on the leaf box. -/
theorem dxp_3265 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨202, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨202, by decide⟩ i)
      (CT755Cell17.leafHi ⟨202, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨202, by decide⟩ i)
      (CT755Cell17.leafHi ⟨202, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3267 (main, cell 17 pos 204): `deltaX > 0` on the leaf box. -/
theorem dxp_3267 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨204, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨204, by decide⟩ i)
      (CT755Cell17.leafHi ⟨204, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨204, by decide⟩ i)
      (CT755Cell17.leafHi ⟨204, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3269 (main, cell 17 pos 206): `deltaX > 0` on the leaf box. -/
theorem dxp_3269 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨206, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨206, by decide⟩ i)
      (CT755Cell17.leafHi ⟨206, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨206, by decide⟩ i)
      (CT755Cell17.leafHi ⟨206, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3270 (main, cell 17 pos 207): `deltaX > 0` on the leaf box. -/
theorem dxp_3270 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨207, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨207, by decide⟩ i)
      (CT755Cell17.leafHi ⟨207, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨207, by decide⟩ i)
      (CT755Cell17.leafHi ⟨207, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3271 (main, cell 17 pos 208): `deltaX > 0` on the leaf box. -/
theorem dxp_3271 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨208, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨208, by decide⟩ i)
      (CT755Cell17.leafHi ⟨208, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨208, by decide⟩ i)
      (CT755Cell17.leafHi ⟨208, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3272 (main, cell 17 pos 209): `deltaX > 0` on the leaf box. -/
theorem dxp_3272 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨209, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨209, by decide⟩ i)
      (CT755Cell17.leafHi ⟨209, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨209, by decide⟩ i)
      (CT755Cell17.leafHi ⟨209, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3273 (main, cell 17 pos 210): `deltaX > 0` on the leaf box. -/
theorem dxp_3273 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨210, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨210, by decide⟩ i)
      (CT755Cell17.leafHi ⟨210, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨210, by decide⟩ i)
      (CT755Cell17.leafHi ⟨210, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3274 (main, cell 17 pos 211): `deltaX > 0` on the leaf box. -/
theorem dxp_3274 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨211, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨211, by decide⟩ i)
      (CT755Cell17.leafHi ⟨211, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨211, by decide⟩ i)
      (CT755Cell17.leafHi ⟨211, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3275 (main, cell 17 pos 212): `deltaX > 0` on the leaf box. -/
theorem dxp_3275 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨212, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨212, by decide⟩ i)
      (CT755Cell17.leafHi ⟨212, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨212, by decide⟩ i)
      (CT755Cell17.leafHi ⟨212, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3276 (main, cell 17 pos 213): `deltaX > 0` on the leaf box. -/
theorem dxp_3276 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨213, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨213, by decide⟩ i)
      (CT755Cell17.leafHi ⟨213, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨213, by decide⟩ i)
      (CT755Cell17.leafHi ⟨213, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3278 (main, cell 17 pos 215): `deltaX > 0` on the leaf box. -/
theorem dxp_3278 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨215, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨215, by decide⟩ i)
      (CT755Cell17.leafHi ⟨215, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨215, by decide⟩ i)
      (CT755Cell17.leafHi ⟨215, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3279 (main, cell 17 pos 216): `deltaX > 0` on the leaf box. -/
theorem dxp_3279 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨216, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨216, by decide⟩ i)
      (CT755Cell17.leafHi ⟨216, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨216, by decide⟩ i)
      (CT755Cell17.leafHi ⟨216, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3280 (main, cell 17 pos 217): `deltaX > 0` on the leaf box. -/
theorem dxp_3280 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨217, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨217, by decide⟩ i)
      (CT755Cell17.leafHi ⟨217, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨217, by decide⟩ i)
      (CT755Cell17.leafHi ⟨217, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3282 (main, cell 17 pos 219): `deltaX > 0` on the leaf box. -/
theorem dxp_3282 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨219, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨219, by decide⟩ i)
      (CT755Cell17.leafHi ⟨219, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨219, by decide⟩ i)
      (CT755Cell17.leafHi ⟨219, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3283 (main, cell 17 pos 220): `deltaX > 0` on the leaf box. -/
theorem dxp_3283 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨220, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨220, by decide⟩ i)
      (CT755Cell17.leafHi ⟨220, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨220, by decide⟩ i)
      (CT755Cell17.leafHi ⟨220, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3284 (main, cell 17 pos 221): `deltaX > 0` on the leaf box. -/
theorem dxp_3284 (x : Fin 6 → ℝ)
    (hx : (CT755Cell17.leafB ⟨221, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell17.leafLo ⟨221, by decide⟩ i)
      (CT755Cell17.leafHi ⟨221, by decide⟩ i))
    (fun i => halfQ (CT755Cell17.leafLo ⟨221, by decide⟩ i)
      (CT755Cell17.leafHi ⟨221, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- The cell leaves as one dispatch. -/
theorem all_leaves (j : Fin 222) : ∀ x : Fin 6 → ℝ,
    (CT755Cell17.leafB j).mem x → SB755.P x := by
  intro x hx
  fin_cases j
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3063.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨1, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨1, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L3064.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3065.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨3, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨3, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L3066.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨4, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨4, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L3067.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨5, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨5, by decide⟩ i)
        (hx i).1)
      (dxp_3068 x hx)
      (P2LmainB52.L3068.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3069.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨7, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨7, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L3070.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3071.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨9, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨9, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L3072.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨10, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨10, by decide⟩ i)
        (hx i).1)
      (dxp_3073 x hx)
      (P2LmainB52.L3073.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨11, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨11, by decide⟩ i)
        (hx i).1)
      (dxp_3074 x hx)
      (P2LmainB52.L3074.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨12, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨12, by decide⟩ i)
        (hx i).1)
      (dxp_3075 x hx)
      (P2LmainB52.L3075.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3076.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨14, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨14, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L3077.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨15, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨15, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L3078.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨16, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨16, by decide⟩ i)
        (hx i).1)
      (dxp_3079 x hx)
      (P2LmainB52.L3079.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨17, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨17, by decide⟩ i)
        (hx i).1)
      (dxp_3080 x hx)
      (P2LmainB52.L3080.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3081.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨19, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨19, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L3082.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3083.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨21, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨21, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L3084.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨22, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨22, by decide⟩ i)
        (hx i).1)
      (dxp_3085 x hx)
      (P2LmainB52.L3085.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨23, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨23, by decide⟩ i)
        (hx i).1)
      (dxp_3086 x hx)
      (P2LmainB52.L3086.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨24, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨24, by decide⟩ i)
        (hx i).1)
      (dxp_3087 x hx)
      (P2LmainB52.L3087.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3088.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨26, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨26, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L3089.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨27, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨27, by decide⟩ i)
        (hx i).1)
      (dxp_3090 x hx)
      (P2LmainB52.L3090.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨28, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨28, by decide⟩ i)
        (hx i).1)
      (dxp_3091 x hx)
      (P2LmainB52.L3091.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨29, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨29, by decide⟩ i)
        (hx i).1)
      (dxp_3092 x hx)
      (P2LmainB53.L3092.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨30, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨30, by decide⟩ i)
        (hx i).1)
      (dxp_3093 x hx)
      (P2LmainB53.L3093.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3094.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨32, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨32, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L3095.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨33, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨33, by decide⟩ i)
        (hx i).1)
      (dxp_3096 x hx)
      (P2LmainB53.L3096.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨34, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨34, by decide⟩ i)
        (hx i).1)
      (dxp_3097 x hx)
      (P2LmainB53.L3097.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨35, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨35, by decide⟩ i)
        (hx i).1)
      (dxp_3098 x hx)
      (P2LmainB53.L3098.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨36, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨36, by decide⟩ i)
        (hx i).1)
      (dxp_3099 x hx)
      (P2LmainB53.L3099.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3100.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨38, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨38, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L3101.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨39, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨39, by decide⟩ i)
        (hx i).1)
      (dxp_3102 x hx)
      (P2LmainB53.L3102.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨40, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨40, by decide⟩ i)
        (hx i).1)
      (dxp_3103 x hx)
      (P2LmainB53.L3103.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨41, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨41, by decide⟩ i)
        (hx i).1)
      (dxp_3104 x hx)
      (P2LmainB53.L3104.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨42, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨42, by decide⟩ i)
        (hx i).1)
      (dxp_3105 x hx)
      (P2LmainB53.L3105.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨43, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨43, by decide⟩ i)
        (hx i).1)
      (dxp_3106 x hx)
      (P2LmainB53.L3106.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨44, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨44, by decide⟩ i)
        (hx i).1)
      (dxp_3107 x hx)
      (P2LmainB53.L3107.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨45, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨45, by decide⟩ i)
        (hx i).1)
      (dxp_3108 x hx)
      (P2LmainB53.L3108.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨46, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨46, by decide⟩ i)
        (hx i).1)
      (dxp_3109 x hx)
      (P2LmainB53.L3109.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3110.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨48, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨48, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L3111.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3112.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨50, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨50, by decide⟩ i)
        (hx i).1)
      (dxp_3113 x hx)
      (P2LmainB53.L3113.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3114.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨52, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨52, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L3115.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨53, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨53, by decide⟩ i)
        (hx i).1)
      (dxp_3116 x hx)
      (P2LmainB53.L3116.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨54, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨54, by decide⟩ i)
        (hx i).1)
      (dxp_3117 x hx)
      (P2LmainB53.L3117.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3118.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨56, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨56, by decide⟩ i)
        (hx i).1)
      (dxp_3119 x hx)
      (P2LmainB53.L3119.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3120.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨58, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨58, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L3121.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨59, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨59, by decide⟩ i)
        (hx i).1)
      (dxp_3122 x hx)
      (P2LmainB53.L3122.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨60, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨60, by decide⟩ i)
        (hx i).1)
      (dxp_3123 x hx)
      (P2LmainB53.L3123.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨61, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨61, by decide⟩ i)
        (hx i).1)
      (dxp_3124 x hx)
      (P2LmainB53.L3124.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨62, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨62, by decide⟩ i)
        (hx i).1)
      (dxp_3125 x hx)
      (P2LmainB53.L3125.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3126.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨64, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨64, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L3127.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨65, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨65, by decide⟩ i)
        (hx i).1)
      (dxp_3128 x hx)
      (P2LmainB53.L3128.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨66, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨66, by decide⟩ i)
        (hx i).1)
      (dxp_3129 x hx)
      (P2LmainB53.L3129.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨67, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨67, by decide⟩ i)
        (hx i).1)
      (dxp_3130 x hx)
      (P2LmainB53.L3130.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3131.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨69, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨69, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L3132.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨70, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨70, by decide⟩ i)
        (hx i).1)
      (dxp_3133 x hx)
      (P2LmainB54.L3133.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨71, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨71, by decide⟩ i)
        (hx i).1)
      (dxp_3134 x hx)
      (P2LmainB54.L3134.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨72, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨72, by decide⟩ i)
        (hx i).1)
      (dxp_3135 x hx)
      (P2LmainB54.L3135.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3136.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨74, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨74, by decide⟩ i)
        (hx i).1)
      (dxp_3137 x hx)
      (P2LmainB54.L3137.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨75, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨75, by decide⟩ i)
        (hx i).1)
      (dxp_3138 x hx)
      (P2LmainB54.L3138.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨76, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨76, by decide⟩ i)
        (hx i).1)
      (dxp_3139 x hx)
      (P2LmainB54.L3139.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨77, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨77, by decide⟩ i)
        (hx i).1)
      (dxp_3140 x hx)
      (P2LmainB54.L3140.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨78, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨78, by decide⟩ i)
        (hx i).1)
      (dxp_3141 x hx)
      (P2LmainB54.L3141.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨79, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨79, by decide⟩ i)
        (hx i).1)
      (dxp_3142 x hx)
      (P2LmainB54.L3142.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3143.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨81, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨81, by decide⟩ i)
        (hx i).1)
      (dxp_3144 x hx)
      (P2LmainB54.L3144.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨82, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨82, by decide⟩ i)
        (hx i).1)
      (dxp_3145 x hx)
      (P2LmainB54.L3145.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨83, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨83, by decide⟩ i)
        (hx i).1)
      (dxp_3146 x hx)
      (P2LmainB54.L3146.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨84, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨84, by decide⟩ i)
        (hx i).1)
      (dxp_3147 x hx)
      (P2LmainB54.L3147.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨85, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨85, by decide⟩ i)
        (hx i).1)
      (dxp_3148 x hx)
      (P2LmainB54.L3148.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨86, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨86, by decide⟩ i)
        (hx i).1)
      (dxp_3149 x hx)
      (P2LmainB54.L3149.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨87, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨87, by decide⟩ i)
        (hx i).1)
      (dxp_3150 x hx)
      (P2LmainB54.L3150.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3151.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨89, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨89, by decide⟩ i)
        (hx i).1)
      (dxp_3152 x hx)
      (P2LmainB54.L3152.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨90, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨90, by decide⟩ i)
        (hx i).1)
      (dxp_3153 x hx)
      (P2LmainB54.L3153.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨91, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨91, by decide⟩ i)
        (hx i).1)
      (dxp_3154 x hx)
      (P2LmainB54.L3154.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3155.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨93, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨93, by decide⟩ i)
        (hx i).1)
      (dxp_3156 x hx)
      (P2LmainB54.L3156.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨94, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨94, by decide⟩ i)
        (hx i).1)
      (dxp_3157 x hx)
      (P2LmainB54.L3157.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨95, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨95, by decide⟩ i)
        (hx i).1)
      (dxp_3158 x hx)
      (P2LmainB54.L3158.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3159.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨97, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨97, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L3160.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3161.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨99, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨99, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L3162.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨100, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨100, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L3163.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨101, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨101, by decide⟩ i)
        (hx i).1)
      (dxp_3164 x hx)
      (P2LmainB54.L3164.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3165.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨103, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨103, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L3166.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3167.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨105, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨105, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L3168.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3169.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨107, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨107, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L3170.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨108, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨108, by decide⟩ i)
        (hx i).1)
      (dxp_3171 x hx)
      (P2LmainB54.L3171.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨109, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨109, by decide⟩ i)
        (hx i).1)
      (dxp_3172 x hx)
      (P2LmainB54.L3172.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3173.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨111, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨111, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L3174.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨112, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨112, by decide⟩ i)
        (hx i).1)
      (dxp_3175 x hx)
      (P2LmainB55.L3175.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3176.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨114, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨114, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L3177.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨115, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨115, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L3178.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3179.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨117, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨117, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L3180.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3181.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨119, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨119, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L3182.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3183.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨121, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨121, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L3184.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3185.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨123, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨123, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L3186.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨124, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨124, by decide⟩ i)
        (hx i).1)
      (dxp_3187 x hx)
      (P2LmainB55.L3187.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3188.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨126, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨126, by decide⟩ i)
        (hx i).1)
      (dxp_3189 x hx)
      (P2LmainB55.L3189.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3190.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨128, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨128, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L3191.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3192.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨130, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨130, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L3193.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨131, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨131, by decide⟩ i)
        (hx i).1)
      (dxp_3194 x hx)
      (P2LmainB55.L3194.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3195.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨133, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨133, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L3196.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨134, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨134, by decide⟩ i)
        (hx i).1)
      (dxp_3197 x hx)
      (P2LmainB55.L3197.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨135, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨135, by decide⟩ i)
        (hx i).1)
      (dxp_3198 x hx)
      (P2LmainB55.L3198.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨136, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨136, by decide⟩ i)
        (hx i).1)
      (dxp_3199 x hx)
      (P2LmainB55.L3199.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨137, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨137, by decide⟩ i)
        (hx i).1)
      (dxp_3200 x hx)
      (P2LmainB55.L3200.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨138, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨138, by decide⟩ i)
        (hx i).1)
      (dxp_3201 x hx)
      (P2LmainB55.L3201.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3202.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨140, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨140, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L3203.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨141, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨141, by decide⟩ i)
        (hx i).1)
      (dxp_3204 x hx)
      (P2LmainB55.L3204.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨142, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨142, by decide⟩ i)
        (hx i).1)
      (dxp_3205 x hx)
      (P2LmainB55.L3205.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨143, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨143, by decide⟩ i)
        (hx i).1)
      (dxp_3206 x hx)
      (P2LmainB55.L3206.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨144, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨144, by decide⟩ i)
        (hx i).1)
      (dxp_3207 x hx)
      (P2LmainB55.L3207.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨145, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨145, by decide⟩ i)
        (hx i).1)
      (dxp_3208 x hx)
      (P2LmainB55.L3208.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3209.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨147, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨147, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L3210.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3211.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨149, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨149, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L3212.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨150, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨150, by decide⟩ i)
        (hx i).1)
      (dxp_3213 x hx)
      (P2LmainB55.L3213.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3214.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨152, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨152, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L3215.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨153, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨153, by decide⟩ i)
        (hx i).1)
      (dxp_3216 x hx)
      (P2LmainB55.L3216.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨154, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨154, by decide⟩ i)
        (hx i).1)
      (dxp_3217 x hx)
      (P2LmainB55.L3217.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3218.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨156, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨156, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L3219.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨157, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨157, by decide⟩ i)
        (hx i).1)
      (dxp_3220 x hx)
      (P2LmainB55.L3220.target_pos x hx)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨158, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨158, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B1.L3221.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨159, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨159, by decide⟩ i)
        (hx i).1)
      (dxp_3222 x hx)
      (P2LmainB55.L3222.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨160, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨160, by decide⟩ i)
        (hx i).1)
      (dxp_3223 x hx)
      (P2LmainB55.L3223.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨161, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨161, by decide⟩ i)
        (hx i).1)
      (dxp_3224 x hx)
      (P2LmainB55.L3224.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨162, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨162, by decide⟩ i)
        (hx i).1)
      (dxp_3225 x hx)
      (P2LmainB55.L3225.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨163, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨163, by decide⟩ i)
        (hx i).1)
      (dxp_3226 x hx)
      (P2LmainB55.L3226.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3227.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨165, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨165, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L3228.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3229.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨167, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨167, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L3230.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨168, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨168, by decide⟩ i)
        (hx i).1)
      (dxp_3231 x hx)
      (P2LmainB55.L3231.target_pos x hx)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨169, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨169, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B1.L3232.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨170, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨170, by decide⟩ i)
        (hx i).1)
      (dxp_3233 x hx)
      (P2LmainB55.L3233.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3234.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨172, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨172, by decide⟩ i)
        (hx i).1)
      (dxp_3235 x hx)
      (P2LmainB56.L3235.target_pos x hx)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨173, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨173, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B1.L3236.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3237.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨175, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨175, by decide⟩ i)
        (hx i).1)
      (dxp_3238 x hx)
      (P2LmainB56.L3238.target_pos x hx)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨176, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨176, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B1.L3239.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3240.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨178, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨178, by decide⟩ i)
        (hx i).1)
      (dxp_3241 x hx)
      (P2LmainB56.L3241.target_pos x hx)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨179, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨179, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B1.L3242.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨180, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨180, by decide⟩ i)
        (hx i).1)
      (dxp_3243 x hx)
      (P2LmainB56.L3243.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3244.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨182, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨182, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L3245.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨183, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨183, by decide⟩ i)
        (hx i).1)
      (dxp_3246 x hx)
      (P2LmainB56.L3246.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨184, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨184, by decide⟩ i)
        (hx i).1)
      (dxp_3247 x hx)
      (P2LmainB56.L3247.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨185, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨185, by decide⟩ i)
        (hx i).1)
      (dxp_3248 x hx)
      (P2LmainB56.L3248.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨186, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨186, by decide⟩ i)
        (hx i).1)
      (dxp_3249 x hx)
      (P2LmainB56.L3249.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨187, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨187, by decide⟩ i)
        (hx i).1)
      (dxp_3250 x hx)
      (P2LmainB56.L3250.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3251.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨189, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨189, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L3252.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨190, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨190, by decide⟩ i)
        (hx i).1)
      (dxp_3253 x hx)
      (P2LmainB56.L3253.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨191, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨191, by decide⟩ i)
        (hx i).1)
      (dxp_3254 x hx)
      (P2LmainB56.L3254.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨192, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨192, by decide⟩ i)
        (hx i).1)
      (dxp_3255 x hx)
      (P2LmainB56.L3255.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨193, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨193, by decide⟩ i)
        (hx i).1)
      (dxp_3256 x hx)
      (P2LmainB56.L3256.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨194, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨194, by decide⟩ i)
        (hx i).1)
      (dxp_3257 x hx)
      (P2LmainB56.L3257.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3258.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨196, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨196, by decide⟩ i)
        (hx i).1)
      (dxp_3259 x hx)
      (P2LmainB56.L3259.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨197, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨197, by decide⟩ i)
        (hx i).1)
      (dxp_3260 x hx)
      (P2LmainB56.L3260.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨198, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨198, by decide⟩ i)
        (hx i).1)
      (dxp_3261 x hx)
      (P2LmainB56.L3261.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨199, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨199, by decide⟩ i)
        (hx i).1)
      (dxp_3262 x hx)
      (P2LmainB56.L3262.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨200, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨200, by decide⟩ i)
        (hx i).1)
      (dxp_3263 x hx)
      (P2LmainB56.L3263.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨201, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨201, by decide⟩ i)
        (hx i).1)
      (dxp_3264 x hx)
      (P2LmainB56.L3264.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨202, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨202, by decide⟩ i)
        (hx i).1)
      (dxp_3265 x hx)
      (P2LmainB56.L3265.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3266.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨204, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨204, by decide⟩ i)
        (hx i).1)
      (dxp_3267 x hx)
      (P2LmainB56.L3267.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3268.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨206, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨206, by decide⟩ i)
        (hx i).1)
      (dxp_3269 x hx)
      (P2LmainB56.L3269.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨207, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨207, by decide⟩ i)
        (hx i).1)
      (dxp_3270 x hx)
      (P2LmainB56.L3270.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨208, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨208, by decide⟩ i)
        (hx i).1)
      (dxp_3271 x hx)
      (P2LmainB56.L3271.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨209, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨209, by decide⟩ i)
        (hx i).1)
      (dxp_3272 x hx)
      (P2LmainB57.L3272.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨210, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨210, by decide⟩ i)
        (hx i).1)
      (dxp_3273 x hx)
      (P2LmainB57.L3273.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨211, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨211, by decide⟩ i)
        (hx i).1)
      (dxp_3274 x hx)
      (P2LmainB57.L3274.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨212, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨212, by decide⟩ i)
        (hx i).1)
      (dxp_3275 x hx)
      (P2LmainB57.L3275.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨213, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨213, by decide⟩ i)
        (hx i).1)
      (dxp_3276 x hx)
      (P2LmainB57.L3276.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3277.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨215, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨215, by decide⟩ i)
        (hx i).1)
      (dxp_3278 x hx)
      (P2LmainB57.L3278.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨216, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨216, by decide⟩ i)
        (hx i).1)
      (dxp_3279 x hx)
      (P2LmainB57.L3279.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨217, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨217, by decide⟩ i)
        (hx i).1)
      (dxp_3280 x hx)
      (P2LmainB57.L3280.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3281.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨219, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨219, by decide⟩ i)
        (hx i).1)
      (dxp_3282 x hx)
      (P2LmainB57.L3282.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨220, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨220, by decide⟩ i)
        (hx i).1)
      (dxp_3283 x hx)
      (P2LmainB57.L3283.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell17.leafLo ⟨221, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨221, by decide⟩ i)
        (hx i).1)
      (dxp_3284 x hx)
      (P2LmainB57.L3284.target_pos x hx)

/-- **Cell cover**: the whole cell box satisfies the cover predicate. -/
theorem cell_cover (x : Fin 6 → ℝ) (hx : (SB755.cellBox 17).mem x) :
    SB755.P x :=
  CT755Cell17.coverTree_covers (fun j => all_leaves j) x hx

end

#print axioms cell_cover

end RT755Cell17
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
