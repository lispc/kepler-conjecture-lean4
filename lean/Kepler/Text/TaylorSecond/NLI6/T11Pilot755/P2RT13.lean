/-
P2RT13 — lane `t11-222-srccompact-w1` (2026-12-07).

Cell 13: 84 leaves (main:71, c135:13).
Per-leaf disjunct dispatch + the cell cover through `CT755Cell13.coverTree`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.DeltaXTaylor
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Disj
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc135B6
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB35
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB36
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB37
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB38

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot755
namespace RT755Cell13

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero toQ_lt toQ_dZero)

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section

/-- Every cell leaf box has a strictly positive lower corner. -/
theorem leafLo_pos (j : Fin 84) (i : Fin 6) :
    (0 : ℚ) < ((CT755Cell13.leafLo j i).toQ) := by
  have h : (dZero.lt (CT755Cell13.leafLo j i)) = true := by
    revert j i
    decide +kernel
  have h2 := (toQ_lt dZero (CT755Cell13.leafLo j i)).mp h
  rwa [toQ_dZero] at h2

/-- `0 < x i` on any cell leaf box. -/
theorem leaf_hpos {j : Fin 84} {x : Fin 6 → ℝ}
    (hx : (CT755Cell13.leafB j).mem x) : ∀ i, 0 < x i :=
  fun i => lt_of_lt_of_le
    (show (0 : ℝ) < ((CT755Cell13.leafLo j i).toQ : ℝ) by
      exact_mod_cast leafLo_pos j i)
    (hx i).1

/-- `0 ≤ x i` on any cell leaf box. -/
theorem leaf_hnonneg {j : Fin 84} {x : Fin 6 → ℝ}
    (hx : (CT755Cell13.leafB j).mem x) : ∀ i, 0 ≤ x i :=
  fun i => le_of_lt (leaf_hpos hx i)

theorem dxp_2261 (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨1, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell13.leafLo ⟨1, by decide⟩ i) (CT755Cell13.leafHi ⟨1, by decide⟩ i)) (fun i => halfQ (CT755Cell13.leafLo ⟨1, by decide⟩ i) (CT755Cell13.leafHi ⟨1, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2262 (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨2, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell13.leafLo ⟨2, by decide⟩ i) (CT755Cell13.leafHi ⟨2, by decide⟩ i)) (fun i => halfQ (CT755Cell13.leafLo ⟨2, by decide⟩ i) (CT755Cell13.leafHi ⟨2, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2263 (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨3, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell13.leafLo ⟨3, by decide⟩ i) (CT755Cell13.leafHi ⟨3, by decide⟩ i)) (fun i => halfQ (CT755Cell13.leafLo ⟨3, by decide⟩ i) (CT755Cell13.leafHi ⟨3, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2264 (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨4, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell13.leafLo ⟨4, by decide⟩ i) (CT755Cell13.leafHi ⟨4, by decide⟩ i)) (fun i => halfQ (CT755Cell13.leafLo ⟨4, by decide⟩ i) (CT755Cell13.leafHi ⟨4, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2265 (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨5, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell13.leafLo ⟨5, by decide⟩ i) (CT755Cell13.leafHi ⟨5, by decide⟩ i)) (fun i => halfQ (CT755Cell13.leafLo ⟨5, by decide⟩ i) (CT755Cell13.leafHi ⟨5, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2268 (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨8, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell13.leafLo ⟨8, by decide⟩ i) (CT755Cell13.leafHi ⟨8, by decide⟩ i)) (fun i => halfQ (CT755Cell13.leafLo ⟨8, by decide⟩ i) (CT755Cell13.leafHi ⟨8, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2269 (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨9, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell13.leafLo ⟨9, by decide⟩ i) (CT755Cell13.leafHi ⟨9, by decide⟩ i)) (fun i => halfQ (CT755Cell13.leafLo ⟨9, by decide⟩ i) (CT755Cell13.leafHi ⟨9, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2271 (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨11, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell13.leafLo ⟨11, by decide⟩ i) (CT755Cell13.leafHi ⟨11, by decide⟩ i)) (fun i => halfQ (CT755Cell13.leafLo ⟨11, by decide⟩ i) (CT755Cell13.leafHi ⟨11, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2272 (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨12, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell13.leafLo ⟨12, by decide⟩ i) (CT755Cell13.leafHi ⟨12, by decide⟩ i)) (fun i => halfQ (CT755Cell13.leafLo ⟨12, by decide⟩ i) (CT755Cell13.leafHi ⟨12, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2273 (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨13, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell13.leafLo ⟨13, by decide⟩ i) (CT755Cell13.leafHi ⟨13, by decide⟩ i)) (fun i => halfQ (CT755Cell13.leafLo ⟨13, by decide⟩ i) (CT755Cell13.leafHi ⟨13, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2274 (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨14, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell13.leafLo ⟨14, by decide⟩ i) (CT755Cell13.leafHi ⟨14, by decide⟩ i)) (fun i => halfQ (CT755Cell13.leafLo ⟨14, by decide⟩ i) (CT755Cell13.leafHi ⟨14, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2275 (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨15, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell13.leafLo ⟨15, by decide⟩ i) (CT755Cell13.leafHi ⟨15, by decide⟩ i)) (fun i => halfQ (CT755Cell13.leafLo ⟨15, by decide⟩ i) (CT755Cell13.leafHi ⟨15, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2276 (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨16, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell13.leafLo ⟨16, by decide⟩ i) (CT755Cell13.leafHi ⟨16, by decide⟩ i)) (fun i => halfQ (CT755Cell13.leafLo ⟨16, by decide⟩ i) (CT755Cell13.leafHi ⟨16, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2277 (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨17, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell13.leafLo ⟨17, by decide⟩ i) (CT755Cell13.leafHi ⟨17, by decide⟩ i)) (fun i => halfQ (CT755Cell13.leafLo ⟨17, by decide⟩ i) (CT755Cell13.leafHi ⟨17, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2280 (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨20, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell13.leafLo ⟨20, by decide⟩ i) (CT755Cell13.leafHi ⟨20, by decide⟩ i)) (fun i => halfQ (CT755Cell13.leafLo ⟨20, by decide⟩ i) (CT755Cell13.leafHi ⟨20, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2281 (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨21, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell13.leafLo ⟨21, by decide⟩ i) (CT755Cell13.leafHi ⟨21, by decide⟩ i)) (fun i => halfQ (CT755Cell13.leafLo ⟨21, by decide⟩ i) (CT755Cell13.leafHi ⟨21, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2283 (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨23, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell13.leafLo ⟨23, by decide⟩ i) (CT755Cell13.leafHi ⟨23, by decide⟩ i)) (fun i => halfQ (CT755Cell13.leafLo ⟨23, by decide⟩ i) (CT755Cell13.leafHi ⟨23, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2284 (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨24, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell13.leafLo ⟨24, by decide⟩ i) (CT755Cell13.leafHi ⟨24, by decide⟩ i)) (fun i => halfQ (CT755Cell13.leafLo ⟨24, by decide⟩ i) (CT755Cell13.leafHi ⟨24, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2285 (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨25, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell13.leafLo ⟨25, by decide⟩ i) (CT755Cell13.leafHi ⟨25, by decide⟩ i)) (fun i => halfQ (CT755Cell13.leafLo ⟨25, by decide⟩ i) (CT755Cell13.leafHi ⟨25, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2286 (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨26, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell13.leafLo ⟨26, by decide⟩ i) (CT755Cell13.leafHi ⟨26, by decide⟩ i)) (fun i => halfQ (CT755Cell13.leafLo ⟨26, by decide⟩ i) (CT755Cell13.leafHi ⟨26, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2287 (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨27, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell13.leafLo ⟨27, by decide⟩ i) (CT755Cell13.leafHi ⟨27, by decide⟩ i)) (fun i => halfQ (CT755Cell13.leafLo ⟨27, by decide⟩ i) (CT755Cell13.leafHi ⟨27, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2288 (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨28, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell13.leafLo ⟨28, by decide⟩ i) (CT755Cell13.leafHi ⟨28, by decide⟩ i)) (fun i => halfQ (CT755Cell13.leafLo ⟨28, by decide⟩ i) (CT755Cell13.leafHi ⟨28, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2289 (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨29, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell13.leafLo ⟨29, by decide⟩ i) (CT755Cell13.leafHi ⟨29, by decide⟩ i)) (fun i => halfQ (CT755Cell13.leafLo ⟨29, by decide⟩ i) (CT755Cell13.leafHi ⟨29, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2292 (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨32, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell13.leafLo ⟨32, by decide⟩ i) (CT755Cell13.leafHi ⟨32, by decide⟩ i)) (fun i => halfQ (CT755Cell13.leafLo ⟨32, by decide⟩ i) (CT755Cell13.leafHi ⟨32, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2293 (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨33, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell13.leafLo ⟨33, by decide⟩ i) (CT755Cell13.leafHi ⟨33, by decide⟩ i)) (fun i => halfQ (CT755Cell13.leafLo ⟨33, by decide⟩ i) (CT755Cell13.leafHi ⟨33, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2295 (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨35, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell13.leafLo ⟨35, by decide⟩ i) (CT755Cell13.leafHi ⟨35, by decide⟩ i)) (fun i => halfQ (CT755Cell13.leafLo ⟨35, by decide⟩ i) (CT755Cell13.leafHi ⟨35, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2296 (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨36, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell13.leafLo ⟨36, by decide⟩ i) (CT755Cell13.leafHi ⟨36, by decide⟩ i)) (fun i => halfQ (CT755Cell13.leafLo ⟨36, by decide⟩ i) (CT755Cell13.leafHi ⟨36, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2297 (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨37, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell13.leafLo ⟨37, by decide⟩ i) (CT755Cell13.leafHi ⟨37, by decide⟩ i)) (fun i => halfQ (CT755Cell13.leafLo ⟨37, by decide⟩ i) (CT755Cell13.leafHi ⟨37, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2298 (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨38, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell13.leafLo ⟨38, by decide⟩ i) (CT755Cell13.leafHi ⟨38, by decide⟩ i)) (fun i => halfQ (CT755Cell13.leafLo ⟨38, by decide⟩ i) (CT755Cell13.leafHi ⟨38, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2300 (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨40, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell13.leafLo ⟨40, by decide⟩ i) (CT755Cell13.leafHi ⟨40, by decide⟩ i)) (fun i => halfQ (CT755Cell13.leafLo ⟨40, by decide⟩ i) (CT755Cell13.leafHi ⟨40, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2301 (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨41, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell13.leafLo ⟨41, by decide⟩ i) (CT755Cell13.leafHi ⟨41, by decide⟩ i)) (fun i => halfQ (CT755Cell13.leafLo ⟨41, by decide⟩ i) (CT755Cell13.leafHi ⟨41, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2302 (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨42, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell13.leafLo ⟨42, by decide⟩ i) (CT755Cell13.leafHi ⟨42, by decide⟩ i)) (fun i => halfQ (CT755Cell13.leafLo ⟨42, by decide⟩ i) (CT755Cell13.leafHi ⟨42, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2303 (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨43, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell13.leafLo ⟨43, by decide⟩ i) (CT755Cell13.leafHi ⟨43, by decide⟩ i)) (fun i => halfQ (CT755Cell13.leafLo ⟨43, by decide⟩ i) (CT755Cell13.leafHi ⟨43, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2304 (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨44, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell13.leafLo ⟨44, by decide⟩ i) (CT755Cell13.leafHi ⟨44, by decide⟩ i)) (fun i => halfQ (CT755Cell13.leafLo ⟨44, by decide⟩ i) (CT755Cell13.leafHi ⟨44, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2305 (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨45, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell13.leafLo ⟨45, by decide⟩ i) (CT755Cell13.leafHi ⟨45, by decide⟩ i)) (fun i => halfQ (CT755Cell13.leafLo ⟨45, by decide⟩ i) (CT755Cell13.leafHi ⟨45, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2308 (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨48, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell13.leafLo ⟨48, by decide⟩ i) (CT755Cell13.leafHi ⟨48, by decide⟩ i)) (fun i => halfQ (CT755Cell13.leafLo ⟨48, by decide⟩ i) (CT755Cell13.leafHi ⟨48, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2309 (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨49, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell13.leafLo ⟨49, by decide⟩ i) (CT755Cell13.leafHi ⟨49, by decide⟩ i)) (fun i => halfQ (CT755Cell13.leafLo ⟨49, by decide⟩ i) (CT755Cell13.leafHi ⟨49, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2310 (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨50, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell13.leafLo ⟨50, by decide⟩ i) (CT755Cell13.leafHi ⟨50, by decide⟩ i)) (fun i => halfQ (CT755Cell13.leafLo ⟨50, by decide⟩ i) (CT755Cell13.leafHi ⟨50, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2311 (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨51, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell13.leafLo ⟨51, by decide⟩ i) (CT755Cell13.leafHi ⟨51, by decide⟩ i)) (fun i => halfQ (CT755Cell13.leafLo ⟨51, by decide⟩ i) (CT755Cell13.leafHi ⟨51, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2312 (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨52, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell13.leafLo ⟨52, by decide⟩ i) (CT755Cell13.leafHi ⟨52, by decide⟩ i)) (fun i => halfQ (CT755Cell13.leafLo ⟨52, by decide⟩ i) (CT755Cell13.leafHi ⟨52, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2313 (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨53, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell13.leafLo ⟨53, by decide⟩ i) (CT755Cell13.leafHi ⟨53, by decide⟩ i)) (fun i => halfQ (CT755Cell13.leafLo ⟨53, by decide⟩ i) (CT755Cell13.leafHi ⟨53, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2314 (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨54, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell13.leafLo ⟨54, by decide⟩ i) (CT755Cell13.leafHi ⟨54, by decide⟩ i)) (fun i => halfQ (CT755Cell13.leafLo ⟨54, by decide⟩ i) (CT755Cell13.leafHi ⟨54, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2315 (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨55, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell13.leafLo ⟨55, by decide⟩ i) (CT755Cell13.leafHi ⟨55, by decide⟩ i)) (fun i => halfQ (CT755Cell13.leafLo ⟨55, by decide⟩ i) (CT755Cell13.leafHi ⟨55, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2316 (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨56, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell13.leafLo ⟨56, by decide⟩ i) (CT755Cell13.leafHi ⟨56, by decide⟩ i)) (fun i => halfQ (CT755Cell13.leafLo ⟨56, by decide⟩ i) (CT755Cell13.leafHi ⟨56, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2317 (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨57, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell13.leafLo ⟨57, by decide⟩ i) (CT755Cell13.leafHi ⟨57, by decide⟩ i)) (fun i => halfQ (CT755Cell13.leafLo ⟨57, by decide⟩ i) (CT755Cell13.leafHi ⟨57, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2318 (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨58, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell13.leafLo ⟨58, by decide⟩ i) (CT755Cell13.leafHi ⟨58, by decide⟩ i)) (fun i => halfQ (CT755Cell13.leafLo ⟨58, by decide⟩ i) (CT755Cell13.leafHi ⟨58, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2319 (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨59, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell13.leafLo ⟨59, by decide⟩ i) (CT755Cell13.leafHi ⟨59, by decide⟩ i)) (fun i => halfQ (CT755Cell13.leafLo ⟨59, by decide⟩ i) (CT755Cell13.leafHi ⟨59, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2320 (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨60, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell13.leafLo ⟨60, by decide⟩ i) (CT755Cell13.leafHi ⟨60, by decide⟩ i)) (fun i => halfQ (CT755Cell13.leafLo ⟨60, by decide⟩ i) (CT755Cell13.leafHi ⟨60, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2321 (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨61, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell13.leafLo ⟨61, by decide⟩ i) (CT755Cell13.leafHi ⟨61, by decide⟩ i)) (fun i => halfQ (CT755Cell13.leafLo ⟨61, by decide⟩ i) (CT755Cell13.leafHi ⟨61, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2322 (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨62, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell13.leafLo ⟨62, by decide⟩ i) (CT755Cell13.leafHi ⟨62, by decide⟩ i)) (fun i => halfQ (CT755Cell13.leafLo ⟨62, by decide⟩ i) (CT755Cell13.leafHi ⟨62, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2323 (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨63, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell13.leafLo ⟨63, by decide⟩ i) (CT755Cell13.leafHi ⟨63, by decide⟩ i)) (fun i => halfQ (CT755Cell13.leafLo ⟨63, by decide⟩ i) (CT755Cell13.leafHi ⟨63, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2324 (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨64, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell13.leafLo ⟨64, by decide⟩ i) (CT755Cell13.leafHi ⟨64, by decide⟩ i)) (fun i => halfQ (CT755Cell13.leafLo ⟨64, by decide⟩ i) (CT755Cell13.leafHi ⟨64, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2325 (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨65, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell13.leafLo ⟨65, by decide⟩ i) (CT755Cell13.leafHi ⟨65, by decide⟩ i)) (fun i => halfQ (CT755Cell13.leafLo ⟨65, by decide⟩ i) (CT755Cell13.leafHi ⟨65, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2326 (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨66, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell13.leafLo ⟨66, by decide⟩ i) (CT755Cell13.leafHi ⟨66, by decide⟩ i)) (fun i => halfQ (CT755Cell13.leafLo ⟨66, by decide⟩ i) (CT755Cell13.leafHi ⟨66, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2327 (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨67, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell13.leafLo ⟨67, by decide⟩ i) (CT755Cell13.leafHi ⟨67, by decide⟩ i)) (fun i => halfQ (CT755Cell13.leafLo ⟨67, by decide⟩ i) (CT755Cell13.leafHi ⟨67, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2328 (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨68, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell13.leafLo ⟨68, by decide⟩ i) (CT755Cell13.leafHi ⟨68, by decide⟩ i)) (fun i => halfQ (CT755Cell13.leafLo ⟨68, by decide⟩ i) (CT755Cell13.leafHi ⟨68, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2329 (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨69, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell13.leafLo ⟨69, by decide⟩ i) (CT755Cell13.leafHi ⟨69, by decide⟩ i)) (fun i => halfQ (CT755Cell13.leafLo ⟨69, by decide⟩ i) (CT755Cell13.leafHi ⟨69, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2330 (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨70, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell13.leafLo ⟨70, by decide⟩ i) (CT755Cell13.leafHi ⟨70, by decide⟩ i)) (fun i => halfQ (CT755Cell13.leafLo ⟨70, by decide⟩ i) (CT755Cell13.leafHi ⟨70, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2331 (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨71, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell13.leafLo ⟨71, by decide⟩ i) (CT755Cell13.leafHi ⟨71, by decide⟩ i)) (fun i => halfQ (CT755Cell13.leafLo ⟨71, by decide⟩ i) (CT755Cell13.leafHi ⟨71, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2332 (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨72, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell13.leafLo ⟨72, by decide⟩ i) (CT755Cell13.leafHi ⟨72, by decide⟩ i)) (fun i => halfQ (CT755Cell13.leafLo ⟨72, by decide⟩ i) (CT755Cell13.leafHi ⟨72, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2333 (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨73, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell13.leafLo ⟨73, by decide⟩ i) (CT755Cell13.leafHi ⟨73, by decide⟩ i)) (fun i => halfQ (CT755Cell13.leafLo ⟨73, by decide⟩ i) (CT755Cell13.leafHi ⟨73, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2334 (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨74, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell13.leafLo ⟨74, by decide⟩ i) (CT755Cell13.leafHi ⟨74, by decide⟩ i)) (fun i => halfQ (CT755Cell13.leafLo ⟨74, by decide⟩ i) (CT755Cell13.leafHi ⟨74, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2335 (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨75, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell13.leafLo ⟨75, by decide⟩ i) (CT755Cell13.leafHi ⟨75, by decide⟩ i)) (fun i => halfQ (CT755Cell13.leafLo ⟨75, by decide⟩ i) (CT755Cell13.leafHi ⟨75, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2336 (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨76, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell13.leafLo ⟨76, by decide⟩ i) (CT755Cell13.leafHi ⟨76, by decide⟩ i)) (fun i => halfQ (CT755Cell13.leafLo ⟨76, by decide⟩ i) (CT755Cell13.leafHi ⟨76, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2337 (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨77, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell13.leafLo ⟨77, by decide⟩ i) (CT755Cell13.leafHi ⟨77, by decide⟩ i)) (fun i => halfQ (CT755Cell13.leafLo ⟨77, by decide⟩ i) (CT755Cell13.leafHi ⟨77, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2338 (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨78, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell13.leafLo ⟨78, by decide⟩ i) (CT755Cell13.leafHi ⟨78, by decide⟩ i)) (fun i => halfQ (CT755Cell13.leafLo ⟨78, by decide⟩ i) (CT755Cell13.leafHi ⟨78, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2339 (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨79, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell13.leafLo ⟨79, by decide⟩ i) (CT755Cell13.leafHi ⟨79, by decide⟩ i)) (fun i => halfQ (CT755Cell13.leafLo ⟨79, by decide⟩ i) (CT755Cell13.leafHi ⟨79, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2340 (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨80, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell13.leafLo ⟨80, by decide⟩ i) (CT755Cell13.leafHi ⟨80, by decide⟩ i)) (fun i => halfQ (CT755Cell13.leafLo ⟨80, by decide⟩ i) (CT755Cell13.leafHi ⟨80, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2341 (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨81, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell13.leafLo ⟨81, by decide⟩ i) (CT755Cell13.leafHi ⟨81, by decide⟩ i)) (fun i => halfQ (CT755Cell13.leafLo ⟨81, by decide⟩ i) (CT755Cell13.leafHi ⟨81, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2342 (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨82, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell13.leafLo ⟨82, by decide⟩ i) (CT755Cell13.leafHi ⟨82, by decide⟩ i)) (fun i => halfQ (CT755Cell13.leafLo ⟨82, by decide⟩ i) (CT755Cell13.leafHi ⟨82, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2343 (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨83, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell13.leafLo ⟨83, by decide⟩ i) (CT755Cell13.leafHi ⟨83, by decide⟩ i)) (fun i => halfQ (CT755Cell13.leafLo ⟨83, by decide⟩ i) (CT755Cell13.leafHi ⟨83, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- The cell leaves as one dispatch. -/
theorem all_leaves (j : Fin 84) : ∀ x : Fin 6 → ℝ,
    (CT755Cell13.leafB j).mem x → SB755.P x := by
  intro x hx
  fin_cases j
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B6.L2260.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_2261 x hx) (P2LmainB35.L2261.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2262 x hx) (P2LmainB35.L2262.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2263 x hx) (P2LmainB35.L2263.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2264 x hx) (P2LmainB35.L2264.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2265 x hx) (P2LmainB36.L2265.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B6.L2266.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B6.L2267.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_2268 x hx) (P2LmainB36.L2268.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2269 x hx) (P2LmainB36.L2269.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B6.L2270.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_2271 x hx) (P2LmainB36.L2271.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2272 x hx) (P2LmainB36.L2272.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2273 x hx) (P2LmainB36.L2273.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2274 x hx) (P2LmainB36.L2274.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2275 x hx) (P2LmainB36.L2275.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2276 x hx) (P2LmainB36.L2276.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2277 x hx) (P2LmainB36.L2277.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B6.L2278.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B6.L2279.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_2280 x hx) (P2LmainB36.L2280.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2281 x hx) (P2LmainB36.L2281.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B6.L2282.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_2283 x hx) (P2LmainB36.L2283.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2284 x hx) (P2LmainB36.L2284.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2285 x hx) (P2LmainB36.L2285.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2286 x hx) (P2LmainB36.L2286.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2287 x hx) (P2LmainB36.L2287.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2288 x hx) (P2LmainB36.L2288.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2289 x hx) (P2LmainB36.L2289.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B6.L2290.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B6.L2291.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_2292 x hx) (P2LmainB36.L2292.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2293 x hx) (P2LmainB36.L2293.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B6.L2294.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_2295 x hx) (P2LmainB36.L2295.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2296 x hx) (P2LmainB36.L2296.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2297 x hx) (P2LmainB36.L2297.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2298 x hx) (P2LmainB36.L2298.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B6.L2299.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_2300 x hx) (P2LmainB37.L2300.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2301 x hx) (P2LmainB37.L2301.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2302 x hx) (P2LmainB37.L2302.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2303 x hx) (P2LmainB37.L2303.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2304 x hx) (P2LmainB37.L2304.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2305 x hx) (P2LmainB37.L2305.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B6.L2306.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B6.L2307.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_2308 x hx) (P2LmainB37.L2308.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2309 x hx) (P2LmainB37.L2309.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2310 x hx) (P2LmainB37.L2310.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2311 x hx) (P2LmainB37.L2311.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2312 x hx) (P2LmainB37.L2312.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2313 x hx) (P2LmainB37.L2313.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2314 x hx) (P2LmainB37.L2314.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2315 x hx) (P2LmainB37.L2315.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2316 x hx) (P2LmainB37.L2316.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2317 x hx) (P2LmainB37.L2317.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2318 x hx) (P2LmainB37.L2318.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2319 x hx) (P2LmainB37.L2319.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2320 x hx) (P2LmainB37.L2320.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2321 x hx) (P2LmainB37.L2321.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2322 x hx) (P2LmainB37.L2322.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2323 x hx) (P2LmainB37.L2323.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2324 x hx) (P2LmainB37.L2324.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2325 x hx) (P2LmainB37.L2325.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2326 x hx) (P2LmainB37.L2326.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2327 x hx) (P2LmainB38.L2327.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2328 x hx) (P2LmainB38.L2328.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2329 x hx) (P2LmainB38.L2329.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2330 x hx) (P2LmainB38.L2330.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2331 x hx) (P2LmainB38.L2331.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2332 x hx) (P2LmainB38.L2332.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2333 x hx) (P2LmainB38.L2333.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2334 x hx) (P2LmainB38.L2334.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2335 x hx) (P2LmainB38.L2335.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2336 x hx) (P2LmainB38.L2336.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2337 x hx) (P2LmainB38.L2337.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2338 x hx) (P2LmainB38.L2338.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2339 x hx) (P2LmainB38.L2339.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2340 x hx) (P2LmainB38.L2340.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2341 x hx) (P2LmainB38.L2341.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2342 x hx) (P2LmainB38.L2342.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2343 x hx) (P2LmainB38.L2343.target_pos x hx)

/-- **Cell cover**: the whole cell box satisfies the cover predicate. -/
theorem cell_cover (x : Fin 6 → ℝ) (hx : (SB755.cellBox 13).mem x) :
    SB755.P x :=
  CT755Cell13.coverTree_covers (fun j => all_leaves j) x hx

end

#print axioms cell_cover

end RT755Cell13
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
