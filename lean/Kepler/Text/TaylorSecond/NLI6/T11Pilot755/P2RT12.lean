/-
P2RT12 — lane `t11-222-srccompact-w1` (2026-12-07).

Cell 12: 83 leaves (main:59, c135:24).
Per-leaf disjunct dispatch + the cell cover through `CT755Cell12.coverTree`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.DeltaXTaylor
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Disj
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc135B6
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB33
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB34
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB35

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot755
namespace RT755Cell12

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero toQ_lt toQ_dZero)

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section

/-- Every cell leaf box has a strictly positive lower corner. -/
theorem leafLo_pos (j : Fin 83) (i : Fin 6) :
    (0 : ℚ) < ((CT755Cell12.leafLo j i).toQ) := by
  have h : (dZero.lt (CT755Cell12.leafLo j i)) = true := by
    revert j i
    decide +kernel
  have h2 := (toQ_lt dZero (CT755Cell12.leafLo j i)).mp h
  rwa [toQ_dZero] at h2

/-- `0 < x i` on any cell leaf box. -/
theorem leaf_hpos {j : Fin 83} {x : Fin 6 → ℝ}
    (hx : (CT755Cell12.leafB j).mem x) : ∀ i, 0 < x i :=
  fun i => lt_of_lt_of_le
    (show (0 : ℝ) < ((CT755Cell12.leafLo j i).toQ : ℝ) by
      exact_mod_cast leafLo_pos j i)
    (hx i).1

/-- `0 ≤ x i` on any cell leaf box. -/
theorem leaf_hnonneg {j : Fin 83} {x : Fin 6 → ℝ}
    (hx : (CT755Cell12.leafB j).mem x) : ∀ i, 0 ≤ x i :=
  fun i => le_of_lt (leaf_hpos hx i)

theorem dxp_2178 (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨1, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell12.leafLo ⟨1, by decide⟩ i) (CT755Cell12.leafHi ⟨1, by decide⟩ i)) (fun i => halfQ (CT755Cell12.leafLo ⟨1, by decide⟩ i) (CT755Cell12.leafHi ⟨1, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2179 (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨2, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell12.leafLo ⟨2, by decide⟩ i) (CT755Cell12.leafHi ⟨2, by decide⟩ i)) (fun i => halfQ (CT755Cell12.leafLo ⟨2, by decide⟩ i) (CT755Cell12.leafHi ⟨2, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2182 (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨5, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell12.leafLo ⟨5, by decide⟩ i) (CT755Cell12.leafHi ⟨5, by decide⟩ i)) (fun i => halfQ (CT755Cell12.leafLo ⟨5, by decide⟩ i) (CT755Cell12.leafHi ⟨5, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2184 (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨7, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell12.leafLo ⟨7, by decide⟩ i) (CT755Cell12.leafHi ⟨7, by decide⟩ i)) (fun i => halfQ (CT755Cell12.leafLo ⟨7, by decide⟩ i) (CT755Cell12.leafHi ⟨7, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2185 (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨8, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell12.leafLo ⟨8, by decide⟩ i) (CT755Cell12.leafHi ⟨8, by decide⟩ i)) (fun i => halfQ (CT755Cell12.leafLo ⟨8, by decide⟩ i) (CT755Cell12.leafHi ⟨8, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2188 (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨11, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell12.leafLo ⟨11, by decide⟩ i) (CT755Cell12.leafHi ⟨11, by decide⟩ i)) (fun i => halfQ (CT755Cell12.leafLo ⟨11, by decide⟩ i) (CT755Cell12.leafHi ⟨11, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2190 (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨13, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell12.leafLo ⟨13, by decide⟩ i) (CT755Cell12.leafHi ⟨13, by decide⟩ i)) (fun i => halfQ (CT755Cell12.leafLo ⟨13, by decide⟩ i) (CT755Cell12.leafHi ⟨13, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2191 (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨14, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell12.leafLo ⟨14, by decide⟩ i) (CT755Cell12.leafHi ⟨14, by decide⟩ i)) (fun i => halfQ (CT755Cell12.leafLo ⟨14, by decide⟩ i) (CT755Cell12.leafHi ⟨14, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2192 (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨15, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell12.leafLo ⟨15, by decide⟩ i) (CT755Cell12.leafHi ⟨15, by decide⟩ i)) (fun i => halfQ (CT755Cell12.leafLo ⟨15, by decide⟩ i) (CT755Cell12.leafHi ⟨15, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2195 (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨18, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell12.leafLo ⟨18, by decide⟩ i) (CT755Cell12.leafHi ⟨18, by decide⟩ i)) (fun i => halfQ (CT755Cell12.leafLo ⟨18, by decide⟩ i) (CT755Cell12.leafHi ⟨18, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2197 (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨20, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell12.leafLo ⟨20, by decide⟩ i) (CT755Cell12.leafHi ⟨20, by decide⟩ i)) (fun i => halfQ (CT755Cell12.leafLo ⟨20, by decide⟩ i) (CT755Cell12.leafHi ⟨20, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2198 (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨21, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell12.leafLo ⟨21, by decide⟩ i) (CT755Cell12.leafHi ⟨21, by decide⟩ i)) (fun i => halfQ (CT755Cell12.leafLo ⟨21, by decide⟩ i) (CT755Cell12.leafHi ⟨21, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2201 (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨24, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell12.leafLo ⟨24, by decide⟩ i) (CT755Cell12.leafHi ⟨24, by decide⟩ i)) (fun i => halfQ (CT755Cell12.leafLo ⟨24, by decide⟩ i) (CT755Cell12.leafHi ⟨24, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2203 (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨26, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell12.leafLo ⟨26, by decide⟩ i) (CT755Cell12.leafHi ⟨26, by decide⟩ i)) (fun i => halfQ (CT755Cell12.leafLo ⟨26, by decide⟩ i) (CT755Cell12.leafHi ⟨26, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2204 (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨27, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell12.leafLo ⟨27, by decide⟩ i) (CT755Cell12.leafHi ⟨27, by decide⟩ i)) (fun i => halfQ (CT755Cell12.leafLo ⟨27, by decide⟩ i) (CT755Cell12.leafHi ⟨27, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2205 (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨28, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell12.leafLo ⟨28, by decide⟩ i) (CT755Cell12.leafHi ⟨28, by decide⟩ i)) (fun i => halfQ (CT755Cell12.leafLo ⟨28, by decide⟩ i) (CT755Cell12.leafHi ⟨28, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2208 (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨31, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell12.leafLo ⟨31, by decide⟩ i) (CT755Cell12.leafHi ⟨31, by decide⟩ i)) (fun i => halfQ (CT755Cell12.leafLo ⟨31, by decide⟩ i) (CT755Cell12.leafHi ⟨31, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2210 (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨33, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell12.leafLo ⟨33, by decide⟩ i) (CT755Cell12.leafHi ⟨33, by decide⟩ i)) (fun i => halfQ (CT755Cell12.leafLo ⟨33, by decide⟩ i) (CT755Cell12.leafHi ⟨33, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2211 (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨34, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell12.leafLo ⟨34, by decide⟩ i) (CT755Cell12.leafHi ⟨34, by decide⟩ i)) (fun i => halfQ (CT755Cell12.leafLo ⟨34, by decide⟩ i) (CT755Cell12.leafHi ⟨34, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2214 (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨37, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell12.leafLo ⟨37, by decide⟩ i) (CT755Cell12.leafHi ⟨37, by decide⟩ i)) (fun i => halfQ (CT755Cell12.leafLo ⟨37, by decide⟩ i) (CT755Cell12.leafHi ⟨37, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2216 (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨39, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell12.leafLo ⟨39, by decide⟩ i) (CT755Cell12.leafHi ⟨39, by decide⟩ i)) (fun i => halfQ (CT755Cell12.leafLo ⟨39, by decide⟩ i) (CT755Cell12.leafHi ⟨39, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2217 (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨40, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell12.leafLo ⟨40, by decide⟩ i) (CT755Cell12.leafHi ⟨40, by decide⟩ i)) (fun i => halfQ (CT755Cell12.leafLo ⟨40, by decide⟩ i) (CT755Cell12.leafHi ⟨40, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2218 (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨41, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell12.leafLo ⟨41, by decide⟩ i) (CT755Cell12.leafHi ⟨41, by decide⟩ i)) (fun i => halfQ (CT755Cell12.leafLo ⟨41, by decide⟩ i) (CT755Cell12.leafHi ⟨41, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2221 (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨44, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell12.leafLo ⟨44, by decide⟩ i) (CT755Cell12.leafHi ⟨44, by decide⟩ i)) (fun i => halfQ (CT755Cell12.leafLo ⟨44, by decide⟩ i) (CT755Cell12.leafHi ⟨44, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2223 (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨46, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell12.leafLo ⟨46, by decide⟩ i) (CT755Cell12.leafHi ⟨46, by decide⟩ i)) (fun i => halfQ (CT755Cell12.leafLo ⟨46, by decide⟩ i) (CT755Cell12.leafHi ⟨46, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2224 (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨47, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell12.leafLo ⟨47, by decide⟩ i) (CT755Cell12.leafHi ⟨47, by decide⟩ i)) (fun i => halfQ (CT755Cell12.leafLo ⟨47, by decide⟩ i) (CT755Cell12.leafHi ⟨47, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2227 (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨50, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell12.leafLo ⟨50, by decide⟩ i) (CT755Cell12.leafHi ⟨50, by decide⟩ i)) (fun i => halfQ (CT755Cell12.leafLo ⟨50, by decide⟩ i) (CT755Cell12.leafHi ⟨50, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2228 (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨51, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell12.leafLo ⟨51, by decide⟩ i) (CT755Cell12.leafHi ⟨51, by decide⟩ i)) (fun i => halfQ (CT755Cell12.leafLo ⟨51, by decide⟩ i) (CT755Cell12.leafHi ⟨51, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2229 (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨52, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell12.leafLo ⟨52, by decide⟩ i) (CT755Cell12.leafHi ⟨52, by decide⟩ i)) (fun i => halfQ (CT755Cell12.leafLo ⟨52, by decide⟩ i) (CT755Cell12.leafHi ⟨52, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2230 (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨53, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell12.leafLo ⟨53, by decide⟩ i) (CT755Cell12.leafHi ⟨53, by decide⟩ i)) (fun i => halfQ (CT755Cell12.leafLo ⟨53, by decide⟩ i) (CT755Cell12.leafHi ⟨53, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2231 (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨54, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell12.leafLo ⟨54, by decide⟩ i) (CT755Cell12.leafHi ⟨54, by decide⟩ i)) (fun i => halfQ (CT755Cell12.leafLo ⟨54, by decide⟩ i) (CT755Cell12.leafHi ⟨54, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2232 (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨55, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell12.leafLo ⟨55, by decide⟩ i) (CT755Cell12.leafHi ⟨55, by decide⟩ i)) (fun i => halfQ (CT755Cell12.leafLo ⟨55, by decide⟩ i) (CT755Cell12.leafHi ⟨55, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2233 (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨56, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell12.leafLo ⟨56, by decide⟩ i) (CT755Cell12.leafHi ⟨56, by decide⟩ i)) (fun i => halfQ (CT755Cell12.leafLo ⟨56, by decide⟩ i) (CT755Cell12.leafHi ⟨56, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2234 (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨57, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell12.leafLo ⟨57, by decide⟩ i) (CT755Cell12.leafHi ⟨57, by decide⟩ i)) (fun i => halfQ (CT755Cell12.leafLo ⟨57, by decide⟩ i) (CT755Cell12.leafHi ⟨57, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2235 (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨58, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell12.leafLo ⟨58, by decide⟩ i) (CT755Cell12.leafHi ⟨58, by decide⟩ i)) (fun i => halfQ (CT755Cell12.leafLo ⟨58, by decide⟩ i) (CT755Cell12.leafHi ⟨58, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2236 (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨59, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell12.leafLo ⟨59, by decide⟩ i) (CT755Cell12.leafHi ⟨59, by decide⟩ i)) (fun i => halfQ (CT755Cell12.leafLo ⟨59, by decide⟩ i) (CT755Cell12.leafHi ⟨59, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2237 (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨60, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell12.leafLo ⟨60, by decide⟩ i) (CT755Cell12.leafHi ⟨60, by decide⟩ i)) (fun i => halfQ (CT755Cell12.leafLo ⟨60, by decide⟩ i) (CT755Cell12.leafHi ⟨60, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2238 (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨61, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell12.leafLo ⟨61, by decide⟩ i) (CT755Cell12.leafHi ⟨61, by decide⟩ i)) (fun i => halfQ (CT755Cell12.leafLo ⟨61, by decide⟩ i) (CT755Cell12.leafHi ⟨61, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2239 (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨62, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell12.leafLo ⟨62, by decide⟩ i) (CT755Cell12.leafHi ⟨62, by decide⟩ i)) (fun i => halfQ (CT755Cell12.leafLo ⟨62, by decide⟩ i) (CT755Cell12.leafHi ⟨62, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2240 (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨63, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell12.leafLo ⟨63, by decide⟩ i) (CT755Cell12.leafHi ⟨63, by decide⟩ i)) (fun i => halfQ (CT755Cell12.leafLo ⟨63, by decide⟩ i) (CT755Cell12.leafHi ⟨63, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2241 (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨64, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell12.leafLo ⟨64, by decide⟩ i) (CT755Cell12.leafHi ⟨64, by decide⟩ i)) (fun i => halfQ (CT755Cell12.leafLo ⟨64, by decide⟩ i) (CT755Cell12.leafHi ⟨64, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2242 (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨65, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell12.leafLo ⟨65, by decide⟩ i) (CT755Cell12.leafHi ⟨65, by decide⟩ i)) (fun i => halfQ (CT755Cell12.leafLo ⟨65, by decide⟩ i) (CT755Cell12.leafHi ⟨65, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2243 (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨66, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell12.leafLo ⟨66, by decide⟩ i) (CT755Cell12.leafHi ⟨66, by decide⟩ i)) (fun i => halfQ (CT755Cell12.leafLo ⟨66, by decide⟩ i) (CT755Cell12.leafHi ⟨66, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2244 (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨67, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell12.leafLo ⟨67, by decide⟩ i) (CT755Cell12.leafHi ⟨67, by decide⟩ i)) (fun i => halfQ (CT755Cell12.leafLo ⟨67, by decide⟩ i) (CT755Cell12.leafHi ⟨67, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2245 (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨68, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell12.leafLo ⟨68, by decide⟩ i) (CT755Cell12.leafHi ⟨68, by decide⟩ i)) (fun i => halfQ (CT755Cell12.leafLo ⟨68, by decide⟩ i) (CT755Cell12.leafHi ⟨68, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2246 (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨69, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell12.leafLo ⟨69, by decide⟩ i) (CT755Cell12.leafHi ⟨69, by decide⟩ i)) (fun i => halfQ (CT755Cell12.leafLo ⟨69, by decide⟩ i) (CT755Cell12.leafHi ⟨69, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2247 (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨70, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell12.leafLo ⟨70, by decide⟩ i) (CT755Cell12.leafHi ⟨70, by decide⟩ i)) (fun i => halfQ (CT755Cell12.leafLo ⟨70, by decide⟩ i) (CT755Cell12.leafHi ⟨70, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2248 (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨71, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell12.leafLo ⟨71, by decide⟩ i) (CT755Cell12.leafHi ⟨71, by decide⟩ i)) (fun i => halfQ (CT755Cell12.leafLo ⟨71, by decide⟩ i) (CT755Cell12.leafHi ⟨71, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2249 (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨72, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell12.leafLo ⟨72, by decide⟩ i) (CT755Cell12.leafHi ⟨72, by decide⟩ i)) (fun i => halfQ (CT755Cell12.leafLo ⟨72, by decide⟩ i) (CT755Cell12.leafHi ⟨72, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2250 (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨73, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell12.leafLo ⟨73, by decide⟩ i) (CT755Cell12.leafHi ⟨73, by decide⟩ i)) (fun i => halfQ (CT755Cell12.leafLo ⟨73, by decide⟩ i) (CT755Cell12.leafHi ⟨73, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2251 (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨74, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell12.leafLo ⟨74, by decide⟩ i) (CT755Cell12.leafHi ⟨74, by decide⟩ i)) (fun i => halfQ (CT755Cell12.leafLo ⟨74, by decide⟩ i) (CT755Cell12.leafHi ⟨74, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2252 (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨75, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell12.leafLo ⟨75, by decide⟩ i) (CT755Cell12.leafHi ⟨75, by decide⟩ i)) (fun i => halfQ (CT755Cell12.leafLo ⟨75, by decide⟩ i) (CT755Cell12.leafHi ⟨75, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2253 (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨76, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell12.leafLo ⟨76, by decide⟩ i) (CT755Cell12.leafHi ⟨76, by decide⟩ i)) (fun i => halfQ (CT755Cell12.leafLo ⟨76, by decide⟩ i) (CT755Cell12.leafHi ⟨76, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2254 (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨77, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell12.leafLo ⟨77, by decide⟩ i) (CT755Cell12.leafHi ⟨77, by decide⟩ i)) (fun i => halfQ (CT755Cell12.leafLo ⟨77, by decide⟩ i) (CT755Cell12.leafHi ⟨77, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2255 (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨78, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell12.leafLo ⟨78, by decide⟩ i) (CT755Cell12.leafHi ⟨78, by decide⟩ i)) (fun i => halfQ (CT755Cell12.leafLo ⟨78, by decide⟩ i) (CT755Cell12.leafHi ⟨78, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2256 (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨79, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell12.leafLo ⟨79, by decide⟩ i) (CT755Cell12.leafHi ⟨79, by decide⟩ i)) (fun i => halfQ (CT755Cell12.leafLo ⟨79, by decide⟩ i) (CT755Cell12.leafHi ⟨79, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2257 (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨80, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell12.leafLo ⟨80, by decide⟩ i) (CT755Cell12.leafHi ⟨80, by decide⟩ i)) (fun i => halfQ (CT755Cell12.leafLo ⟨80, by decide⟩ i) (CT755Cell12.leafHi ⟨80, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2258 (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨81, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell12.leafLo ⟨81, by decide⟩ i) (CT755Cell12.leafHi ⟨81, by decide⟩ i)) (fun i => halfQ (CT755Cell12.leafLo ⟨81, by decide⟩ i) (CT755Cell12.leafHi ⟨81, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_2259 (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨82, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell12.leafLo ⟨82, by decide⟩ i) (CT755Cell12.leafHi ⟨82, by decide⟩ i)) (fun i => halfQ (CT755Cell12.leafLo ⟨82, by decide⟩ i) (CT755Cell12.leafHi ⟨82, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- The cell leaves as one dispatch. -/
theorem all_leaves (j : Fin 83) : ∀ x : Fin 6 → ℝ,
    (CT755Cell12.leafB j).mem x → SB755.P x := by
  intro x hx
  fin_cases j
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B6.L2177.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_2178 x hx) (P2LmainB33.L2178.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2179 x hx) (P2LmainB33.L2179.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B6.L2180.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B6.L2181.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_2182 x hx) (P2LmainB33.L2182.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B6.L2183.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_2184 x hx) (P2LmainB33.L2184.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2185 x hx) (P2LmainB33.L2185.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B6.L2186.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B6.L2187.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_2188 x hx) (P2LmainB33.L2188.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B6.L2189.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_2190 x hx) (P2LmainB33.L2190.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2191 x hx) (P2LmainB33.L2191.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2192 x hx) (P2LmainB33.L2192.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B6.L2193.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B6.L2194.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_2195 x hx) (P2LmainB33.L2195.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B6.L2196.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_2197 x hx) (P2LmainB33.L2197.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2198 x hx) (P2LmainB33.L2198.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B6.L2199.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B6.L2200.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_2201 x hx) (P2LmainB33.L2201.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B6.L2202.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_2203 x hx) (P2LmainB34.L2203.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2204 x hx) (P2LmainB34.L2204.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2205 x hx) (P2LmainB34.L2205.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B6.L2206.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B6.L2207.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_2208 x hx) (P2LmainB34.L2208.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B6.L2209.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_2210 x hx) (P2LmainB34.L2210.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2211 x hx) (P2LmainB34.L2211.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B6.L2212.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B6.L2213.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_2214 x hx) (P2LmainB34.L2214.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B6.L2215.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_2216 x hx) (P2LmainB34.L2216.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2217 x hx) (P2LmainB34.L2217.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2218 x hx) (P2LmainB34.L2218.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B6.L2219.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B6.L2220.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_2221 x hx) (P2LmainB34.L2221.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B6.L2222.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_2223 x hx) (P2LmainB34.L2223.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2224 x hx) (P2LmainB34.L2224.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B6.L2225.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B6.L2226.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_2227 x hx) (P2LmainB34.L2227.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2228 x hx) (P2LmainB34.L2228.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2229 x hx) (P2LmainB34.L2229.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2230 x hx) (P2LmainB34.L2230.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2231 x hx) (P2LmainB34.L2231.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2232 x hx) (P2LmainB34.L2232.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2233 x hx) (P2LmainB34.L2233.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2234 x hx) (P2LmainB34.L2234.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2235 x hx) (P2LmainB34.L2235.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2236 x hx) (P2LmainB34.L2236.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2237 x hx) (P2LmainB34.L2237.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2238 x hx) (P2LmainB34.L2238.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2239 x hx) (P2LmainB35.L2239.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2240 x hx) (P2LmainB35.L2240.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2241 x hx) (P2LmainB35.L2241.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2242 x hx) (P2LmainB35.L2242.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2243 x hx) (P2LmainB35.L2243.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2244 x hx) (P2LmainB35.L2244.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2245 x hx) (P2LmainB35.L2245.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2246 x hx) (P2LmainB35.L2246.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2247 x hx) (P2LmainB35.L2247.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2248 x hx) (P2LmainB35.L2248.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2249 x hx) (P2LmainB35.L2249.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2250 x hx) (P2LmainB35.L2250.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2251 x hx) (P2LmainB35.L2251.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2252 x hx) (P2LmainB35.L2252.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2253 x hx) (P2LmainB35.L2253.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2254 x hx) (P2LmainB35.L2254.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2255 x hx) (P2LmainB35.L2255.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2256 x hx) (P2LmainB35.L2256.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2257 x hx) (P2LmainB35.L2257.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2258 x hx) (P2LmainB35.L2258.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_2259 x hx) (P2LmainB35.L2259.target_pos x hx)

/-- **Cell cover**: the whole cell box satisfies the cover predicate. -/
theorem cell_cover (x : Fin 6 → ℝ) (hx : (SB755.cellBox 12).mem x) :
    SB755.P x :=
  CT755Cell12.coverTree_covers (fun j => all_leaves j) x hx

end

#print axioms cell_cover

end RT755Cell12
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
