/-
P2RT40 — lane `t11-222-srccompact-w1` (2026-12-07).

Cell 40: 169 leaves (main:122, c135:41, s45:6).
Per-leaf disjunct dispatch + the cell cover through `CT755Cell40.coverTree`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.DeltaXTaylor
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Disj
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc135B11
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc135B12
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB149
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB150
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB151
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB152
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB153
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB154
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Ls45B3

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot755
namespace RT755Cell40

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero toQ_lt toQ_dZero)

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section

/-- Every cell leaf box has a strictly positive lower corner. -/
theorem leafLo_pos (j : Fin 169) (i : Fin 6) :
    (0 : ℚ) < ((CT755Cell40.leafLo j i).toQ) := by
  have h : (dZero.lt (CT755Cell40.leafLo j i)) = true := by
    revert j i
    decide +kernel
  have h2 := (toQ_lt dZero (CT755Cell40.leafLo j i)).mp h
  rwa [toQ_dZero] at h2

/-- `0 < x i` on any cell leaf box. -/
theorem leaf_hpos {j : Fin 169} {x : Fin 6 → ℝ}
    (hx : (CT755Cell40.leafB j).mem x) : ∀ i, 0 < x i :=
  fun i => lt_of_lt_of_le
    (show (0 : ℝ) < ((CT755Cell40.leafLo j i).toQ : ℝ) by
      exact_mod_cast leafLo_pos j i)
    (hx i).1

/-- `0 ≤ x i` on any cell leaf box. -/
theorem leaf_hnonneg {j : Fin 169} {x : Fin 6 → ℝ}
    (hx : (CT755Cell40.leafB j).mem x) : ∀ i, 0 ≤ x i :=
  fun i => le_of_lt (leaf_hpos hx i)

theorem dxp_7008 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨0, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨0, by decide⟩ i) (CT755Cell40.leafHi ⟨0, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨0, by decide⟩ i) (CT755Cell40.leafHi ⟨0, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7010 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨2, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨2, by decide⟩ i) (CT755Cell40.leafHi ⟨2, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨2, by decide⟩ i) (CT755Cell40.leafHi ⟨2, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7012 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨4, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨4, by decide⟩ i) (CT755Cell40.leafHi ⟨4, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨4, by decide⟩ i) (CT755Cell40.leafHi ⟨4, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7013 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨5, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨5, by decide⟩ i) (CT755Cell40.leafHi ⟨5, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨5, by decide⟩ i) (CT755Cell40.leafHi ⟨5, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7015 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨7, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨7, by decide⟩ i) (CT755Cell40.leafHi ⟨7, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨7, by decide⟩ i) (CT755Cell40.leafHi ⟨7, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7017 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨9, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨9, by decide⟩ i) (CT755Cell40.leafHi ⟨9, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨9, by decide⟩ i) (CT755Cell40.leafHi ⟨9, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7018 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨10, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨10, by decide⟩ i) (CT755Cell40.leafHi ⟨10, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨10, by decide⟩ i) (CT755Cell40.leafHi ⟨10, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7019 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨11, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨11, by decide⟩ i) (CT755Cell40.leafHi ⟨11, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨11, by decide⟩ i) (CT755Cell40.leafHi ⟨11, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7020 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨12, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨12, by decide⟩ i) (CT755Cell40.leafHi ⟨12, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨12, by decide⟩ i) (CT755Cell40.leafHi ⟨12, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7021 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨13, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨13, by decide⟩ i) (CT755Cell40.leafHi ⟨13, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨13, by decide⟩ i) (CT755Cell40.leafHi ⟨13, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7022 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨14, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨14, by decide⟩ i) (CT755Cell40.leafHi ⟨14, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨14, by decide⟩ i) (CT755Cell40.leafHi ⟨14, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7024 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨16, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨16, by decide⟩ i) (CT755Cell40.leafHi ⟨16, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨16, by decide⟩ i) (CT755Cell40.leafHi ⟨16, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7026 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨18, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨18, by decide⟩ i) (CT755Cell40.leafHi ⟨18, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨18, by decide⟩ i) (CT755Cell40.leafHi ⟨18, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7027 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨19, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨19, by decide⟩ i) (CT755Cell40.leafHi ⟨19, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨19, by decide⟩ i) (CT755Cell40.leafHi ⟨19, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7029 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨21, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨21, by decide⟩ i) (CT755Cell40.leafHi ⟨21, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨21, by decide⟩ i) (CT755Cell40.leafHi ⟨21, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7031 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨23, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨23, by decide⟩ i) (CT755Cell40.leafHi ⟨23, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨23, by decide⟩ i) (CT755Cell40.leafHi ⟨23, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7032 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨24, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨24, by decide⟩ i) (CT755Cell40.leafHi ⟨24, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨24, by decide⟩ i) (CT755Cell40.leafHi ⟨24, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7033 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨25, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨25, by decide⟩ i) (CT755Cell40.leafHi ⟨25, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨25, by decide⟩ i) (CT755Cell40.leafHi ⟨25, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7034 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨26, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨26, by decide⟩ i) (CT755Cell40.leafHi ⟨26, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨26, by decide⟩ i) (CT755Cell40.leafHi ⟨26, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7035 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨27, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨27, by decide⟩ i) (CT755Cell40.leafHi ⟨27, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨27, by decide⟩ i) (CT755Cell40.leafHi ⟨27, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7037 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨29, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨29, by decide⟩ i) (CT755Cell40.leafHi ⟨29, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨29, by decide⟩ i) (CT755Cell40.leafHi ⟨29, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7039 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨31, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨31, by decide⟩ i) (CT755Cell40.leafHi ⟨31, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨31, by decide⟩ i) (CT755Cell40.leafHi ⟨31, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7042 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨34, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨34, by decide⟩ i) (CT755Cell40.leafHi ⟨34, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨34, by decide⟩ i) (CT755Cell40.leafHi ⟨34, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7044 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨36, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨36, by decide⟩ i) (CT755Cell40.leafHi ⟨36, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨36, by decide⟩ i) (CT755Cell40.leafHi ⟨36, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7046 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨38, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨38, by decide⟩ i) (CT755Cell40.leafHi ⟨38, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨38, by decide⟩ i) (CT755Cell40.leafHi ⟨38, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7048 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨40, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨40, by decide⟩ i) (CT755Cell40.leafHi ⟨40, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨40, by decide⟩ i) (CT755Cell40.leafHi ⟨40, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7050 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨42, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨42, by decide⟩ i) (CT755Cell40.leafHi ⟨42, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨42, by decide⟩ i) (CT755Cell40.leafHi ⟨42, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7051 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨43, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨43, by decide⟩ i) (CT755Cell40.leafHi ⟨43, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨43, by decide⟩ i) (CT755Cell40.leafHi ⟨43, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7053 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨45, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨45, by decide⟩ i) (CT755Cell40.leafHi ⟨45, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨45, by decide⟩ i) (CT755Cell40.leafHi ⟨45, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7055 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨47, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨47, by decide⟩ i) (CT755Cell40.leafHi ⟨47, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨47, by decide⟩ i) (CT755Cell40.leafHi ⟨47, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7057 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨49, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨49, by decide⟩ i) (CT755Cell40.leafHi ⟨49, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨49, by decide⟩ i) (CT755Cell40.leafHi ⟨49, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7059 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨51, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨51, by decide⟩ i) (CT755Cell40.leafHi ⟨51, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨51, by decide⟩ i) (CT755Cell40.leafHi ⟨51, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7062 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨54, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨54, by decide⟩ i) (CT755Cell40.leafHi ⟨54, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨54, by decide⟩ i) (CT755Cell40.leafHi ⟨54, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7064 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨56, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨56, by decide⟩ i) (CT755Cell40.leafHi ⟨56, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨56, by decide⟩ i) (CT755Cell40.leafHi ⟨56, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7065 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨57, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨57, by decide⟩ i) (CT755Cell40.leafHi ⟨57, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨57, by decide⟩ i) (CT755Cell40.leafHi ⟨57, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7067 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨59, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨59, by decide⟩ i) (CT755Cell40.leafHi ⟨59, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨59, by decide⟩ i) (CT755Cell40.leafHi ⟨59, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7069 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨61, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨61, by decide⟩ i) (CT755Cell40.leafHi ⟨61, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨61, by decide⟩ i) (CT755Cell40.leafHi ⟨61, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7070 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨62, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨62, by decide⟩ i) (CT755Cell40.leafHi ⟨62, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨62, by decide⟩ i) (CT755Cell40.leafHi ⟨62, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7071 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨63, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨63, by decide⟩ i) (CT755Cell40.leafHi ⟨63, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨63, by decide⟩ i) (CT755Cell40.leafHi ⟨63, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7072 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨64, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨64, by decide⟩ i) (CT755Cell40.leafHi ⟨64, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨64, by decide⟩ i) (CT755Cell40.leafHi ⟨64, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7073 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨65, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨65, by decide⟩ i) (CT755Cell40.leafHi ⟨65, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨65, by decide⟩ i) (CT755Cell40.leafHi ⟨65, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7076 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨68, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨68, by decide⟩ i) (CT755Cell40.leafHi ⟨68, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨68, by decide⟩ i) (CT755Cell40.leafHi ⟨68, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7077 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨69, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨69, by decide⟩ i) (CT755Cell40.leafHi ⟨69, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨69, by decide⟩ i) (CT755Cell40.leafHi ⟨69, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7080 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨72, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨72, by decide⟩ i) (CT755Cell40.leafHi ⟨72, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨72, by decide⟩ i) (CT755Cell40.leafHi ⟨72, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7081 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨73, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨73, by decide⟩ i) (CT755Cell40.leafHi ⟨73, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨73, by decide⟩ i) (CT755Cell40.leafHi ⟨73, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7082 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨74, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨74, by decide⟩ i) (CT755Cell40.leafHi ⟨74, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨74, by decide⟩ i) (CT755Cell40.leafHi ⟨74, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7083 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨75, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨75, by decide⟩ i) (CT755Cell40.leafHi ⟨75, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨75, by decide⟩ i) (CT755Cell40.leafHi ⟨75, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7084 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨76, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨76, by decide⟩ i) (CT755Cell40.leafHi ⟨76, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨76, by decide⟩ i) (CT755Cell40.leafHi ⟨76, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7085 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨77, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨77, by decide⟩ i) (CT755Cell40.leafHi ⟨77, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨77, by decide⟩ i) (CT755Cell40.leafHi ⟨77, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7086 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨78, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨78, by decide⟩ i) (CT755Cell40.leafHi ⟨78, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨78, by decide⟩ i) (CT755Cell40.leafHi ⟨78, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7088 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨80, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨80, by decide⟩ i) (CT755Cell40.leafHi ⟨80, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨80, by decide⟩ i) (CT755Cell40.leafHi ⟨80, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7089 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨81, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨81, by decide⟩ i) (CT755Cell40.leafHi ⟨81, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨81, by decide⟩ i) (CT755Cell40.leafHi ⟨81, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7091 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨83, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨83, by decide⟩ i) (CT755Cell40.leafHi ⟨83, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨83, by decide⟩ i) (CT755Cell40.leafHi ⟨83, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7092 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨84, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨84, by decide⟩ i) (CT755Cell40.leafHi ⟨84, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨84, by decide⟩ i) (CT755Cell40.leafHi ⟨84, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7094 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨86, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨86, by decide⟩ i) (CT755Cell40.leafHi ⟨86, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨86, by decide⟩ i) (CT755Cell40.leafHi ⟨86, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7096 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨88, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨88, by decide⟩ i) (CT755Cell40.leafHi ⟨88, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨88, by decide⟩ i) (CT755Cell40.leafHi ⟨88, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7097 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨89, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨89, by decide⟩ i) (CT755Cell40.leafHi ⟨89, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨89, by decide⟩ i) (CT755Cell40.leafHi ⟨89, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7098 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨90, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨90, by decide⟩ i) (CT755Cell40.leafHi ⟨90, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨90, by decide⟩ i) (CT755Cell40.leafHi ⟨90, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7099 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨91, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨91, by decide⟩ i) (CT755Cell40.leafHi ⟨91, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨91, by decide⟩ i) (CT755Cell40.leafHi ⟨91, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7100 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨92, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨92, by decide⟩ i) (CT755Cell40.leafHi ⟨92, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨92, by decide⟩ i) (CT755Cell40.leafHi ⟨92, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7102 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨94, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨94, by decide⟩ i) (CT755Cell40.leafHi ⟨94, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨94, by decide⟩ i) (CT755Cell40.leafHi ⟨94, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7106 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨98, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨98, by decide⟩ i) (CT755Cell40.leafHi ⟨98, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨98, by decide⟩ i) (CT755Cell40.leafHi ⟨98, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7108 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨100, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨100, by decide⟩ i) (CT755Cell40.leafHi ⟨100, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨100, by decide⟩ i) (CT755Cell40.leafHi ⟨100, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7111 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨103, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨103, by decide⟩ i) (CT755Cell40.leafHi ⟨103, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨103, by decide⟩ i) (CT755Cell40.leafHi ⟨103, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7112 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨104, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨104, by decide⟩ i) (CT755Cell40.leafHi ⟨104, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨104, by decide⟩ i) (CT755Cell40.leafHi ⟨104, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7114 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨106, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨106, by decide⟩ i) (CT755Cell40.leafHi ⟨106, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨106, by decide⟩ i) (CT755Cell40.leafHi ⟨106, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7116 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨108, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨108, by decide⟩ i) (CT755Cell40.leafHi ⟨108, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨108, by decide⟩ i) (CT755Cell40.leafHi ⟨108, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7118 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨110, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨110, by decide⟩ i) (CT755Cell40.leafHi ⟨110, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨110, by decide⟩ i) (CT755Cell40.leafHi ⟨110, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7121 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨113, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨113, by decide⟩ i) (CT755Cell40.leafHi ⟨113, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨113, by decide⟩ i) (CT755Cell40.leafHi ⟨113, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7122 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨114, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨114, by decide⟩ i) (CT755Cell40.leafHi ⟨114, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨114, by decide⟩ i) (CT755Cell40.leafHi ⟨114, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7123 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨115, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨115, by decide⟩ i) (CT755Cell40.leafHi ⟨115, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨115, by decide⟩ i) (CT755Cell40.leafHi ⟨115, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7125 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨117, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨117, by decide⟩ i) (CT755Cell40.leafHi ⟨117, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨117, by decide⟩ i) (CT755Cell40.leafHi ⟨117, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7127 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨119, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨119, by decide⟩ i) (CT755Cell40.leafHi ⟨119, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨119, by decide⟩ i) (CT755Cell40.leafHi ⟨119, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7128 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨120, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨120, by decide⟩ i) (CT755Cell40.leafHi ⟨120, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨120, by decide⟩ i) (CT755Cell40.leafHi ⟨120, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7129 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨121, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨121, by decide⟩ i) (CT755Cell40.leafHi ⟨121, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨121, by decide⟩ i) (CT755Cell40.leafHi ⟨121, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7130 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨122, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨122, by decide⟩ i) (CT755Cell40.leafHi ⟨122, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨122, by decide⟩ i) (CT755Cell40.leafHi ⟨122, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7131 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨123, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨123, by decide⟩ i) (CT755Cell40.leafHi ⟨123, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨123, by decide⟩ i) (CT755Cell40.leafHi ⟨123, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7132 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨124, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨124, by decide⟩ i) (CT755Cell40.leafHi ⟨124, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨124, by decide⟩ i) (CT755Cell40.leafHi ⟨124, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7133 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨125, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨125, by decide⟩ i) (CT755Cell40.leafHi ⟨125, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨125, by decide⟩ i) (CT755Cell40.leafHi ⟨125, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7134 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨126, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨126, by decide⟩ i) (CT755Cell40.leafHi ⟨126, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨126, by decide⟩ i) (CT755Cell40.leafHi ⟨126, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7135 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨127, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨127, by decide⟩ i) (CT755Cell40.leafHi ⟨127, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨127, by decide⟩ i) (CT755Cell40.leafHi ⟨127, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7136 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨128, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨128, by decide⟩ i) (CT755Cell40.leafHi ⟨128, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨128, by decide⟩ i) (CT755Cell40.leafHi ⟨128, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7137 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨129, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨129, by decide⟩ i) (CT755Cell40.leafHi ⟨129, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨129, by decide⟩ i) (CT755Cell40.leafHi ⟨129, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7138 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨130, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨130, by decide⟩ i) (CT755Cell40.leafHi ⟨130, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨130, by decide⟩ i) (CT755Cell40.leafHi ⟨130, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7139 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨131, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨131, by decide⟩ i) (CT755Cell40.leafHi ⟨131, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨131, by decide⟩ i) (CT755Cell40.leafHi ⟨131, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7140 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨132, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨132, by decide⟩ i) (CT755Cell40.leafHi ⟨132, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨132, by decide⟩ i) (CT755Cell40.leafHi ⟨132, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7141 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨133, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨133, by decide⟩ i) (CT755Cell40.leafHi ⟨133, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨133, by decide⟩ i) (CT755Cell40.leafHi ⟨133, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7142 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨134, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨134, by decide⟩ i) (CT755Cell40.leafHi ⟨134, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨134, by decide⟩ i) (CT755Cell40.leafHi ⟨134, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7143 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨135, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨135, by decide⟩ i) (CT755Cell40.leafHi ⟨135, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨135, by decide⟩ i) (CT755Cell40.leafHi ⟨135, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7144 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨136, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨136, by decide⟩ i) (CT755Cell40.leafHi ⟨136, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨136, by decide⟩ i) (CT755Cell40.leafHi ⟨136, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7145 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨137, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨137, by decide⟩ i) (CT755Cell40.leafHi ⟨137, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨137, by decide⟩ i) (CT755Cell40.leafHi ⟨137, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7146 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨138, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨138, by decide⟩ i) (CT755Cell40.leafHi ⟨138, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨138, by decide⟩ i) (CT755Cell40.leafHi ⟨138, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7147 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨139, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨139, by decide⟩ i) (CT755Cell40.leafHi ⟨139, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨139, by decide⟩ i) (CT755Cell40.leafHi ⟨139, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7148 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨140, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨140, by decide⟩ i) (CT755Cell40.leafHi ⟨140, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨140, by decide⟩ i) (CT755Cell40.leafHi ⟨140, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7149 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨141, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨141, by decide⟩ i) (CT755Cell40.leafHi ⟨141, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨141, by decide⟩ i) (CT755Cell40.leafHi ⟨141, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7150 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨142, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨142, by decide⟩ i) (CT755Cell40.leafHi ⟨142, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨142, by decide⟩ i) (CT755Cell40.leafHi ⟨142, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7151 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨143, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨143, by decide⟩ i) (CT755Cell40.leafHi ⟨143, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨143, by decide⟩ i) (CT755Cell40.leafHi ⟨143, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7152 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨144, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨144, by decide⟩ i) (CT755Cell40.leafHi ⟨144, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨144, by decide⟩ i) (CT755Cell40.leafHi ⟨144, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7153 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨145, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨145, by decide⟩ i) (CT755Cell40.leafHi ⟨145, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨145, by decide⟩ i) (CT755Cell40.leafHi ⟨145, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7154 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨146, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨146, by decide⟩ i) (CT755Cell40.leafHi ⟨146, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨146, by decide⟩ i) (CT755Cell40.leafHi ⟨146, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7155 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨147, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨147, by decide⟩ i) (CT755Cell40.leafHi ⟨147, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨147, by decide⟩ i) (CT755Cell40.leafHi ⟨147, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7156 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨148, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨148, by decide⟩ i) (CT755Cell40.leafHi ⟨148, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨148, by decide⟩ i) (CT755Cell40.leafHi ⟨148, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7157 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨149, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨149, by decide⟩ i) (CT755Cell40.leafHi ⟨149, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨149, by decide⟩ i) (CT755Cell40.leafHi ⟨149, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7158 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨150, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨150, by decide⟩ i) (CT755Cell40.leafHi ⟨150, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨150, by decide⟩ i) (CT755Cell40.leafHi ⟨150, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7159 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨151, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨151, by decide⟩ i) (CT755Cell40.leafHi ⟨151, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨151, by decide⟩ i) (CT755Cell40.leafHi ⟨151, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7160 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨152, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨152, by decide⟩ i) (CT755Cell40.leafHi ⟨152, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨152, by decide⟩ i) (CT755Cell40.leafHi ⟨152, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7161 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨153, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨153, by decide⟩ i) (CT755Cell40.leafHi ⟨153, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨153, by decide⟩ i) (CT755Cell40.leafHi ⟨153, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7162 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨154, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨154, by decide⟩ i) (CT755Cell40.leafHi ⟨154, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨154, by decide⟩ i) (CT755Cell40.leafHi ⟨154, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7163 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨155, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨155, by decide⟩ i) (CT755Cell40.leafHi ⟨155, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨155, by decide⟩ i) (CT755Cell40.leafHi ⟨155, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7164 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨156, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨156, by decide⟩ i) (CT755Cell40.leafHi ⟨156, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨156, by decide⟩ i) (CT755Cell40.leafHi ⟨156, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7165 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨157, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨157, by decide⟩ i) (CT755Cell40.leafHi ⟨157, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨157, by decide⟩ i) (CT755Cell40.leafHi ⟨157, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7166 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨158, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨158, by decide⟩ i) (CT755Cell40.leafHi ⟨158, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨158, by decide⟩ i) (CT755Cell40.leafHi ⟨158, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7167 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨159, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨159, by decide⟩ i) (CT755Cell40.leafHi ⟨159, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨159, by decide⟩ i) (CT755Cell40.leafHi ⟨159, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7168 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨160, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨160, by decide⟩ i) (CT755Cell40.leafHi ⟨160, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨160, by decide⟩ i) (CT755Cell40.leafHi ⟨160, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7169 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨161, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨161, by decide⟩ i) (CT755Cell40.leafHi ⟨161, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨161, by decide⟩ i) (CT755Cell40.leafHi ⟨161, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7170 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨162, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨162, by decide⟩ i) (CT755Cell40.leafHi ⟨162, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨162, by decide⟩ i) (CT755Cell40.leafHi ⟨162, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7171 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨163, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨163, by decide⟩ i) (CT755Cell40.leafHi ⟨163, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨163, by decide⟩ i) (CT755Cell40.leafHi ⟨163, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7172 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨164, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨164, by decide⟩ i) (CT755Cell40.leafHi ⟨164, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨164, by decide⟩ i) (CT755Cell40.leafHi ⟨164, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7173 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨165, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨165, by decide⟩ i) (CT755Cell40.leafHi ⟨165, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨165, by decide⟩ i) (CT755Cell40.leafHi ⟨165, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7174 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨166, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨166, by decide⟩ i) (CT755Cell40.leafHi ⟨166, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨166, by decide⟩ i) (CT755Cell40.leafHi ⟨166, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7175 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨167, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨167, by decide⟩ i) (CT755Cell40.leafHi ⟨167, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨167, by decide⟩ i) (CT755Cell40.leafHi ⟨167, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_7176 (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨168, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell40.leafLo ⟨168, by decide⟩ i) (CT755Cell40.leafHi ⟨168, by decide⟩ i)) (fun i => halfQ (CT755Cell40.leafLo ⟨168, by decide⟩ i) (CT755Cell40.leafHi ⟨168, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- The cell leaves as one dispatch. -/
theorem all_leaves (j : Fin 169) : ∀ x : Fin 6 → ℝ,
    (CT755Cell40.leafB j).mem x → SB755.P x := by
  intro x hx
  fin_cases j
  · exact disj_main (leaf_hpos hx) (dxp_7008 x hx) (P2LmainB149.L7008.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L7009.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_7010 x hx) (P2LmainB149.L7010.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L7011.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_7012 x hx) (P2LmainB149.L7012.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_7013 x hx) (P2LmainB149.L7013.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L7014.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_7015 x hx) (P2LmainB149.L7015.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L7016.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_7017 x hx) (P2LmainB149.L7017.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_7018 x hx) (P2LmainB149.L7018.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_7019 x hx) (P2LmainB149.L7019.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_7020 x hx) (P2LmainB149.L7020.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_7021 x hx) (P2LmainB149.L7021.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_7022 x hx) (P2LmainB149.L7022.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L7023.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_7024 x hx) (P2LmainB149.L7024.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L7025.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_7026 x hx) (P2LmainB149.L7026.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_7027 x hx) (P2LmainB149.L7027.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L7028.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_7029 x hx) (P2LmainB149.L7029.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L7030.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_7031 x hx) (P2LmainB149.L7031.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_7032 x hx) (P2LmainB149.L7032.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_7033 x hx) (P2LmainB149.L7033.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_7034 x hx) (P2LmainB149.L7034.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_7035 x hx) (P2LmainB149.L7035.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L7036.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_7037 x hx) (P2LmainB149.L7037.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L7038.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_7039 x hx) (P2LmainB150.L7039.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L7040.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L7041.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_7042 x hx) (P2LmainB150.L7042.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L7043.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_7044 x hx) (P2LmainB150.L7044.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L7045.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_7046 x hx) (P2LmainB150.L7046.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L7047.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_7048 x hx) (P2LmainB150.L7048.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L7049.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_7050 x hx) (P2LmainB150.L7050.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_7051 x hx) (P2LmainB150.L7051.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L7052.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_7053 x hx) (P2LmainB150.L7053.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L7054.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_7055 x hx) (P2LmainB150.L7055.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L7056.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_7057 x hx) (P2LmainB150.L7057.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L7058.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_7059 x hx) (P2LmainB150.L7059.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L7060.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L7061.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_7062 x hx) (P2LmainB150.L7062.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L7063.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_7064 x hx) (P2LmainB150.L7064.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_7065 x hx) (P2LmainB150.L7065.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L7066.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_7067 x hx) (P2LmainB150.L7067.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L7068.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_7069 x hx) (P2LmainB150.L7069.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_7070 x hx) (P2LmainB150.L7070.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_7071 x hx) (P2LmainB150.L7071.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_7072 x hx) (P2LmainB150.L7072.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_7073 x hx) (P2LmainB150.L7073.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L7074.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_s45 (by have h := P2Ls45B3.L7075.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_7076 x hx) (P2LmainB150.L7076.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_7077 x hx) (P2LmainB150.L7077.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L7078.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_s45 (by have h := P2Ls45B3.L7079.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_7080 x hx) (P2LmainB150.L7080.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_7081 x hx) (P2LmainB150.L7081.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_7082 x hx) (P2LmainB150.L7082.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_7083 x hx) (P2LmainB151.L7083.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_7084 x hx) (P2LmainB151.L7084.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_7085 x hx) (P2LmainB151.L7085.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_7086 x hx) (P2LmainB151.L7086.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L7087.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_7088 x hx) (P2LmainB151.L7088.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_7089 x hx) (P2LmainB151.L7089.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L7090.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_7091 x hx) (P2LmainB151.L7091.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_7092 x hx) (P2LmainB151.L7092.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L7093.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_7094 x hx) (P2LmainB151.L7094.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L7095.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_7096 x hx) (P2LmainB151.L7096.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_7097 x hx) (P2LmainB151.L7097.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_7098 x hx) (P2LmainB151.L7098.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_7099 x hx) (P2LmainB151.L7099.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_7100 x hx) (P2LmainB151.L7100.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L7101.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_7102 x hx) (P2LmainB151.L7102.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L7103.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_s45 (by have h := P2Ls45B3.L7104.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L7105.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_7106 x hx) (P2LmainB151.L7106.target_pos x hx)
  · exact disj_s45 (by have h := P2Ls45B3.L7107.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_7108 x hx) (P2LmainB151.L7108.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L7109.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_s45 (by have h := P2Ls45B3.L7110.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_7111 x hx) (P2LmainB151.L7111.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_7112 x hx) (P2LmainB151.L7112.target_pos x hx)
  · exact disj_s45 (by have h := P2Ls45B3.L7113.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_7114 x hx) (P2LmainB151.L7114.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L7115.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_7116 x hx) (P2LmainB151.L7116.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L7117.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_7118 x hx) (P2LmainB151.L7118.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L7119.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B11.L7120.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_7121 x hx) (P2LmainB151.L7121.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_7122 x hx) (P2LmainB151.L7122.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_7123 x hx) (P2LmainB151.L7123.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B12.L7124.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_7125 x hx) (P2LmainB152.L7125.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B12.L7126.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_7127 x hx) (P2LmainB152.L7127.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_7128 x hx) (P2LmainB152.L7128.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_7129 x hx) (P2LmainB152.L7129.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_7130 x hx) (P2LmainB152.L7130.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_7131 x hx) (P2LmainB152.L7131.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_7132 x hx) (P2LmainB152.L7132.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_7133 x hx) (P2LmainB152.L7133.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_7134 x hx) (P2LmainB152.L7134.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_7135 x hx) (P2LmainB152.L7135.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_7136 x hx) (P2LmainB152.L7136.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_7137 x hx) (P2LmainB152.L7137.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_7138 x hx) (P2LmainB152.L7138.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_7139 x hx) (P2LmainB152.L7139.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_7140 x hx) (P2LmainB152.L7140.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_7141 x hx) (P2LmainB152.L7141.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_7142 x hx) (P2LmainB152.L7142.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_7143 x hx) (P2LmainB152.L7143.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_7144 x hx) (P2LmainB152.L7144.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_7145 x hx) (P2LmainB152.L7145.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_7146 x hx) (P2LmainB152.L7146.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_7147 x hx) (P2LmainB152.L7147.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_7148 x hx) (P2LmainB152.L7148.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_7149 x hx) (P2LmainB152.L7149.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_7150 x hx) (P2LmainB152.L7150.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_7151 x hx) (P2LmainB153.L7151.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_7152 x hx) (P2LmainB153.L7152.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_7153 x hx) (P2LmainB153.L7153.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_7154 x hx) (P2LmainB153.L7154.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_7155 x hx) (P2LmainB153.L7155.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_7156 x hx) (P2LmainB153.L7156.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_7157 x hx) (P2LmainB153.L7157.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_7158 x hx) (P2LmainB153.L7158.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_7159 x hx) (P2LmainB153.L7159.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_7160 x hx) (P2LmainB153.L7160.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_7161 x hx) (P2LmainB153.L7161.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_7162 x hx) (P2LmainB153.L7162.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_7163 x hx) (P2LmainB153.L7163.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_7164 x hx) (P2LmainB153.L7164.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_7165 x hx) (P2LmainB153.L7165.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_7166 x hx) (P2LmainB153.L7166.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_7167 x hx) (P2LmainB153.L7167.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_7168 x hx) (P2LmainB153.L7168.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_7169 x hx) (P2LmainB153.L7169.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_7170 x hx) (P2LmainB153.L7170.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_7171 x hx) (P2LmainB153.L7171.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_7172 x hx) (P2LmainB153.L7172.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_7173 x hx) (P2LmainB153.L7173.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_7174 x hx) (P2LmainB153.L7174.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_7175 x hx) (P2LmainB153.L7175.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_7176 x hx) (P2LmainB154.L7176.target_pos x hx)

/-- **Cell cover**: the whole cell box satisfies the cover predicate. -/
theorem cell_cover (x : Fin 6 → ℝ) (hx : (SB755.cellBox 40).mem x) :
    SB755.P x :=
  CT755Cell40.coverTree_covers (fun j => all_leaves j) x hx

end

#print axioms cell_cover

end RT755Cell40
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
