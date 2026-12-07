/-
P2RT5 — lane `t11-222-srccompact-w1` (2026-12-07).

Cell 5: 196 leaves (main:125, c234:6, c126:25, c135:40).
Per-leaf disjunct dispatch + the cell cover through `CT755Cell5.coverTree`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.DeltaXTaylor
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Disj
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc126B1
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc135B2
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc234B1
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB11
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB12
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB13
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB14
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB15
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB16

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot755
namespace RT755Cell5

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero toQ_lt toQ_dZero)

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section

/-- Every cell leaf box has a strictly positive lower corner. -/
theorem leafLo_pos (j : Fin 196) (i : Fin 6) :
    (0 : ℚ) < ((CT755Cell5.leafLo j i).toQ) := by
  have h : (dZero.lt (CT755Cell5.leafLo j i)) = true := by
    revert j i
    decide +kernel
  have h2 := (toQ_lt dZero (CT755Cell5.leafLo j i)).mp h
  rwa [toQ_dZero] at h2

/-- `0 < x i` on any cell leaf box. -/
theorem leaf_hpos {j : Fin 196} {x : Fin 6 → ℝ}
    (hx : (CT755Cell5.leafB j).mem x) : ∀ i, 0 < x i :=
  fun i => lt_of_lt_of_le
    (show (0 : ℝ) < ((CT755Cell5.leafLo j i).toQ : ℝ) by
      exact_mod_cast leafLo_pos j i)
    (hx i).1

/-- `0 ≤ x i` on any cell leaf box. -/
theorem leaf_hnonneg {j : Fin 196} {x : Fin 6 → ℝ}
    (hx : (CT755Cell5.leafB j).mem x) : ∀ i, 0 ≤ x i :=
  fun i => le_of_lt (leaf_hpos hx i)

theorem dxp_1061 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨7, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨7, by decide⟩ i) (CT755Cell5.leafHi ⟨7, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨7, by decide⟩ i) (CT755Cell5.leafHi ⟨7, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1062 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨8, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨8, by decide⟩ i) (CT755Cell5.leafHi ⟨8, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨8, by decide⟩ i) (CT755Cell5.leafHi ⟨8, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1063 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨9, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨9, by decide⟩ i) (CT755Cell5.leafHi ⟨9, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨9, by decide⟩ i) (CT755Cell5.leafHi ⟨9, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1064 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨10, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨10, by decide⟩ i) (CT755Cell5.leafHi ⟨10, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨10, by decide⟩ i) (CT755Cell5.leafHi ⟨10, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1065 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨11, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨11, by decide⟩ i) (CT755Cell5.leafHi ⟨11, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨11, by decide⟩ i) (CT755Cell5.leafHi ⟨11, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1068 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨14, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨14, by decide⟩ i) (CT755Cell5.leafHi ⟨14, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨14, by decide⟩ i) (CT755Cell5.leafHi ⟨14, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1069 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨15, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨15, by decide⟩ i) (CT755Cell5.leafHi ⟨15, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨15, by decide⟩ i) (CT755Cell5.leafHi ⟨15, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1070 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨16, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨16, by decide⟩ i) (CT755Cell5.leafHi ⟨16, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨16, by decide⟩ i) (CT755Cell5.leafHi ⟨16, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1071 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨17, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨17, by decide⟩ i) (CT755Cell5.leafHi ⟨17, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨17, by decide⟩ i) (CT755Cell5.leafHi ⟨17, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1072 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨18, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨18, by decide⟩ i) (CT755Cell5.leafHi ⟨18, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨18, by decide⟩ i) (CT755Cell5.leafHi ⟨18, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1075 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨21, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨21, by decide⟩ i) (CT755Cell5.leafHi ⟨21, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨21, by decide⟩ i) (CT755Cell5.leafHi ⟨21, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1078 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨24, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨24, by decide⟩ i) (CT755Cell5.leafHi ⟨24, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨24, by decide⟩ i) (CT755Cell5.leafHi ⟨24, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1080 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨26, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨26, by decide⟩ i) (CT755Cell5.leafHi ⟨26, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨26, by decide⟩ i) (CT755Cell5.leafHi ⟨26, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1082 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨28, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨28, by decide⟩ i) (CT755Cell5.leafHi ⟨28, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨28, by decide⟩ i) (CT755Cell5.leafHi ⟨28, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1083 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨29, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨29, by decide⟩ i) (CT755Cell5.leafHi ⟨29, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨29, by decide⟩ i) (CT755Cell5.leafHi ⟨29, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1084 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨30, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨30, by decide⟩ i) (CT755Cell5.leafHi ⟨30, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨30, by decide⟩ i) (CT755Cell5.leafHi ⟨30, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1086 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨32, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨32, by decide⟩ i) (CT755Cell5.leafHi ⟨32, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨32, by decide⟩ i) (CT755Cell5.leafHi ⟨32, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1089 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨35, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨35, by decide⟩ i) (CT755Cell5.leafHi ⟨35, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨35, by decide⟩ i) (CT755Cell5.leafHi ⟨35, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1092 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨38, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨38, by decide⟩ i) (CT755Cell5.leafHi ⟨38, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨38, by decide⟩ i) (CT755Cell5.leafHi ⟨38, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1094 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨40, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨40, by decide⟩ i) (CT755Cell5.leafHi ⟨40, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨40, by decide⟩ i) (CT755Cell5.leafHi ⟨40, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1096 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨42, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨42, by decide⟩ i) (CT755Cell5.leafHi ⟨42, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨42, by decide⟩ i) (CT755Cell5.leafHi ⟨42, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1097 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨43, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨43, by decide⟩ i) (CT755Cell5.leafHi ⟨43, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨43, by decide⟩ i) (CT755Cell5.leafHi ⟨43, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1098 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨44, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨44, by decide⟩ i) (CT755Cell5.leafHi ⟨44, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨44, by decide⟩ i) (CT755Cell5.leafHi ⟨44, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1099 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨45, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨45, by decide⟩ i) (CT755Cell5.leafHi ⟨45, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨45, by decide⟩ i) (CT755Cell5.leafHi ⟨45, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1100 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨46, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨46, by decide⟩ i) (CT755Cell5.leafHi ⟨46, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨46, by decide⟩ i) (CT755Cell5.leafHi ⟨46, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1101 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨47, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨47, by decide⟩ i) (CT755Cell5.leafHi ⟨47, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨47, by decide⟩ i) (CT755Cell5.leafHi ⟨47, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1103 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨49, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨49, by decide⟩ i) (CT755Cell5.leafHi ⟨49, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨49, by decide⟩ i) (CT755Cell5.leafHi ⟨49, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1105 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨51, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨51, by decide⟩ i) (CT755Cell5.leafHi ⟨51, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨51, by decide⟩ i) (CT755Cell5.leafHi ⟨51, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1106 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨52, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨52, by decide⟩ i) (CT755Cell5.leafHi ⟨52, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨52, by decide⟩ i) (CT755Cell5.leafHi ⟨52, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1107 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨53, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨53, by decide⟩ i) (CT755Cell5.leafHi ⟨53, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨53, by decide⟩ i) (CT755Cell5.leafHi ⟨53, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1108 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨54, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨54, by decide⟩ i) (CT755Cell5.leafHi ⟨54, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨54, by decide⟩ i) (CT755Cell5.leafHi ⟨54, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1109 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨55, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨55, by decide⟩ i) (CT755Cell5.leafHi ⟨55, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨55, by decide⟩ i) (CT755Cell5.leafHi ⟨55, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1111 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨57, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨57, by decide⟩ i) (CT755Cell5.leafHi ⟨57, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨57, by decide⟩ i) (CT755Cell5.leafHi ⟨57, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1112 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨58, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨58, by decide⟩ i) (CT755Cell5.leafHi ⟨58, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨58, by decide⟩ i) (CT755Cell5.leafHi ⟨58, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1113 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨59, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨59, by decide⟩ i) (CT755Cell5.leafHi ⟨59, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨59, by decide⟩ i) (CT755Cell5.leafHi ⟨59, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1114 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨60, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨60, by decide⟩ i) (CT755Cell5.leafHi ⟨60, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨60, by decide⟩ i) (CT755Cell5.leafHi ⟨60, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1115 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨61, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨61, by decide⟩ i) (CT755Cell5.leafHi ⟨61, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨61, by decide⟩ i) (CT755Cell5.leafHi ⟨61, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1117 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨63, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨63, by decide⟩ i) (CT755Cell5.leafHi ⟨63, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨63, by decide⟩ i) (CT755Cell5.leafHi ⟨63, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1119 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨65, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨65, by decide⟩ i) (CT755Cell5.leafHi ⟨65, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨65, by decide⟩ i) (CT755Cell5.leafHi ⟨65, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1120 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨66, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨66, by decide⟩ i) (CT755Cell5.leafHi ⟨66, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨66, by decide⟩ i) (CT755Cell5.leafHi ⟨66, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1121 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨67, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨67, by decide⟩ i) (CT755Cell5.leafHi ⟨67, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨67, by decide⟩ i) (CT755Cell5.leafHi ⟨67, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1122 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨68, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨68, by decide⟩ i) (CT755Cell5.leafHi ⟨68, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨68, by decide⟩ i) (CT755Cell5.leafHi ⟨68, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1123 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨69, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨69, by decide⟩ i) (CT755Cell5.leafHi ⟨69, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨69, by decide⟩ i) (CT755Cell5.leafHi ⟨69, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1125 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨71, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨71, by decide⟩ i) (CT755Cell5.leafHi ⟨71, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨71, by decide⟩ i) (CT755Cell5.leafHi ⟨71, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1127 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨73, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨73, by decide⟩ i) (CT755Cell5.leafHi ⟨73, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨73, by decide⟩ i) (CT755Cell5.leafHi ⟨73, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1128 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨74, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨74, by decide⟩ i) (CT755Cell5.leafHi ⟨74, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨74, by decide⟩ i) (CT755Cell5.leafHi ⟨74, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1129 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨75, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨75, by decide⟩ i) (CT755Cell5.leafHi ⟨75, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨75, by decide⟩ i) (CT755Cell5.leafHi ⟨75, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1130 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨76, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨76, by decide⟩ i) (CT755Cell5.leafHi ⟨76, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨76, by decide⟩ i) (CT755Cell5.leafHi ⟨76, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1131 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨77, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨77, by decide⟩ i) (CT755Cell5.leafHi ⟨77, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨77, by decide⟩ i) (CT755Cell5.leafHi ⟨77, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1132 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨78, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨78, by decide⟩ i) (CT755Cell5.leafHi ⟨78, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨78, by decide⟩ i) (CT755Cell5.leafHi ⟨78, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1133 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨79, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨79, by decide⟩ i) (CT755Cell5.leafHi ⟨79, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨79, by decide⟩ i) (CT755Cell5.leafHi ⟨79, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1134 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨80, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨80, by decide⟩ i) (CT755Cell5.leafHi ⟨80, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨80, by decide⟩ i) (CT755Cell5.leafHi ⟨80, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1135 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨81, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨81, by decide⟩ i) (CT755Cell5.leafHi ⟨81, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨81, by decide⟩ i) (CT755Cell5.leafHi ⟨81, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1136 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨82, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨82, by decide⟩ i) (CT755Cell5.leafHi ⟨82, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨82, by decide⟩ i) (CT755Cell5.leafHi ⟨82, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1137 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨83, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨83, by decide⟩ i) (CT755Cell5.leafHi ⟨83, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨83, by decide⟩ i) (CT755Cell5.leafHi ⟨83, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1138 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨84, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨84, by decide⟩ i) (CT755Cell5.leafHi ⟨84, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨84, by decide⟩ i) (CT755Cell5.leafHi ⟨84, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1139 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨85, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨85, by decide⟩ i) (CT755Cell5.leafHi ⟨85, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨85, by decide⟩ i) (CT755Cell5.leafHi ⟨85, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1147 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨93, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨93, by decide⟩ i) (CT755Cell5.leafHi ⟨93, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨93, by decide⟩ i) (CT755Cell5.leafHi ⟨93, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1148 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨94, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨94, by decide⟩ i) (CT755Cell5.leafHi ⟨94, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨94, by decide⟩ i) (CT755Cell5.leafHi ⟨94, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1149 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨95, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨95, by decide⟩ i) (CT755Cell5.leafHi ⟨95, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨95, by decide⟩ i) (CT755Cell5.leafHi ⟨95, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1150 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨96, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨96, by decide⟩ i) (CT755Cell5.leafHi ⟨96, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨96, by decide⟩ i) (CT755Cell5.leafHi ⟨96, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1151 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨97, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨97, by decide⟩ i) (CT755Cell5.leafHi ⟨97, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨97, by decide⟩ i) (CT755Cell5.leafHi ⟨97, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1154 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨100, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨100, by decide⟩ i) (CT755Cell5.leafHi ⟨100, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨100, by decide⟩ i) (CT755Cell5.leafHi ⟨100, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1155 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨101, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨101, by decide⟩ i) (CT755Cell5.leafHi ⟨101, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨101, by decide⟩ i) (CT755Cell5.leafHi ⟨101, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1157 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨103, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨103, by decide⟩ i) (CT755Cell5.leafHi ⟨103, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨103, by decide⟩ i) (CT755Cell5.leafHi ⟨103, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1158 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨104, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨104, by decide⟩ i) (CT755Cell5.leafHi ⟨104, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨104, by decide⟩ i) (CT755Cell5.leafHi ⟨104, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1159 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨105, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨105, by decide⟩ i) (CT755Cell5.leafHi ⟨105, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨105, by decide⟩ i) (CT755Cell5.leafHi ⟨105, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1162 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨108, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨108, by decide⟩ i) (CT755Cell5.leafHi ⟨108, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨108, by decide⟩ i) (CT755Cell5.leafHi ⟨108, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1163 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨109, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨109, by decide⟩ i) (CT755Cell5.leafHi ⟨109, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨109, by decide⟩ i) (CT755Cell5.leafHi ⟨109, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1164 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨110, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨110, by decide⟩ i) (CT755Cell5.leafHi ⟨110, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨110, by decide⟩ i) (CT755Cell5.leafHi ⟨110, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1168 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨114, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨114, by decide⟩ i) (CT755Cell5.leafHi ⟨114, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨114, by decide⟩ i) (CT755Cell5.leafHi ⟨114, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1172 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨118, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨118, by decide⟩ i) (CT755Cell5.leafHi ⟨118, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨118, by decide⟩ i) (CT755Cell5.leafHi ⟨118, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1174 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨120, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨120, by decide⟩ i) (CT755Cell5.leafHi ⟨120, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨120, by decide⟩ i) (CT755Cell5.leafHi ⟨120, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1176 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨122, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨122, by decide⟩ i) (CT755Cell5.leafHi ⟨122, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨122, by decide⟩ i) (CT755Cell5.leafHi ⟨122, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1178 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨124, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨124, by decide⟩ i) (CT755Cell5.leafHi ⟨124, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨124, by decide⟩ i) (CT755Cell5.leafHi ⟨124, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1179 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨125, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨125, by decide⟩ i) (CT755Cell5.leafHi ⟨125, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨125, by decide⟩ i) (CT755Cell5.leafHi ⟨125, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1181 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨127, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨127, by decide⟩ i) (CT755Cell5.leafHi ⟨127, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨127, by decide⟩ i) (CT755Cell5.leafHi ⟨127, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1183 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨129, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨129, by decide⟩ i) (CT755Cell5.leafHi ⟨129, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨129, by decide⟩ i) (CT755Cell5.leafHi ⟨129, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1186 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨132, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨132, by decide⟩ i) (CT755Cell5.leafHi ⟨132, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨132, by decide⟩ i) (CT755Cell5.leafHi ⟨132, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1187 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨133, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨133, by decide⟩ i) (CT755Cell5.leafHi ⟨133, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨133, by decide⟩ i) (CT755Cell5.leafHi ⟨133, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1188 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨134, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨134, by decide⟩ i) (CT755Cell5.leafHi ⟨134, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨134, by decide⟩ i) (CT755Cell5.leafHi ⟨134, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1189 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨135, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨135, by decide⟩ i) (CT755Cell5.leafHi ⟨135, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨135, by decide⟩ i) (CT755Cell5.leafHi ⟨135, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1193 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨139, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨139, by decide⟩ i) (CT755Cell5.leafHi ⟨139, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨139, by decide⟩ i) (CT755Cell5.leafHi ⟨139, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1196 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨142, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨142, by decide⟩ i) (CT755Cell5.leafHi ⟨142, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨142, by decide⟩ i) (CT755Cell5.leafHi ⟨142, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1199 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨145, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨145, by decide⟩ i) (CT755Cell5.leafHi ⟨145, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨145, by decide⟩ i) (CT755Cell5.leafHi ⟨145, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1202 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨148, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨148, by decide⟩ i) (CT755Cell5.leafHi ⟨148, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨148, by decide⟩ i) (CT755Cell5.leafHi ⟨148, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1203 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨149, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨149, by decide⟩ i) (CT755Cell5.leafHi ⟨149, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨149, by decide⟩ i) (CT755Cell5.leafHi ⟨149, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1204 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨150, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨150, by decide⟩ i) (CT755Cell5.leafHi ⟨150, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨150, by decide⟩ i) (CT755Cell5.leafHi ⟨150, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1206 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨152, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨152, by decide⟩ i) (CT755Cell5.leafHi ⟨152, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨152, by decide⟩ i) (CT755Cell5.leafHi ⟨152, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1207 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨153, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨153, by decide⟩ i) (CT755Cell5.leafHi ⟨153, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨153, by decide⟩ i) (CT755Cell5.leafHi ⟨153, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1208 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨154, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨154, by decide⟩ i) (CT755Cell5.leafHi ⟨154, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨154, by decide⟩ i) (CT755Cell5.leafHi ⟨154, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1209 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨155, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨155, by decide⟩ i) (CT755Cell5.leafHi ⟨155, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨155, by decide⟩ i) (CT755Cell5.leafHi ⟨155, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1210 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨156, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨156, by decide⟩ i) (CT755Cell5.leafHi ⟨156, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨156, by decide⟩ i) (CT755Cell5.leafHi ⟨156, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1211 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨157, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨157, by decide⟩ i) (CT755Cell5.leafHi ⟨157, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨157, by decide⟩ i) (CT755Cell5.leafHi ⟨157, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1213 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨159, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨159, by decide⟩ i) (CT755Cell5.leafHi ⟨159, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨159, by decide⟩ i) (CT755Cell5.leafHi ⟨159, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1214 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨160, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨160, by decide⟩ i) (CT755Cell5.leafHi ⟨160, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨160, by decide⟩ i) (CT755Cell5.leafHi ⟨160, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1215 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨161, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨161, by decide⟩ i) (CT755Cell5.leafHi ⟨161, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨161, by decide⟩ i) (CT755Cell5.leafHi ⟨161, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1216 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨162, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨162, by decide⟩ i) (CT755Cell5.leafHi ⟨162, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨162, by decide⟩ i) (CT755Cell5.leafHi ⟨162, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1217 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨163, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨163, by decide⟩ i) (CT755Cell5.leafHi ⟨163, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨163, by decide⟩ i) (CT755Cell5.leafHi ⟨163, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1218 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨164, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨164, by decide⟩ i) (CT755Cell5.leafHi ⟨164, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨164, by decide⟩ i) (CT755Cell5.leafHi ⟨164, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1219 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨165, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨165, by decide⟩ i) (CT755Cell5.leafHi ⟨165, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨165, by decide⟩ i) (CT755Cell5.leafHi ⟨165, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1220 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨166, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨166, by decide⟩ i) (CT755Cell5.leafHi ⟨166, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨166, by decide⟩ i) (CT755Cell5.leafHi ⟨166, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1221 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨167, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨167, by decide⟩ i) (CT755Cell5.leafHi ⟨167, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨167, by decide⟩ i) (CT755Cell5.leafHi ⟨167, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1223 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨169, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨169, by decide⟩ i) (CT755Cell5.leafHi ⟨169, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨169, by decide⟩ i) (CT755Cell5.leafHi ⟨169, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1225 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨171, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨171, by decide⟩ i) (CT755Cell5.leafHi ⟨171, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨171, by decide⟩ i) (CT755Cell5.leafHi ⟨171, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1226 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨172, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨172, by decide⟩ i) (CT755Cell5.leafHi ⟨172, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨172, by decide⟩ i) (CT755Cell5.leafHi ⟨172, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1227 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨173, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨173, by decide⟩ i) (CT755Cell5.leafHi ⟨173, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨173, by decide⟩ i) (CT755Cell5.leafHi ⟨173, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1228 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨174, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨174, by decide⟩ i) (CT755Cell5.leafHi ⟨174, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨174, by decide⟩ i) (CT755Cell5.leafHi ⟨174, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1229 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨175, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨175, by decide⟩ i) (CT755Cell5.leafHi ⟨175, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨175, by decide⟩ i) (CT755Cell5.leafHi ⟨175, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1231 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨177, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨177, by decide⟩ i) (CT755Cell5.leafHi ⟨177, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨177, by decide⟩ i) (CT755Cell5.leafHi ⟨177, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1234 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨180, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨180, by decide⟩ i) (CT755Cell5.leafHi ⟨180, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨180, by decide⟩ i) (CT755Cell5.leafHi ⟨180, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1235 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨181, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨181, by decide⟩ i) (CT755Cell5.leafHi ⟨181, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨181, by decide⟩ i) (CT755Cell5.leafHi ⟨181, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1237 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨183, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨183, by decide⟩ i) (CT755Cell5.leafHi ⟨183, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨183, by decide⟩ i) (CT755Cell5.leafHi ⟨183, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1238 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨184, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨184, by decide⟩ i) (CT755Cell5.leafHi ⟨184, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨184, by decide⟩ i) (CT755Cell5.leafHi ⟨184, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1239 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨185, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨185, by decide⟩ i) (CT755Cell5.leafHi ⟨185, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨185, by decide⟩ i) (CT755Cell5.leafHi ⟨185, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1240 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨186, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨186, by decide⟩ i) (CT755Cell5.leafHi ⟨186, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨186, by decide⟩ i) (CT755Cell5.leafHi ⟨186, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1241 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨187, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨187, by decide⟩ i) (CT755Cell5.leafHi ⟨187, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨187, by decide⟩ i) (CT755Cell5.leafHi ⟨187, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1242 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨188, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨188, by decide⟩ i) (CT755Cell5.leafHi ⟨188, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨188, by decide⟩ i) (CT755Cell5.leafHi ⟨188, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1243 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨189, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨189, by decide⟩ i) (CT755Cell5.leafHi ⟨189, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨189, by decide⟩ i) (CT755Cell5.leafHi ⟨189, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1244 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨190, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨190, by decide⟩ i) (CT755Cell5.leafHi ⟨190, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨190, by decide⟩ i) (CT755Cell5.leafHi ⟨190, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1245 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨191, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨191, by decide⟩ i) (CT755Cell5.leafHi ⟨191, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨191, by decide⟩ i) (CT755Cell5.leafHi ⟨191, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1246 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨192, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨192, by decide⟩ i) (CT755Cell5.leafHi ⟨192, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨192, by decide⟩ i) (CT755Cell5.leafHi ⟨192, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1247 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨193, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨193, by decide⟩ i) (CT755Cell5.leafHi ⟨193, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨193, by decide⟩ i) (CT755Cell5.leafHi ⟨193, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1248 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨194, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨194, by decide⟩ i) (CT755Cell5.leafHi ⟨194, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨194, by decide⟩ i) (CT755Cell5.leafHi ⟨194, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1249 (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨195, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell5.leafLo ⟨195, by decide⟩ i) (CT755Cell5.leafHi ⟨195, by decide⟩ i)) (fun i => halfQ (CT755Cell5.leafLo ⟨195, by decide⟩ i) (CT755Cell5.leafHi ⟨195, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- The cell leaves as one dispatch. -/
theorem all_leaves (j : Fin 196) : ∀ x : Fin 6 → ℝ,
    (CT755Cell5.leafB j).mem x → SB755.P x := by
  intro x hx
  fin_cases j
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B1.L1054.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B2.L1055.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B2.L1056.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B2.L1057.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B2.L1058.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B1.L1059.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B2.L1060.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1061 x hx) (P2LmainB11.L1061.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1062 x hx) (P2LmainB11.L1062.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1063 x hx) (P2LmainB11.L1063.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1064 x hx) (P2LmainB11.L1064.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1065 x hx) (P2LmainB11.L1065.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B1.L1066.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B2.L1067.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1068 x hx) (P2LmainB11.L1068.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1069 x hx) (P2LmainB11.L1069.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1070 x hx) (P2LmainB11.L1070.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1071 x hx) (P2LmainB11.L1071.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1072 x hx) (P2LmainB11.L1072.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B1.L1073.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B2.L1074.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1075 x hx) (P2LmainB11.L1075.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B2.L1076.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B1.L1077.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1078 x hx) (P2LmainB11.L1078.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B1.L1079.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1080 x hx) (P2LmainB11.L1080.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B2.L1081.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1082 x hx) (P2LmainB11.L1082.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1083 x hx) (P2LmainB11.L1083.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1084 x hx) (P2LmainB11.L1084.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B2.L1085.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1086 x hx) (P2LmainB12.L1086.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B1.L1087.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B2.L1088.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1089 x hx) (P2LmainB12.L1089.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B2.L1090.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B1.L1091.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1092 x hx) (P2LmainB12.L1092.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B1.L1093.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1094 x hx) (P2LmainB12.L1094.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B2.L1095.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1096 x hx) (P2LmainB12.L1096.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1097 x hx) (P2LmainB12.L1097.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1098 x hx) (P2LmainB12.L1098.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1099 x hx) (P2LmainB12.L1099.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1100 x hx) (P2LmainB12.L1100.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1101 x hx) (P2LmainB12.L1101.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B2.L1102.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1103 x hx) (P2LmainB12.L1103.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B1.L1104.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1105 x hx) (P2LmainB12.L1105.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1106 x hx) (P2LmainB12.L1106.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1107 x hx) (P2LmainB12.L1107.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1108 x hx) (P2LmainB12.L1108.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1109 x hx) (P2LmainB12.L1109.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B1.L1110.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1111 x hx) (P2LmainB12.L1111.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1112 x hx) (P2LmainB12.L1112.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1113 x hx) (P2LmainB12.L1113.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1114 x hx) (P2LmainB12.L1114.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1115 x hx) (P2LmainB12.L1115.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B2.L1116.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1117 x hx) (P2LmainB12.L1117.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B2.L1118.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1119 x hx) (P2LmainB12.L1119.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1120 x hx) (P2LmainB12.L1120.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1121 x hx) (P2LmainB12.L1121.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1122 x hx) (P2LmainB13.L1122.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1123 x hx) (P2LmainB13.L1123.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B2.L1124.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1125 x hx) (P2LmainB13.L1125.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B2.L1126.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1127 x hx) (P2LmainB13.L1127.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1128 x hx) (P2LmainB13.L1128.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1129 x hx) (P2LmainB13.L1129.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1130 x hx) (P2LmainB13.L1130.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1131 x hx) (P2LmainB13.L1131.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1132 x hx) (P2LmainB13.L1132.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1133 x hx) (P2LmainB13.L1133.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1134 x hx) (P2LmainB13.L1134.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1135 x hx) (P2LmainB13.L1135.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1136 x hx) (P2LmainB13.L1136.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1137 x hx) (P2LmainB13.L1137.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1138 x hx) (P2LmainB13.L1138.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1139 x hx) (P2LmainB13.L1139.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B1.L1140.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B2.L1141.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B2.L1142.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B2.L1143.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B2.L1144.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B1.L1145.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B2.L1146.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1147 x hx) (P2LmainB13.L1147.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1148 x hx) (P2LmainB13.L1148.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1149 x hx) (P2LmainB13.L1149.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1150 x hx) (P2LmainB13.L1150.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1151 x hx) (P2LmainB13.L1151.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B1.L1152.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B2.L1153.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1154 x hx) (P2LmainB13.L1154.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1155 x hx) (P2LmainB13.L1155.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B2.L1156.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1157 x hx) (P2LmainB13.L1157.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1158 x hx) (P2LmainB13.L1158.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1159 x hx) (P2LmainB14.L1159.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B1.L1160.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B2.L1161.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1162 x hx) (P2LmainB14.L1162.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1163 x hx) (P2LmainB14.L1163.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1164 x hx) (P2LmainB14.L1164.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B2.L1165.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B1.L1166.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B1.L1167.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1168 x hx) (P2LmainB14.L1168.target_pos x hx)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B1.L1169.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B2.L1170.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B1.L1171.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1172 x hx) (P2LmainB14.L1172.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B1.L1173.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1174 x hx) (P2LmainB14.L1174.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B1.L1175.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1176 x hx) (P2LmainB14.L1176.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B1.L1177.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1178 x hx) (P2LmainB14.L1178.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1179 x hx) (P2LmainB14.L1179.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B2.L1180.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1181 x hx) (P2LmainB14.L1181.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B2.L1182.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1183 x hx) (P2LmainB14.L1183.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B1.L1184.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B2.L1185.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1186 x hx) (P2LmainB14.L1186.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1187 x hx) (P2LmainB14.L1187.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1188 x hx) (P2LmainB14.L1188.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1189 x hx) (P2LmainB14.L1189.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B2.L1190.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B1.L1191.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B1.L1192.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1193 x hx) (P2LmainB14.L1193.target_pos x hx)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B1.L1194.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B1.L1195.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1196 x hx) (P2LmainB14.L1196.target_pos x hx)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B1.L1197.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B2.L1198.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1199 x hx) (P2LmainB14.L1199.target_pos x hx)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B1.L1200.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B2.L1201.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1202 x hx) (P2LmainB14.L1202.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1203 x hx) (P2LmainB14.L1203.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1204 x hx) (P2LmainB14.L1204.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B1.L1205.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1206 x hx) (P2LmainB14.L1206.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1207 x hx) (P2LmainB14.L1207.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1208 x hx) (P2LmainB14.L1208.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1209 x hx) (P2LmainB15.L1209.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1210 x hx) (P2LmainB15.L1210.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1211 x hx) (P2LmainB15.L1211.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B1.L1212.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1213 x hx) (P2LmainB15.L1213.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1214 x hx) (P2LmainB15.L1214.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1215 x hx) (P2LmainB15.L1215.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1216 x hx) (P2LmainB15.L1216.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1217 x hx) (P2LmainB15.L1217.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1218 x hx) (P2LmainB15.L1218.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1219 x hx) (P2LmainB15.L1219.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1220 x hx) (P2LmainB15.L1220.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1221 x hx) (P2LmainB15.L1221.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B2.L1222.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1223 x hx) (P2LmainB15.L1223.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B2.L1224.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1225 x hx) (P2LmainB15.L1225.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1226 x hx) (P2LmainB15.L1226.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1227 x hx) (P2LmainB15.L1227.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1228 x hx) (P2LmainB15.L1228.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1229 x hx) (P2LmainB15.L1229.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B2.L1230.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1231 x hx) (P2LmainB15.L1231.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B2.L1232.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B2.L1233.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1234 x hx) (P2LmainB15.L1234.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1235 x hx) (P2LmainB15.L1235.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B2.L1236.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1237 x hx) (P2LmainB15.L1237.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1238 x hx) (P2LmainB15.L1238.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1239 x hx) (P2LmainB15.L1239.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1240 x hx) (P2LmainB15.L1240.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1241 x hx) (P2LmainB16.L1241.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1242 x hx) (P2LmainB16.L1242.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1243 x hx) (P2LmainB16.L1243.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1244 x hx) (P2LmainB16.L1244.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1245 x hx) (P2LmainB16.L1245.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1246 x hx) (P2LmainB16.L1246.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1247 x hx) (P2LmainB16.L1247.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1248 x hx) (P2LmainB16.L1248.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_1249 x hx) (P2LmainB16.L1249.target_pos x hx)

/-- **Cell cover**: the whole cell box satisfies the cover predicate. -/
theorem cell_cover (x : Fin 6 → ℝ) (hx : (SB755.cellBox 5).mem x) :
    SB755.P x :=
  CT755Cell5.coverTree_covers (fun j => all_leaves j) x hx

end

#print axioms cell_cover

end RT755Cell5
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
