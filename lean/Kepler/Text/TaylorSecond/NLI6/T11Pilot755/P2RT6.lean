/-
P2RT6 — lane `t11-222-srccompact-w1` (2026-12-07).

Cell 6: 167 leaves (main:52, c135:111, s45:4).
Per-leaf disjunct dispatch + the cell cover through `CT755Cell6.coverTree`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.DeltaXTaylor
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Disj
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc135B2
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc135B3
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB16
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB17
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB18
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Ls45B0

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot755
namespace RT755Cell6

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero toQ_lt toQ_dZero)

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section

/-- Every cell leaf box has a strictly positive lower corner. -/
theorem leafLo_pos (j : Fin 167) (i : Fin 6) :
    (0 : ℚ) < ((CT755Cell6.leafLo j i).toQ) := by
  have h : (dZero.lt (CT755Cell6.leafLo j i)) = true := by
    revert j i
    decide +kernel
  have h2 := (toQ_lt dZero (CT755Cell6.leafLo j i)).mp h
  rwa [toQ_dZero] at h2

/-- `0 < x i` on any cell leaf box. -/
theorem leaf_hpos {j : Fin 167} {x : Fin 6 → ℝ}
    (hx : (CT755Cell6.leafB j).mem x) : ∀ i, 0 < x i :=
  fun i => lt_of_lt_of_le
    (show (0 : ℝ) < ((CT755Cell6.leafLo j i).toQ : ℝ) by
      exact_mod_cast leafLo_pos j i)
    (hx i).1

/-- `0 ≤ x i` on any cell leaf box. -/
theorem leaf_hnonneg {j : Fin 167} {x : Fin 6 → ℝ}
    (hx : (CT755Cell6.leafB j).mem x) : ∀ i, 0 ≤ x i :=
  fun i => le_of_lt (leaf_hpos hx i)

theorem dxp_1257 (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨7, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell6.leafLo ⟨7, by decide⟩ i) (CT755Cell6.leafHi ⟨7, by decide⟩ i)) (fun i => halfQ (CT755Cell6.leafLo ⟨7, by decide⟩ i) (CT755Cell6.leafHi ⟨7, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1259 (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨9, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell6.leafLo ⟨9, by decide⟩ i) (CT755Cell6.leafHi ⟨9, by decide⟩ i)) (fun i => halfQ (CT755Cell6.leafLo ⟨9, by decide⟩ i) (CT755Cell6.leafHi ⟨9, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1262 (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨12, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell6.leafLo ⟨12, by decide⟩ i) (CT755Cell6.leafHi ⟨12, by decide⟩ i)) (fun i => halfQ (CT755Cell6.leafLo ⟨12, by decide⟩ i) (CT755Cell6.leafHi ⟨12, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1264 (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨14, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell6.leafLo ⟨14, by decide⟩ i) (CT755Cell6.leafHi ⟨14, by decide⟩ i)) (fun i => halfQ (CT755Cell6.leafLo ⟨14, by decide⟩ i) (CT755Cell6.leafHi ⟨14, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1267 (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨17, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell6.leafLo ⟨17, by decide⟩ i) (CT755Cell6.leafHi ⟨17, by decide⟩ i)) (fun i => halfQ (CT755Cell6.leafLo ⟨17, by decide⟩ i) (CT755Cell6.leafHi ⟨17, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1269 (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨19, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell6.leafLo ⟨19, by decide⟩ i) (CT755Cell6.leafHi ⟨19, by decide⟩ i)) (fun i => halfQ (CT755Cell6.leafLo ⟨19, by decide⟩ i) (CT755Cell6.leafHi ⟨19, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1272 (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨22, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell6.leafLo ⟨22, by decide⟩ i) (CT755Cell6.leafHi ⟨22, by decide⟩ i)) (fun i => halfQ (CT755Cell6.leafLo ⟨22, by decide⟩ i) (CT755Cell6.leafHi ⟨22, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1274 (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨24, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell6.leafLo ⟨24, by decide⟩ i) (CT755Cell6.leafHi ⟨24, by decide⟩ i)) (fun i => halfQ (CT755Cell6.leafLo ⟨24, by decide⟩ i) (CT755Cell6.leafHi ⟨24, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1279 (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨29, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell6.leafLo ⟨29, by decide⟩ i) (CT755Cell6.leafHi ⟨29, by decide⟩ i)) (fun i => halfQ (CT755Cell6.leafLo ⟨29, by decide⟩ i) (CT755Cell6.leafHi ⟨29, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1281 (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨31, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell6.leafLo ⟨31, by decide⟩ i) (CT755Cell6.leafHi ⟨31, by decide⟩ i)) (fun i => halfQ (CT755Cell6.leafLo ⟨31, by decide⟩ i) (CT755Cell6.leafHi ⟨31, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1284 (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨34, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell6.leafLo ⟨34, by decide⟩ i) (CT755Cell6.leafHi ⟨34, by decide⟩ i)) (fun i => halfQ (CT755Cell6.leafLo ⟨34, by decide⟩ i) (CT755Cell6.leafHi ⟨34, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1286 (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨36, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell6.leafLo ⟨36, by decide⟩ i) (CT755Cell6.leafHi ⟨36, by decide⟩ i)) (fun i => halfQ (CT755Cell6.leafLo ⟨36, by decide⟩ i) (CT755Cell6.leafHi ⟨36, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1289 (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨39, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell6.leafLo ⟨39, by decide⟩ i) (CT755Cell6.leafHi ⟨39, by decide⟩ i)) (fun i => halfQ (CT755Cell6.leafLo ⟨39, by decide⟩ i) (CT755Cell6.leafHi ⟨39, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1291 (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨41, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell6.leafLo ⟨41, by decide⟩ i) (CT755Cell6.leafHi ⟨41, by decide⟩ i)) (fun i => halfQ (CT755Cell6.leafLo ⟨41, by decide⟩ i) (CT755Cell6.leafHi ⟨41, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1294 (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨44, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell6.leafLo ⟨44, by decide⟩ i) (CT755Cell6.leafHi ⟨44, by decide⟩ i)) (fun i => halfQ (CT755Cell6.leafLo ⟨44, by decide⟩ i) (CT755Cell6.leafHi ⟨44, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1296 (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨46, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell6.leafLo ⟨46, by decide⟩ i) (CT755Cell6.leafHi ⟨46, by decide⟩ i)) (fun i => halfQ (CT755Cell6.leafLo ⟨46, by decide⟩ i) (CT755Cell6.leafHi ⟨46, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1305 (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨55, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell6.leafLo ⟨55, by decide⟩ i) (CT755Cell6.leafHi ⟨55, by decide⟩ i)) (fun i => halfQ (CT755Cell6.leafLo ⟨55, by decide⟩ i) (CT755Cell6.leafHi ⟨55, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1307 (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨57, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell6.leafLo ⟨57, by decide⟩ i) (CT755Cell6.leafHi ⟨57, by decide⟩ i)) (fun i => halfQ (CT755Cell6.leafLo ⟨57, by decide⟩ i) (CT755Cell6.leafHi ⟨57, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1310 (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨60, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell6.leafLo ⟨60, by decide⟩ i) (CT755Cell6.leafHi ⟨60, by decide⟩ i)) (fun i => halfQ (CT755Cell6.leafLo ⟨60, by decide⟩ i) (CT755Cell6.leafHi ⟨60, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1312 (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨62, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell6.leafLo ⟨62, by decide⟩ i) (CT755Cell6.leafHi ⟨62, by decide⟩ i)) (fun i => halfQ (CT755Cell6.leafLo ⟨62, by decide⟩ i) (CT755Cell6.leafHi ⟨62, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1315 (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨65, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell6.leafLo ⟨65, by decide⟩ i) (CT755Cell6.leafHi ⟨65, by decide⟩ i)) (fun i => halfQ (CT755Cell6.leafLo ⟨65, by decide⟩ i) (CT755Cell6.leafHi ⟨65, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1317 (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨67, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell6.leafLo ⟨67, by decide⟩ i) (CT755Cell6.leafHi ⟨67, by decide⟩ i)) (fun i => halfQ (CT755Cell6.leafLo ⟨67, by decide⟩ i) (CT755Cell6.leafHi ⟨67, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1320 (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨70, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell6.leafLo ⟨70, by decide⟩ i) (CT755Cell6.leafHi ⟨70, by decide⟩ i)) (fun i => halfQ (CT755Cell6.leafLo ⟨70, by decide⟩ i) (CT755Cell6.leafHi ⟨70, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1322 (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨72, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell6.leafLo ⟨72, by decide⟩ i) (CT755Cell6.leafHi ⟨72, by decide⟩ i)) (fun i => halfQ (CT755Cell6.leafLo ⟨72, by decide⟩ i) (CT755Cell6.leafHi ⟨72, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1327 (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨77, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell6.leafLo ⟨77, by decide⟩ i) (CT755Cell6.leafHi ⟨77, by decide⟩ i)) (fun i => halfQ (CT755Cell6.leafLo ⟨77, by decide⟩ i) (CT755Cell6.leafHi ⟨77, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1329 (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨79, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell6.leafLo ⟨79, by decide⟩ i) (CT755Cell6.leafHi ⟨79, by decide⟩ i)) (fun i => halfQ (CT755Cell6.leafLo ⟨79, by decide⟩ i) (CT755Cell6.leafHi ⟨79, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1332 (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨82, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell6.leafLo ⟨82, by decide⟩ i) (CT755Cell6.leafHi ⟨82, by decide⟩ i)) (fun i => halfQ (CT755Cell6.leafLo ⟨82, by decide⟩ i) (CT755Cell6.leafHi ⟨82, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1334 (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨84, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell6.leafLo ⟨84, by decide⟩ i) (CT755Cell6.leafHi ⟨84, by decide⟩ i)) (fun i => halfQ (CT755Cell6.leafLo ⟨84, by decide⟩ i) (CT755Cell6.leafHi ⟨84, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1337 (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨87, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell6.leafLo ⟨87, by decide⟩ i) (CT755Cell6.leafHi ⟨87, by decide⟩ i)) (fun i => halfQ (CT755Cell6.leafLo ⟨87, by decide⟩ i) (CT755Cell6.leafHi ⟨87, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1339 (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨89, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell6.leafLo ⟨89, by decide⟩ i) (CT755Cell6.leafHi ⟨89, by decide⟩ i)) (fun i => halfQ (CT755Cell6.leafLo ⟨89, by decide⟩ i) (CT755Cell6.leafHi ⟨89, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1342 (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨92, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell6.leafLo ⟨92, by decide⟩ i) (CT755Cell6.leafHi ⟨92, by decide⟩ i)) (fun i => halfQ (CT755Cell6.leafLo ⟨92, by decide⟩ i) (CT755Cell6.leafHi ⟨92, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1344 (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨94, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell6.leafLo ⟨94, by decide⟩ i) (CT755Cell6.leafHi ⟨94, by decide⟩ i)) (fun i => halfQ (CT755Cell6.leafLo ⟨94, by decide⟩ i) (CT755Cell6.leafHi ⟨94, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1354 (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨104, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell6.leafLo ⟨104, by decide⟩ i) (CT755Cell6.leafHi ⟨104, by decide⟩ i)) (fun i => halfQ (CT755Cell6.leafLo ⟨104, by decide⟩ i) (CT755Cell6.leafHi ⟨104, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1356 (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨106, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell6.leafLo ⟨106, by decide⟩ i) (CT755Cell6.leafHi ⟨106, by decide⟩ i)) (fun i => halfQ (CT755Cell6.leafLo ⟨106, by decide⟩ i) (CT755Cell6.leafHi ⟨106, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1363 (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨113, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell6.leafLo ⟨113, by decide⟩ i) (CT755Cell6.leafHi ⟨113, by decide⟩ i)) (fun i => halfQ (CT755Cell6.leafLo ⟨113, by decide⟩ i) (CT755Cell6.leafHi ⟨113, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1365 (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨115, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell6.leafLo ⟨115, by decide⟩ i) (CT755Cell6.leafHi ⟨115, by decide⟩ i)) (fun i => halfQ (CT755Cell6.leafLo ⟨115, by decide⟩ i) (CT755Cell6.leafHi ⟨115, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1375 (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨125, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell6.leafLo ⟨125, by decide⟩ i) (CT755Cell6.leafHi ⟨125, by decide⟩ i)) (fun i => halfQ (CT755Cell6.leafLo ⟨125, by decide⟩ i) (CT755Cell6.leafHi ⟨125, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1377 (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨127, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell6.leafLo ⟨127, by decide⟩ i) (CT755Cell6.leafHi ⟨127, by decide⟩ i)) (fun i => halfQ (CT755Cell6.leafLo ⟨127, by decide⟩ i) (CT755Cell6.leafHi ⟨127, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1380 (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨130, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell6.leafLo ⟨130, by decide⟩ i) (CT755Cell6.leafHi ⟨130, by decide⟩ i)) (fun i => halfQ (CT755Cell6.leafLo ⟨130, by decide⟩ i) (CT755Cell6.leafHi ⟨130, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1382 (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨132, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell6.leafLo ⟨132, by decide⟩ i) (CT755Cell6.leafHi ⟨132, by decide⟩ i)) (fun i => halfQ (CT755Cell6.leafLo ⟨132, by decide⟩ i) (CT755Cell6.leafHi ⟨132, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1385 (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨135, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell6.leafLo ⟨135, by decide⟩ i) (CT755Cell6.leafHi ⟨135, by decide⟩ i)) (fun i => halfQ (CT755Cell6.leafLo ⟨135, by decide⟩ i) (CT755Cell6.leafHi ⟨135, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1387 (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨137, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell6.leafLo ⟨137, by decide⟩ i) (CT755Cell6.leafHi ⟨137, by decide⟩ i)) (fun i => halfQ (CT755Cell6.leafLo ⟨137, by decide⟩ i) (CT755Cell6.leafHi ⟨137, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1390 (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨140, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell6.leafLo ⟨140, by decide⟩ i) (CT755Cell6.leafHi ⟨140, by decide⟩ i)) (fun i => halfQ (CT755Cell6.leafLo ⟨140, by decide⟩ i) (CT755Cell6.leafHi ⟨140, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1393 (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨143, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell6.leafLo ⟨143, by decide⟩ i) (CT755Cell6.leafHi ⟨143, by decide⟩ i)) (fun i => halfQ (CT755Cell6.leafLo ⟨143, by decide⟩ i) (CT755Cell6.leafHi ⟨143, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1398 (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨148, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell6.leafLo ⟨148, by decide⟩ i) (CT755Cell6.leafHi ⟨148, by decide⟩ i)) (fun i => halfQ (CT755Cell6.leafLo ⟨148, by decide⟩ i) (CT755Cell6.leafHi ⟨148, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1400 (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨150, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell6.leafLo ⟨150, by decide⟩ i) (CT755Cell6.leafHi ⟨150, by decide⟩ i)) (fun i => halfQ (CT755Cell6.leafLo ⟨150, by decide⟩ i) (CT755Cell6.leafHi ⟨150, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1403 (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨153, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell6.leafLo ⟨153, by decide⟩ i) (CT755Cell6.leafHi ⟨153, by decide⟩ i)) (fun i => halfQ (CT755Cell6.leafLo ⟨153, by decide⟩ i) (CT755Cell6.leafHi ⟨153, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1405 (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨155, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell6.leafLo ⟨155, by decide⟩ i) (CT755Cell6.leafHi ⟨155, by decide⟩ i)) (fun i => halfQ (CT755Cell6.leafLo ⟨155, by decide⟩ i) (CT755Cell6.leafHi ⟨155, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1408 (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨158, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell6.leafLo ⟨158, by decide⟩ i) (CT755Cell6.leafHi ⟨158, by decide⟩ i)) (fun i => halfQ (CT755Cell6.leafLo ⟨158, by decide⟩ i) (CT755Cell6.leafHi ⟨158, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1410 (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨160, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell6.leafLo ⟨160, by decide⟩ i) (CT755Cell6.leafHi ⟨160, by decide⟩ i)) (fun i => halfQ (CT755Cell6.leafLo ⟨160, by decide⟩ i) (CT755Cell6.leafHi ⟨160, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1413 (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨163, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell6.leafLo ⟨163, by decide⟩ i) (CT755Cell6.leafHi ⟨163, by decide⟩ i)) (fun i => halfQ (CT755Cell6.leafLo ⟨163, by decide⟩ i) (CT755Cell6.leafHi ⟨163, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_1415 (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨165, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell6.leafLo ⟨165, by decide⟩ i) (CT755Cell6.leafHi ⟨165, by decide⟩ i)) (fun i => halfQ (CT755Cell6.leafLo ⟨165, by decide⟩ i) (CT755Cell6.leafHi ⟨165, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- The cell leaves as one dispatch. -/
theorem all_leaves (j : Fin 167) : ∀ x : Fin 6 → ℝ,
    (CT755Cell6.leafB j).mem x → SB755.P x := by
  intro x hx
  fin_cases j
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B2.L1250.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B2.L1251.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B2.L1252.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B2.L1253.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B2.L1254.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B2.L1255.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B2.L1256.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1257 x hx) (P2LmainB16.L1257.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B2.L1258.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1259 x hx) (P2LmainB16.L1259.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B2.L1260.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B2.L1261.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1262 x hx) (P2LmainB16.L1262.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B2.L1263.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1264 x hx) (P2LmainB16.L1264.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B2.L1265.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B2.L1266.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1267 x hx) (P2LmainB16.L1267.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B2.L1268.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1269 x hx) (P2LmainB16.L1269.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B2.L1270.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B2.L1271.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1272 x hx) (P2LmainB16.L1272.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B2.L1273.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1274 x hx) (P2LmainB16.L1274.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B2.L1275.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B2.L1276.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B2.L1277.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B2.L1278.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1279 x hx) (P2LmainB16.L1279.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B2.L1280.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1281 x hx) (P2LmainB16.L1281.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B2.L1282.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B2.L1283.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1284 x hx) (P2LmainB16.L1284.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B2.L1285.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1286 x hx) (P2LmainB16.L1286.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B2.L1287.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B2.L1288.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1289 x hx) (P2LmainB16.L1289.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B2.L1290.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1291 x hx) (P2LmainB16.L1291.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B2.L1292.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B2.L1293.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1294 x hx) (P2LmainB16.L1294.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B2.L1295.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1296 x hx) (P2LmainB16.L1296.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B2.L1297.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B2.L1298.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B2.L1299.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B2.L1300.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B2.L1301.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1302.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1303.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1304.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1305 x hx) (P2LmainB17.L1305.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1306.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1307 x hx) (P2LmainB17.L1307.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1308.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1309.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1310 x hx) (P2LmainB17.L1310.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1311.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1312 x hx) (P2LmainB17.L1312.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1313.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1314.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1315 x hx) (P2LmainB17.L1315.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1316.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1317 x hx) (P2LmainB17.L1317.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1318.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1319.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1320 x hx) (P2LmainB17.L1320.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1321.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1322 x hx) (P2LmainB17.L1322.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1323.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1324.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1325.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1326.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1327 x hx) (P2LmainB17.L1327.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1328.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1329 x hx) (P2LmainB17.L1329.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1330.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1331.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1332 x hx) (P2LmainB17.L1332.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1333.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1334 x hx) (P2LmainB17.L1334.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1335.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1336.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1337 x hx) (P2LmainB17.L1337.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1338.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1339 x hx) (P2LmainB17.L1339.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1340.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1341.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1342 x hx) (P2LmainB17.L1342.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1343.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1344 x hx) (P2LmainB17.L1344.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1345.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1346.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1347.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1348.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1349.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1350.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_s45 (by have h := P2Ls45B0.L1351.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1352.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1353.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1354 x hx) (P2LmainB17.L1354.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1355.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1356 x hx) (P2LmainB17.L1356.target_pos x hx)
  · exact disj_s45 (by have h := P2Ls45B0.L1357.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1358.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1359.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_s45 (by have h := P2Ls45B0.L1360.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1361.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1362.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1363 x hx) (P2LmainB17.L1363.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1364.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1365 x hx) (P2LmainB17.L1365.target_pos x hx)
  · exact disj_s45 (by have h := P2Ls45B0.L1366.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1367.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1368.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1369.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1370.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1371.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1372.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1373.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1374.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1375 x hx) (P2LmainB17.L1375.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1376.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1377 x hx) (P2LmainB17.L1377.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1378.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1379.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1380 x hx) (P2LmainB17.L1380.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1381.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1382 x hx) (P2LmainB17.L1382.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1383.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1384.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1385 x hx) (P2LmainB17.L1385.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1386.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1387 x hx) (P2LmainB18.L1387.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1388.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1389.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1390 x hx) (P2LmainB18.L1390.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1391.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1392.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1393 x hx) (P2LmainB18.L1393.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1394.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1395.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1396.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1397.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1398 x hx) (P2LmainB18.L1398.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1399.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1400 x hx) (P2LmainB18.L1400.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1401.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1402.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1403 x hx) (P2LmainB18.L1403.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1404.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1405 x hx) (P2LmainB18.L1405.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1406.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1407.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1408 x hx) (P2LmainB18.L1408.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1409.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1410 x hx) (P2LmainB18.L1410.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1411.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1412.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1413 x hx) (P2LmainB18.L1413.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1414.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_1415 x hx) (P2LmainB18.L1415.target_pos x hx)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B3.L1416.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)

/-- **Cell cover**: the whole cell box satisfies the cover predicate. -/
theorem cell_cover (x : Fin 6 → ℝ) (hx : (SB755.cellBox 6).mem x) :
    SB755.P x :=
  CT755Cell6.coverTree_covers (fun j => all_leaves j) x hx

end

#print axioms cell_cover

end RT755Cell6
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
