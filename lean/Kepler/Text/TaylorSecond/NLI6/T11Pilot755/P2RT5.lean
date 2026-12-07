/-
P2RT5 — lane `t11-222-land-w1` (2026-12-06).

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

/-- Leaf 1061 (main, cell 5 pos 7): `deltaX > 0` on the leaf box. -/
theorem dxp_1061 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨7, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨7, by decide⟩ i)
      (CT755Cell5.leafHi ⟨7, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨7, by decide⟩ i)
      (CT755Cell5.leafHi ⟨7, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1062 (main, cell 5 pos 8): `deltaX > 0` on the leaf box. -/
theorem dxp_1062 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨8, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨8, by decide⟩ i)
      (CT755Cell5.leafHi ⟨8, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨8, by decide⟩ i)
      (CT755Cell5.leafHi ⟨8, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1063 (main, cell 5 pos 9): `deltaX > 0` on the leaf box. -/
theorem dxp_1063 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨9, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨9, by decide⟩ i)
      (CT755Cell5.leafHi ⟨9, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨9, by decide⟩ i)
      (CT755Cell5.leafHi ⟨9, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1064 (main, cell 5 pos 10): `deltaX > 0` on the leaf box. -/
theorem dxp_1064 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨10, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨10, by decide⟩ i)
      (CT755Cell5.leafHi ⟨10, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨10, by decide⟩ i)
      (CT755Cell5.leafHi ⟨10, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1065 (main, cell 5 pos 11): `deltaX > 0` on the leaf box. -/
theorem dxp_1065 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨11, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨11, by decide⟩ i)
      (CT755Cell5.leafHi ⟨11, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨11, by decide⟩ i)
      (CT755Cell5.leafHi ⟨11, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1068 (main, cell 5 pos 14): `deltaX > 0` on the leaf box. -/
theorem dxp_1068 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨14, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨14, by decide⟩ i)
      (CT755Cell5.leafHi ⟨14, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨14, by decide⟩ i)
      (CT755Cell5.leafHi ⟨14, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1069 (main, cell 5 pos 15): `deltaX > 0` on the leaf box. -/
theorem dxp_1069 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨15, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨15, by decide⟩ i)
      (CT755Cell5.leafHi ⟨15, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨15, by decide⟩ i)
      (CT755Cell5.leafHi ⟨15, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1070 (main, cell 5 pos 16): `deltaX > 0` on the leaf box. -/
theorem dxp_1070 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨16, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨16, by decide⟩ i)
      (CT755Cell5.leafHi ⟨16, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨16, by decide⟩ i)
      (CT755Cell5.leafHi ⟨16, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1071 (main, cell 5 pos 17): `deltaX > 0` on the leaf box. -/
theorem dxp_1071 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨17, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨17, by decide⟩ i)
      (CT755Cell5.leafHi ⟨17, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨17, by decide⟩ i)
      (CT755Cell5.leafHi ⟨17, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1072 (main, cell 5 pos 18): `deltaX > 0` on the leaf box. -/
theorem dxp_1072 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨18, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨18, by decide⟩ i)
      (CT755Cell5.leafHi ⟨18, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨18, by decide⟩ i)
      (CT755Cell5.leafHi ⟨18, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1075 (main, cell 5 pos 21): `deltaX > 0` on the leaf box. -/
theorem dxp_1075 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨21, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨21, by decide⟩ i)
      (CT755Cell5.leafHi ⟨21, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨21, by decide⟩ i)
      (CT755Cell5.leafHi ⟨21, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1078 (main, cell 5 pos 24): `deltaX > 0` on the leaf box. -/
theorem dxp_1078 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨24, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨24, by decide⟩ i)
      (CT755Cell5.leafHi ⟨24, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨24, by decide⟩ i)
      (CT755Cell5.leafHi ⟨24, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1080 (main, cell 5 pos 26): `deltaX > 0` on the leaf box. -/
theorem dxp_1080 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨26, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨26, by decide⟩ i)
      (CT755Cell5.leafHi ⟨26, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨26, by decide⟩ i)
      (CT755Cell5.leafHi ⟨26, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1082 (main, cell 5 pos 28): `deltaX > 0` on the leaf box. -/
theorem dxp_1082 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨28, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨28, by decide⟩ i)
      (CT755Cell5.leafHi ⟨28, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨28, by decide⟩ i)
      (CT755Cell5.leafHi ⟨28, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1083 (main, cell 5 pos 29): `deltaX > 0` on the leaf box. -/
theorem dxp_1083 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨29, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨29, by decide⟩ i)
      (CT755Cell5.leafHi ⟨29, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨29, by decide⟩ i)
      (CT755Cell5.leafHi ⟨29, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1084 (main, cell 5 pos 30): `deltaX > 0` on the leaf box. -/
theorem dxp_1084 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨30, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨30, by decide⟩ i)
      (CT755Cell5.leafHi ⟨30, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨30, by decide⟩ i)
      (CT755Cell5.leafHi ⟨30, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1086 (main, cell 5 pos 32): `deltaX > 0` on the leaf box. -/
theorem dxp_1086 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨32, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨32, by decide⟩ i)
      (CT755Cell5.leafHi ⟨32, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨32, by decide⟩ i)
      (CT755Cell5.leafHi ⟨32, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1089 (main, cell 5 pos 35): `deltaX > 0` on the leaf box. -/
theorem dxp_1089 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨35, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨35, by decide⟩ i)
      (CT755Cell5.leafHi ⟨35, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨35, by decide⟩ i)
      (CT755Cell5.leafHi ⟨35, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1092 (main, cell 5 pos 38): `deltaX > 0` on the leaf box. -/
theorem dxp_1092 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨38, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨38, by decide⟩ i)
      (CT755Cell5.leafHi ⟨38, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨38, by decide⟩ i)
      (CT755Cell5.leafHi ⟨38, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1094 (main, cell 5 pos 40): `deltaX > 0` on the leaf box. -/
theorem dxp_1094 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨40, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨40, by decide⟩ i)
      (CT755Cell5.leafHi ⟨40, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨40, by decide⟩ i)
      (CT755Cell5.leafHi ⟨40, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1096 (main, cell 5 pos 42): `deltaX > 0` on the leaf box. -/
theorem dxp_1096 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨42, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨42, by decide⟩ i)
      (CT755Cell5.leafHi ⟨42, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨42, by decide⟩ i)
      (CT755Cell5.leafHi ⟨42, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1097 (main, cell 5 pos 43): `deltaX > 0` on the leaf box. -/
theorem dxp_1097 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨43, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨43, by decide⟩ i)
      (CT755Cell5.leafHi ⟨43, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨43, by decide⟩ i)
      (CT755Cell5.leafHi ⟨43, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1098 (main, cell 5 pos 44): `deltaX > 0` on the leaf box. -/
theorem dxp_1098 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨44, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨44, by decide⟩ i)
      (CT755Cell5.leafHi ⟨44, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨44, by decide⟩ i)
      (CT755Cell5.leafHi ⟨44, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1099 (main, cell 5 pos 45): `deltaX > 0` on the leaf box. -/
theorem dxp_1099 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨45, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨45, by decide⟩ i)
      (CT755Cell5.leafHi ⟨45, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨45, by decide⟩ i)
      (CT755Cell5.leafHi ⟨45, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1100 (main, cell 5 pos 46): `deltaX > 0` on the leaf box. -/
theorem dxp_1100 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨46, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨46, by decide⟩ i)
      (CT755Cell5.leafHi ⟨46, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨46, by decide⟩ i)
      (CT755Cell5.leafHi ⟨46, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1101 (main, cell 5 pos 47): `deltaX > 0` on the leaf box. -/
theorem dxp_1101 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨47, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨47, by decide⟩ i)
      (CT755Cell5.leafHi ⟨47, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨47, by decide⟩ i)
      (CT755Cell5.leafHi ⟨47, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1103 (main, cell 5 pos 49): `deltaX > 0` on the leaf box. -/
theorem dxp_1103 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨49, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨49, by decide⟩ i)
      (CT755Cell5.leafHi ⟨49, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨49, by decide⟩ i)
      (CT755Cell5.leafHi ⟨49, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1105 (main, cell 5 pos 51): `deltaX > 0` on the leaf box. -/
theorem dxp_1105 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨51, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨51, by decide⟩ i)
      (CT755Cell5.leafHi ⟨51, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨51, by decide⟩ i)
      (CT755Cell5.leafHi ⟨51, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1106 (main, cell 5 pos 52): `deltaX > 0` on the leaf box. -/
theorem dxp_1106 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨52, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨52, by decide⟩ i)
      (CT755Cell5.leafHi ⟨52, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨52, by decide⟩ i)
      (CT755Cell5.leafHi ⟨52, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1107 (main, cell 5 pos 53): `deltaX > 0` on the leaf box. -/
theorem dxp_1107 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨53, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨53, by decide⟩ i)
      (CT755Cell5.leafHi ⟨53, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨53, by decide⟩ i)
      (CT755Cell5.leafHi ⟨53, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1108 (main, cell 5 pos 54): `deltaX > 0` on the leaf box. -/
theorem dxp_1108 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨54, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨54, by decide⟩ i)
      (CT755Cell5.leafHi ⟨54, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨54, by decide⟩ i)
      (CT755Cell5.leafHi ⟨54, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1109 (main, cell 5 pos 55): `deltaX > 0` on the leaf box. -/
theorem dxp_1109 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨55, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨55, by decide⟩ i)
      (CT755Cell5.leafHi ⟨55, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨55, by decide⟩ i)
      (CT755Cell5.leafHi ⟨55, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1111 (main, cell 5 pos 57): `deltaX > 0` on the leaf box. -/
theorem dxp_1111 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨57, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨57, by decide⟩ i)
      (CT755Cell5.leafHi ⟨57, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨57, by decide⟩ i)
      (CT755Cell5.leafHi ⟨57, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1112 (main, cell 5 pos 58): `deltaX > 0` on the leaf box. -/
theorem dxp_1112 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨58, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨58, by decide⟩ i)
      (CT755Cell5.leafHi ⟨58, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨58, by decide⟩ i)
      (CT755Cell5.leafHi ⟨58, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1113 (main, cell 5 pos 59): `deltaX > 0` on the leaf box. -/
theorem dxp_1113 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨59, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨59, by decide⟩ i)
      (CT755Cell5.leafHi ⟨59, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨59, by decide⟩ i)
      (CT755Cell5.leafHi ⟨59, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1114 (main, cell 5 pos 60): `deltaX > 0` on the leaf box. -/
theorem dxp_1114 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨60, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨60, by decide⟩ i)
      (CT755Cell5.leafHi ⟨60, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨60, by decide⟩ i)
      (CT755Cell5.leafHi ⟨60, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1115 (main, cell 5 pos 61): `deltaX > 0` on the leaf box. -/
theorem dxp_1115 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨61, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨61, by decide⟩ i)
      (CT755Cell5.leafHi ⟨61, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨61, by decide⟩ i)
      (CT755Cell5.leafHi ⟨61, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1117 (main, cell 5 pos 63): `deltaX > 0` on the leaf box. -/
theorem dxp_1117 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨63, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨63, by decide⟩ i)
      (CT755Cell5.leafHi ⟨63, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨63, by decide⟩ i)
      (CT755Cell5.leafHi ⟨63, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1119 (main, cell 5 pos 65): `deltaX > 0` on the leaf box. -/
theorem dxp_1119 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨65, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨65, by decide⟩ i)
      (CT755Cell5.leafHi ⟨65, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨65, by decide⟩ i)
      (CT755Cell5.leafHi ⟨65, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1120 (main, cell 5 pos 66): `deltaX > 0` on the leaf box. -/
theorem dxp_1120 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨66, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨66, by decide⟩ i)
      (CT755Cell5.leafHi ⟨66, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨66, by decide⟩ i)
      (CT755Cell5.leafHi ⟨66, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1121 (main, cell 5 pos 67): `deltaX > 0` on the leaf box. -/
theorem dxp_1121 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨67, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨67, by decide⟩ i)
      (CT755Cell5.leafHi ⟨67, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨67, by decide⟩ i)
      (CT755Cell5.leafHi ⟨67, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1122 (main, cell 5 pos 68): `deltaX > 0` on the leaf box. -/
theorem dxp_1122 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨68, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨68, by decide⟩ i)
      (CT755Cell5.leafHi ⟨68, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨68, by decide⟩ i)
      (CT755Cell5.leafHi ⟨68, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1123 (main, cell 5 pos 69): `deltaX > 0` on the leaf box. -/
theorem dxp_1123 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨69, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨69, by decide⟩ i)
      (CT755Cell5.leafHi ⟨69, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨69, by decide⟩ i)
      (CT755Cell5.leafHi ⟨69, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1125 (main, cell 5 pos 71): `deltaX > 0` on the leaf box. -/
theorem dxp_1125 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨71, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨71, by decide⟩ i)
      (CT755Cell5.leafHi ⟨71, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨71, by decide⟩ i)
      (CT755Cell5.leafHi ⟨71, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1127 (main, cell 5 pos 73): `deltaX > 0` on the leaf box. -/
theorem dxp_1127 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨73, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨73, by decide⟩ i)
      (CT755Cell5.leafHi ⟨73, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨73, by decide⟩ i)
      (CT755Cell5.leafHi ⟨73, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1128 (main, cell 5 pos 74): `deltaX > 0` on the leaf box. -/
theorem dxp_1128 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨74, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨74, by decide⟩ i)
      (CT755Cell5.leafHi ⟨74, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨74, by decide⟩ i)
      (CT755Cell5.leafHi ⟨74, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1129 (main, cell 5 pos 75): `deltaX > 0` on the leaf box. -/
theorem dxp_1129 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨75, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨75, by decide⟩ i)
      (CT755Cell5.leafHi ⟨75, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨75, by decide⟩ i)
      (CT755Cell5.leafHi ⟨75, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1130 (main, cell 5 pos 76): `deltaX > 0` on the leaf box. -/
theorem dxp_1130 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨76, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨76, by decide⟩ i)
      (CT755Cell5.leafHi ⟨76, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨76, by decide⟩ i)
      (CT755Cell5.leafHi ⟨76, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1131 (main, cell 5 pos 77): `deltaX > 0` on the leaf box. -/
theorem dxp_1131 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨77, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨77, by decide⟩ i)
      (CT755Cell5.leafHi ⟨77, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨77, by decide⟩ i)
      (CT755Cell5.leafHi ⟨77, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1132 (main, cell 5 pos 78): `deltaX > 0` on the leaf box. -/
theorem dxp_1132 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨78, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨78, by decide⟩ i)
      (CT755Cell5.leafHi ⟨78, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨78, by decide⟩ i)
      (CT755Cell5.leafHi ⟨78, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1133 (main, cell 5 pos 79): `deltaX > 0` on the leaf box. -/
theorem dxp_1133 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨79, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨79, by decide⟩ i)
      (CT755Cell5.leafHi ⟨79, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨79, by decide⟩ i)
      (CT755Cell5.leafHi ⟨79, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1134 (main, cell 5 pos 80): `deltaX > 0` on the leaf box. -/
theorem dxp_1134 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨80, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨80, by decide⟩ i)
      (CT755Cell5.leafHi ⟨80, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨80, by decide⟩ i)
      (CT755Cell5.leafHi ⟨80, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1135 (main, cell 5 pos 81): `deltaX > 0` on the leaf box. -/
theorem dxp_1135 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨81, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨81, by decide⟩ i)
      (CT755Cell5.leafHi ⟨81, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨81, by decide⟩ i)
      (CT755Cell5.leafHi ⟨81, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1136 (main, cell 5 pos 82): `deltaX > 0` on the leaf box. -/
theorem dxp_1136 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨82, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨82, by decide⟩ i)
      (CT755Cell5.leafHi ⟨82, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨82, by decide⟩ i)
      (CT755Cell5.leafHi ⟨82, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1137 (main, cell 5 pos 83): `deltaX > 0` on the leaf box. -/
theorem dxp_1137 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨83, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨83, by decide⟩ i)
      (CT755Cell5.leafHi ⟨83, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨83, by decide⟩ i)
      (CT755Cell5.leafHi ⟨83, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1138 (main, cell 5 pos 84): `deltaX > 0` on the leaf box. -/
theorem dxp_1138 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨84, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨84, by decide⟩ i)
      (CT755Cell5.leafHi ⟨84, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨84, by decide⟩ i)
      (CT755Cell5.leafHi ⟨84, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1139 (main, cell 5 pos 85): `deltaX > 0` on the leaf box. -/
theorem dxp_1139 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨85, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨85, by decide⟩ i)
      (CT755Cell5.leafHi ⟨85, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨85, by decide⟩ i)
      (CT755Cell5.leafHi ⟨85, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1147 (main, cell 5 pos 93): `deltaX > 0` on the leaf box. -/
theorem dxp_1147 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨93, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨93, by decide⟩ i)
      (CT755Cell5.leafHi ⟨93, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨93, by decide⟩ i)
      (CT755Cell5.leafHi ⟨93, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1148 (main, cell 5 pos 94): `deltaX > 0` on the leaf box. -/
theorem dxp_1148 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨94, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨94, by decide⟩ i)
      (CT755Cell5.leafHi ⟨94, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨94, by decide⟩ i)
      (CT755Cell5.leafHi ⟨94, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1149 (main, cell 5 pos 95): `deltaX > 0` on the leaf box. -/
theorem dxp_1149 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨95, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨95, by decide⟩ i)
      (CT755Cell5.leafHi ⟨95, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨95, by decide⟩ i)
      (CT755Cell5.leafHi ⟨95, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1150 (main, cell 5 pos 96): `deltaX > 0` on the leaf box. -/
theorem dxp_1150 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨96, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨96, by decide⟩ i)
      (CT755Cell5.leafHi ⟨96, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨96, by decide⟩ i)
      (CT755Cell5.leafHi ⟨96, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1151 (main, cell 5 pos 97): `deltaX > 0` on the leaf box. -/
theorem dxp_1151 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨97, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨97, by decide⟩ i)
      (CT755Cell5.leafHi ⟨97, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨97, by decide⟩ i)
      (CT755Cell5.leafHi ⟨97, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1154 (main, cell 5 pos 100): `deltaX > 0` on the leaf box. -/
theorem dxp_1154 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨100, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨100, by decide⟩ i)
      (CT755Cell5.leafHi ⟨100, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨100, by decide⟩ i)
      (CT755Cell5.leafHi ⟨100, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1155 (main, cell 5 pos 101): `deltaX > 0` on the leaf box. -/
theorem dxp_1155 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨101, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨101, by decide⟩ i)
      (CT755Cell5.leafHi ⟨101, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨101, by decide⟩ i)
      (CT755Cell5.leafHi ⟨101, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1157 (main, cell 5 pos 103): `deltaX > 0` on the leaf box. -/
theorem dxp_1157 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨103, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨103, by decide⟩ i)
      (CT755Cell5.leafHi ⟨103, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨103, by decide⟩ i)
      (CT755Cell5.leafHi ⟨103, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1158 (main, cell 5 pos 104): `deltaX > 0` on the leaf box. -/
theorem dxp_1158 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨104, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨104, by decide⟩ i)
      (CT755Cell5.leafHi ⟨104, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨104, by decide⟩ i)
      (CT755Cell5.leafHi ⟨104, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1159 (main, cell 5 pos 105): `deltaX > 0` on the leaf box. -/
theorem dxp_1159 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨105, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨105, by decide⟩ i)
      (CT755Cell5.leafHi ⟨105, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨105, by decide⟩ i)
      (CT755Cell5.leafHi ⟨105, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1162 (main, cell 5 pos 108): `deltaX > 0` on the leaf box. -/
theorem dxp_1162 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨108, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨108, by decide⟩ i)
      (CT755Cell5.leafHi ⟨108, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨108, by decide⟩ i)
      (CT755Cell5.leafHi ⟨108, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1163 (main, cell 5 pos 109): `deltaX > 0` on the leaf box. -/
theorem dxp_1163 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨109, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨109, by decide⟩ i)
      (CT755Cell5.leafHi ⟨109, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨109, by decide⟩ i)
      (CT755Cell5.leafHi ⟨109, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1164 (main, cell 5 pos 110): `deltaX > 0` on the leaf box. -/
theorem dxp_1164 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨110, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨110, by decide⟩ i)
      (CT755Cell5.leafHi ⟨110, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨110, by decide⟩ i)
      (CT755Cell5.leafHi ⟨110, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1168 (main, cell 5 pos 114): `deltaX > 0` on the leaf box. -/
theorem dxp_1168 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨114, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨114, by decide⟩ i)
      (CT755Cell5.leafHi ⟨114, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨114, by decide⟩ i)
      (CT755Cell5.leafHi ⟨114, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1172 (main, cell 5 pos 118): `deltaX > 0` on the leaf box. -/
theorem dxp_1172 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨118, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨118, by decide⟩ i)
      (CT755Cell5.leafHi ⟨118, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨118, by decide⟩ i)
      (CT755Cell5.leafHi ⟨118, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1174 (main, cell 5 pos 120): `deltaX > 0` on the leaf box. -/
theorem dxp_1174 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨120, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨120, by decide⟩ i)
      (CT755Cell5.leafHi ⟨120, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨120, by decide⟩ i)
      (CT755Cell5.leafHi ⟨120, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1176 (main, cell 5 pos 122): `deltaX > 0` on the leaf box. -/
theorem dxp_1176 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨122, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨122, by decide⟩ i)
      (CT755Cell5.leafHi ⟨122, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨122, by decide⟩ i)
      (CT755Cell5.leafHi ⟨122, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1178 (main, cell 5 pos 124): `deltaX > 0` on the leaf box. -/
theorem dxp_1178 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨124, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨124, by decide⟩ i)
      (CT755Cell5.leafHi ⟨124, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨124, by decide⟩ i)
      (CT755Cell5.leafHi ⟨124, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1179 (main, cell 5 pos 125): `deltaX > 0` on the leaf box. -/
theorem dxp_1179 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨125, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨125, by decide⟩ i)
      (CT755Cell5.leafHi ⟨125, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨125, by decide⟩ i)
      (CT755Cell5.leafHi ⟨125, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1181 (main, cell 5 pos 127): `deltaX > 0` on the leaf box. -/
theorem dxp_1181 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨127, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨127, by decide⟩ i)
      (CT755Cell5.leafHi ⟨127, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨127, by decide⟩ i)
      (CT755Cell5.leafHi ⟨127, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1183 (main, cell 5 pos 129): `deltaX > 0` on the leaf box. -/
theorem dxp_1183 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨129, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨129, by decide⟩ i)
      (CT755Cell5.leafHi ⟨129, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨129, by decide⟩ i)
      (CT755Cell5.leafHi ⟨129, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1186 (main, cell 5 pos 132): `deltaX > 0` on the leaf box. -/
theorem dxp_1186 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨132, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨132, by decide⟩ i)
      (CT755Cell5.leafHi ⟨132, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨132, by decide⟩ i)
      (CT755Cell5.leafHi ⟨132, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1187 (main, cell 5 pos 133): `deltaX > 0` on the leaf box. -/
theorem dxp_1187 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨133, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨133, by decide⟩ i)
      (CT755Cell5.leafHi ⟨133, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨133, by decide⟩ i)
      (CT755Cell5.leafHi ⟨133, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1188 (main, cell 5 pos 134): `deltaX > 0` on the leaf box. -/
theorem dxp_1188 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨134, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨134, by decide⟩ i)
      (CT755Cell5.leafHi ⟨134, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨134, by decide⟩ i)
      (CT755Cell5.leafHi ⟨134, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1189 (main, cell 5 pos 135): `deltaX > 0` on the leaf box. -/
theorem dxp_1189 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨135, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨135, by decide⟩ i)
      (CT755Cell5.leafHi ⟨135, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨135, by decide⟩ i)
      (CT755Cell5.leafHi ⟨135, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1193 (main, cell 5 pos 139): `deltaX > 0` on the leaf box. -/
theorem dxp_1193 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨139, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨139, by decide⟩ i)
      (CT755Cell5.leafHi ⟨139, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨139, by decide⟩ i)
      (CT755Cell5.leafHi ⟨139, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1196 (main, cell 5 pos 142): `deltaX > 0` on the leaf box. -/
theorem dxp_1196 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨142, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨142, by decide⟩ i)
      (CT755Cell5.leafHi ⟨142, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨142, by decide⟩ i)
      (CT755Cell5.leafHi ⟨142, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1199 (main, cell 5 pos 145): `deltaX > 0` on the leaf box. -/
theorem dxp_1199 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨145, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨145, by decide⟩ i)
      (CT755Cell5.leafHi ⟨145, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨145, by decide⟩ i)
      (CT755Cell5.leafHi ⟨145, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1202 (main, cell 5 pos 148): `deltaX > 0` on the leaf box. -/
theorem dxp_1202 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨148, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨148, by decide⟩ i)
      (CT755Cell5.leafHi ⟨148, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨148, by decide⟩ i)
      (CT755Cell5.leafHi ⟨148, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1203 (main, cell 5 pos 149): `deltaX > 0` on the leaf box. -/
theorem dxp_1203 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨149, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨149, by decide⟩ i)
      (CT755Cell5.leafHi ⟨149, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨149, by decide⟩ i)
      (CT755Cell5.leafHi ⟨149, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1204 (main, cell 5 pos 150): `deltaX > 0` on the leaf box. -/
theorem dxp_1204 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨150, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨150, by decide⟩ i)
      (CT755Cell5.leafHi ⟨150, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨150, by decide⟩ i)
      (CT755Cell5.leafHi ⟨150, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1206 (main, cell 5 pos 152): `deltaX > 0` on the leaf box. -/
theorem dxp_1206 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨152, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨152, by decide⟩ i)
      (CT755Cell5.leafHi ⟨152, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨152, by decide⟩ i)
      (CT755Cell5.leafHi ⟨152, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1207 (main, cell 5 pos 153): `deltaX > 0` on the leaf box. -/
theorem dxp_1207 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨153, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨153, by decide⟩ i)
      (CT755Cell5.leafHi ⟨153, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨153, by decide⟩ i)
      (CT755Cell5.leafHi ⟨153, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1208 (main, cell 5 pos 154): `deltaX > 0` on the leaf box. -/
theorem dxp_1208 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨154, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨154, by decide⟩ i)
      (CT755Cell5.leafHi ⟨154, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨154, by decide⟩ i)
      (CT755Cell5.leafHi ⟨154, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1209 (main, cell 5 pos 155): `deltaX > 0` on the leaf box. -/
theorem dxp_1209 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨155, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨155, by decide⟩ i)
      (CT755Cell5.leafHi ⟨155, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨155, by decide⟩ i)
      (CT755Cell5.leafHi ⟨155, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1210 (main, cell 5 pos 156): `deltaX > 0` on the leaf box. -/
theorem dxp_1210 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨156, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨156, by decide⟩ i)
      (CT755Cell5.leafHi ⟨156, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨156, by decide⟩ i)
      (CT755Cell5.leafHi ⟨156, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1211 (main, cell 5 pos 157): `deltaX > 0` on the leaf box. -/
theorem dxp_1211 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨157, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨157, by decide⟩ i)
      (CT755Cell5.leafHi ⟨157, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨157, by decide⟩ i)
      (CT755Cell5.leafHi ⟨157, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1213 (main, cell 5 pos 159): `deltaX > 0` on the leaf box. -/
theorem dxp_1213 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨159, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨159, by decide⟩ i)
      (CT755Cell5.leafHi ⟨159, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨159, by decide⟩ i)
      (CT755Cell5.leafHi ⟨159, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1214 (main, cell 5 pos 160): `deltaX > 0` on the leaf box. -/
theorem dxp_1214 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨160, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨160, by decide⟩ i)
      (CT755Cell5.leafHi ⟨160, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨160, by decide⟩ i)
      (CT755Cell5.leafHi ⟨160, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1215 (main, cell 5 pos 161): `deltaX > 0` on the leaf box. -/
theorem dxp_1215 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨161, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨161, by decide⟩ i)
      (CT755Cell5.leafHi ⟨161, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨161, by decide⟩ i)
      (CT755Cell5.leafHi ⟨161, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1216 (main, cell 5 pos 162): `deltaX > 0` on the leaf box. -/
theorem dxp_1216 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨162, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨162, by decide⟩ i)
      (CT755Cell5.leafHi ⟨162, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨162, by decide⟩ i)
      (CT755Cell5.leafHi ⟨162, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1217 (main, cell 5 pos 163): `deltaX > 0` on the leaf box. -/
theorem dxp_1217 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨163, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨163, by decide⟩ i)
      (CT755Cell5.leafHi ⟨163, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨163, by decide⟩ i)
      (CT755Cell5.leafHi ⟨163, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1218 (main, cell 5 pos 164): `deltaX > 0` on the leaf box. -/
theorem dxp_1218 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨164, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨164, by decide⟩ i)
      (CT755Cell5.leafHi ⟨164, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨164, by decide⟩ i)
      (CT755Cell5.leafHi ⟨164, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1219 (main, cell 5 pos 165): `deltaX > 0` on the leaf box. -/
theorem dxp_1219 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨165, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨165, by decide⟩ i)
      (CT755Cell5.leafHi ⟨165, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨165, by decide⟩ i)
      (CT755Cell5.leafHi ⟨165, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1220 (main, cell 5 pos 166): `deltaX > 0` on the leaf box. -/
theorem dxp_1220 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨166, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨166, by decide⟩ i)
      (CT755Cell5.leafHi ⟨166, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨166, by decide⟩ i)
      (CT755Cell5.leafHi ⟨166, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1221 (main, cell 5 pos 167): `deltaX > 0` on the leaf box. -/
theorem dxp_1221 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨167, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨167, by decide⟩ i)
      (CT755Cell5.leafHi ⟨167, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨167, by decide⟩ i)
      (CT755Cell5.leafHi ⟨167, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1223 (main, cell 5 pos 169): `deltaX > 0` on the leaf box. -/
theorem dxp_1223 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨169, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨169, by decide⟩ i)
      (CT755Cell5.leafHi ⟨169, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨169, by decide⟩ i)
      (CT755Cell5.leafHi ⟨169, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1225 (main, cell 5 pos 171): `deltaX > 0` on the leaf box. -/
theorem dxp_1225 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨171, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨171, by decide⟩ i)
      (CT755Cell5.leafHi ⟨171, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨171, by decide⟩ i)
      (CT755Cell5.leafHi ⟨171, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1226 (main, cell 5 pos 172): `deltaX > 0` on the leaf box. -/
theorem dxp_1226 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨172, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨172, by decide⟩ i)
      (CT755Cell5.leafHi ⟨172, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨172, by decide⟩ i)
      (CT755Cell5.leafHi ⟨172, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1227 (main, cell 5 pos 173): `deltaX > 0` on the leaf box. -/
theorem dxp_1227 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨173, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨173, by decide⟩ i)
      (CT755Cell5.leafHi ⟨173, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨173, by decide⟩ i)
      (CT755Cell5.leafHi ⟨173, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1228 (main, cell 5 pos 174): `deltaX > 0` on the leaf box. -/
theorem dxp_1228 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨174, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨174, by decide⟩ i)
      (CT755Cell5.leafHi ⟨174, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨174, by decide⟩ i)
      (CT755Cell5.leafHi ⟨174, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1229 (main, cell 5 pos 175): `deltaX > 0` on the leaf box. -/
theorem dxp_1229 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨175, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨175, by decide⟩ i)
      (CT755Cell5.leafHi ⟨175, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨175, by decide⟩ i)
      (CT755Cell5.leafHi ⟨175, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1231 (main, cell 5 pos 177): `deltaX > 0` on the leaf box. -/
theorem dxp_1231 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨177, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨177, by decide⟩ i)
      (CT755Cell5.leafHi ⟨177, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨177, by decide⟩ i)
      (CT755Cell5.leafHi ⟨177, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1234 (main, cell 5 pos 180): `deltaX > 0` on the leaf box. -/
theorem dxp_1234 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨180, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨180, by decide⟩ i)
      (CT755Cell5.leafHi ⟨180, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨180, by decide⟩ i)
      (CT755Cell5.leafHi ⟨180, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1235 (main, cell 5 pos 181): `deltaX > 0` on the leaf box. -/
theorem dxp_1235 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨181, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨181, by decide⟩ i)
      (CT755Cell5.leafHi ⟨181, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨181, by decide⟩ i)
      (CT755Cell5.leafHi ⟨181, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1237 (main, cell 5 pos 183): `deltaX > 0` on the leaf box. -/
theorem dxp_1237 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨183, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨183, by decide⟩ i)
      (CT755Cell5.leafHi ⟨183, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨183, by decide⟩ i)
      (CT755Cell5.leafHi ⟨183, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1238 (main, cell 5 pos 184): `deltaX > 0` on the leaf box. -/
theorem dxp_1238 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨184, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨184, by decide⟩ i)
      (CT755Cell5.leafHi ⟨184, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨184, by decide⟩ i)
      (CT755Cell5.leafHi ⟨184, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1239 (main, cell 5 pos 185): `deltaX > 0` on the leaf box. -/
theorem dxp_1239 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨185, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨185, by decide⟩ i)
      (CT755Cell5.leafHi ⟨185, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨185, by decide⟩ i)
      (CT755Cell5.leafHi ⟨185, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1240 (main, cell 5 pos 186): `deltaX > 0` on the leaf box. -/
theorem dxp_1240 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨186, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨186, by decide⟩ i)
      (CT755Cell5.leafHi ⟨186, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨186, by decide⟩ i)
      (CT755Cell5.leafHi ⟨186, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1241 (main, cell 5 pos 187): `deltaX > 0` on the leaf box. -/
theorem dxp_1241 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨187, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨187, by decide⟩ i)
      (CT755Cell5.leafHi ⟨187, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨187, by decide⟩ i)
      (CT755Cell5.leafHi ⟨187, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1242 (main, cell 5 pos 188): `deltaX > 0` on the leaf box. -/
theorem dxp_1242 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨188, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨188, by decide⟩ i)
      (CT755Cell5.leafHi ⟨188, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨188, by decide⟩ i)
      (CT755Cell5.leafHi ⟨188, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1243 (main, cell 5 pos 189): `deltaX > 0` on the leaf box. -/
theorem dxp_1243 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨189, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨189, by decide⟩ i)
      (CT755Cell5.leafHi ⟨189, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨189, by decide⟩ i)
      (CT755Cell5.leafHi ⟨189, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1244 (main, cell 5 pos 190): `deltaX > 0` on the leaf box. -/
theorem dxp_1244 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨190, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨190, by decide⟩ i)
      (CT755Cell5.leafHi ⟨190, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨190, by decide⟩ i)
      (CT755Cell5.leafHi ⟨190, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1245 (main, cell 5 pos 191): `deltaX > 0` on the leaf box. -/
theorem dxp_1245 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨191, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨191, by decide⟩ i)
      (CT755Cell5.leafHi ⟨191, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨191, by decide⟩ i)
      (CT755Cell5.leafHi ⟨191, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1246 (main, cell 5 pos 192): `deltaX > 0` on the leaf box. -/
theorem dxp_1246 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨192, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨192, by decide⟩ i)
      (CT755Cell5.leafHi ⟨192, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨192, by decide⟩ i)
      (CT755Cell5.leafHi ⟨192, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1247 (main, cell 5 pos 193): `deltaX > 0` on the leaf box. -/
theorem dxp_1247 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨193, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨193, by decide⟩ i)
      (CT755Cell5.leafHi ⟨193, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨193, by decide⟩ i)
      (CT755Cell5.leafHi ⟨193, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1248 (main, cell 5 pos 194): `deltaX > 0` on the leaf box. -/
theorem dxp_1248 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨194, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨194, by decide⟩ i)
      (CT755Cell5.leafHi ⟨194, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨194, by decide⟩ i)
      (CT755Cell5.leafHi ⟨194, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1249 (main, cell 5 pos 195): `deltaX > 0` on the leaf box. -/
theorem dxp_1249 (x : Fin 6 → ℝ)
    (hx : (CT755Cell5.leafB ⟨195, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell5.leafLo ⟨195, by decide⟩ i)
      (CT755Cell5.leafHi ⟨195, by decide⟩ i))
    (fun i => halfQ (CT755Cell5.leafLo ⟨195, by decide⟩ i)
      (CT755Cell5.leafHi ⟨195, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- The cell leaves as one dispatch. -/
theorem all_leaves (j : Fin 196) : ∀ x : Fin 6 → ℝ,
    (CT755Cell5.leafB j).mem x → SB755.P x := by
  intro x hx
  fin_cases j
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨0, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨0, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L1054.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨1, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨1, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B2.L1055.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨2, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨2, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B2.L1056.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨3, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨3, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B2.L1057.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨4, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨4, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B2.L1058.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨5, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨5, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L1059.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨6, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨6, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B2.L1060.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨7, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨7, by decide⟩ i)
        (hx i).1)
      (dxp_1061 x hx)
      (P2LmainB11.L1061.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨8, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨8, by decide⟩ i)
        (hx i).1)
      (dxp_1062 x hx)
      (P2LmainB11.L1062.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨9, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨9, by decide⟩ i)
        (hx i).1)
      (dxp_1063 x hx)
      (P2LmainB11.L1063.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨10, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨10, by decide⟩ i)
        (hx i).1)
      (dxp_1064 x hx)
      (P2LmainB11.L1064.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨11, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨11, by decide⟩ i)
        (hx i).1)
      (dxp_1065 x hx)
      (P2LmainB11.L1065.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨12, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨12, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L1066.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨13, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨13, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B2.L1067.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨14, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨14, by decide⟩ i)
        (hx i).1)
      (dxp_1068 x hx)
      (P2LmainB11.L1068.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨15, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨15, by decide⟩ i)
        (hx i).1)
      (dxp_1069 x hx)
      (P2LmainB11.L1069.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨16, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨16, by decide⟩ i)
        (hx i).1)
      (dxp_1070 x hx)
      (P2LmainB11.L1070.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨17, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨17, by decide⟩ i)
        (hx i).1)
      (dxp_1071 x hx)
      (P2LmainB11.L1071.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨18, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨18, by decide⟩ i)
        (hx i).1)
      (dxp_1072 x hx)
      (P2LmainB11.L1072.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨19, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨19, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L1073.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨20, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨20, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B2.L1074.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨21, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨21, by decide⟩ i)
        (hx i).1)
      (dxp_1075 x hx)
      (P2LmainB11.L1075.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨22, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨22, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B2.L1076.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨23, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨23, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L1077.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨24, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨24, by decide⟩ i)
        (hx i).1)
      (dxp_1078 x hx)
      (P2LmainB11.L1078.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨25, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨25, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L1079.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨26, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨26, by decide⟩ i)
        (hx i).1)
      (dxp_1080 x hx)
      (P2LmainB11.L1080.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨27, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨27, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B2.L1081.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨28, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨28, by decide⟩ i)
        (hx i).1)
      (dxp_1082 x hx)
      (P2LmainB11.L1082.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨29, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨29, by decide⟩ i)
        (hx i).1)
      (dxp_1083 x hx)
      (P2LmainB11.L1083.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨30, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨30, by decide⟩ i)
        (hx i).1)
      (dxp_1084 x hx)
      (P2LmainB11.L1084.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨31, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨31, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B2.L1085.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨32, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨32, by decide⟩ i)
        (hx i).1)
      (dxp_1086 x hx)
      (P2LmainB12.L1086.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨33, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨33, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L1087.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨34, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨34, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B2.L1088.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨35, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨35, by decide⟩ i)
        (hx i).1)
      (dxp_1089 x hx)
      (P2LmainB12.L1089.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨36, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨36, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B2.L1090.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨37, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨37, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L1091.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨38, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨38, by decide⟩ i)
        (hx i).1)
      (dxp_1092 x hx)
      (P2LmainB12.L1092.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨39, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨39, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L1093.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨40, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨40, by decide⟩ i)
        (hx i).1)
      (dxp_1094 x hx)
      (P2LmainB12.L1094.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨41, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨41, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B2.L1095.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨42, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨42, by decide⟩ i)
        (hx i).1)
      (dxp_1096 x hx)
      (P2LmainB12.L1096.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨43, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨43, by decide⟩ i)
        (hx i).1)
      (dxp_1097 x hx)
      (P2LmainB12.L1097.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨44, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨44, by decide⟩ i)
        (hx i).1)
      (dxp_1098 x hx)
      (P2LmainB12.L1098.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨45, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨45, by decide⟩ i)
        (hx i).1)
      (dxp_1099 x hx)
      (P2LmainB12.L1099.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨46, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨46, by decide⟩ i)
        (hx i).1)
      (dxp_1100 x hx)
      (P2LmainB12.L1100.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨47, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨47, by decide⟩ i)
        (hx i).1)
      (dxp_1101 x hx)
      (P2LmainB12.L1101.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨48, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨48, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B2.L1102.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨49, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨49, by decide⟩ i)
        (hx i).1)
      (dxp_1103 x hx)
      (P2LmainB12.L1103.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨50, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨50, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L1104.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨51, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨51, by decide⟩ i)
        (hx i).1)
      (dxp_1105 x hx)
      (P2LmainB12.L1105.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨52, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨52, by decide⟩ i)
        (hx i).1)
      (dxp_1106 x hx)
      (P2LmainB12.L1106.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨53, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨53, by decide⟩ i)
        (hx i).1)
      (dxp_1107 x hx)
      (P2LmainB12.L1107.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨54, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨54, by decide⟩ i)
        (hx i).1)
      (dxp_1108 x hx)
      (P2LmainB12.L1108.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨55, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨55, by decide⟩ i)
        (hx i).1)
      (dxp_1109 x hx)
      (P2LmainB12.L1109.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨56, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨56, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L1110.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨57, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨57, by decide⟩ i)
        (hx i).1)
      (dxp_1111 x hx)
      (P2LmainB12.L1111.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨58, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨58, by decide⟩ i)
        (hx i).1)
      (dxp_1112 x hx)
      (P2LmainB12.L1112.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨59, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨59, by decide⟩ i)
        (hx i).1)
      (dxp_1113 x hx)
      (P2LmainB12.L1113.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨60, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨60, by decide⟩ i)
        (hx i).1)
      (dxp_1114 x hx)
      (P2LmainB12.L1114.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨61, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨61, by decide⟩ i)
        (hx i).1)
      (dxp_1115 x hx)
      (P2LmainB12.L1115.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨62, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨62, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B2.L1116.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨63, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨63, by decide⟩ i)
        (hx i).1)
      (dxp_1117 x hx)
      (P2LmainB12.L1117.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨64, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨64, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B2.L1118.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨65, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨65, by decide⟩ i)
        (hx i).1)
      (dxp_1119 x hx)
      (P2LmainB12.L1119.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨66, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨66, by decide⟩ i)
        (hx i).1)
      (dxp_1120 x hx)
      (P2LmainB12.L1120.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨67, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨67, by decide⟩ i)
        (hx i).1)
      (dxp_1121 x hx)
      (P2LmainB12.L1121.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨68, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨68, by decide⟩ i)
        (hx i).1)
      (dxp_1122 x hx)
      (P2LmainB13.L1122.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨69, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨69, by decide⟩ i)
        (hx i).1)
      (dxp_1123 x hx)
      (P2LmainB13.L1123.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨70, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨70, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B2.L1124.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨71, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨71, by decide⟩ i)
        (hx i).1)
      (dxp_1125 x hx)
      (P2LmainB13.L1125.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨72, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨72, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B2.L1126.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨73, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨73, by decide⟩ i)
        (hx i).1)
      (dxp_1127 x hx)
      (P2LmainB13.L1127.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨74, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨74, by decide⟩ i)
        (hx i).1)
      (dxp_1128 x hx)
      (P2LmainB13.L1128.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨75, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨75, by decide⟩ i)
        (hx i).1)
      (dxp_1129 x hx)
      (P2LmainB13.L1129.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨76, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨76, by decide⟩ i)
        (hx i).1)
      (dxp_1130 x hx)
      (P2LmainB13.L1130.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨77, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨77, by decide⟩ i)
        (hx i).1)
      (dxp_1131 x hx)
      (P2LmainB13.L1131.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨78, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨78, by decide⟩ i)
        (hx i).1)
      (dxp_1132 x hx)
      (P2LmainB13.L1132.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨79, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨79, by decide⟩ i)
        (hx i).1)
      (dxp_1133 x hx)
      (P2LmainB13.L1133.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨80, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨80, by decide⟩ i)
        (hx i).1)
      (dxp_1134 x hx)
      (P2LmainB13.L1134.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨81, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨81, by decide⟩ i)
        (hx i).1)
      (dxp_1135 x hx)
      (P2LmainB13.L1135.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨82, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨82, by decide⟩ i)
        (hx i).1)
      (dxp_1136 x hx)
      (P2LmainB13.L1136.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨83, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨83, by decide⟩ i)
        (hx i).1)
      (dxp_1137 x hx)
      (P2LmainB13.L1137.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨84, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨84, by decide⟩ i)
        (hx i).1)
      (dxp_1138 x hx)
      (P2LmainB13.L1138.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨85, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨85, by decide⟩ i)
        (hx i).1)
      (dxp_1139 x hx)
      (P2LmainB13.L1139.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨86, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨86, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L1140.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨87, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨87, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B2.L1141.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨88, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨88, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B2.L1142.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨89, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨89, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B2.L1143.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨90, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨90, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B2.L1144.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨91, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨91, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L1145.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨92, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨92, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B2.L1146.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨93, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨93, by decide⟩ i)
        (hx i).1)
      (dxp_1147 x hx)
      (P2LmainB13.L1147.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨94, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨94, by decide⟩ i)
        (hx i).1)
      (dxp_1148 x hx)
      (P2LmainB13.L1148.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨95, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨95, by decide⟩ i)
        (hx i).1)
      (dxp_1149 x hx)
      (P2LmainB13.L1149.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨96, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨96, by decide⟩ i)
        (hx i).1)
      (dxp_1150 x hx)
      (P2LmainB13.L1150.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨97, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨97, by decide⟩ i)
        (hx i).1)
      (dxp_1151 x hx)
      (P2LmainB13.L1151.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨98, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨98, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L1152.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨99, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨99, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B2.L1153.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨100, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨100, by decide⟩ i)
        (hx i).1)
      (dxp_1154 x hx)
      (P2LmainB13.L1154.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨101, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨101, by decide⟩ i)
        (hx i).1)
      (dxp_1155 x hx)
      (P2LmainB13.L1155.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨102, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨102, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B2.L1156.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨103, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨103, by decide⟩ i)
        (hx i).1)
      (dxp_1157 x hx)
      (P2LmainB13.L1157.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨104, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨104, by decide⟩ i)
        (hx i).1)
      (dxp_1158 x hx)
      (P2LmainB13.L1158.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨105, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨105, by decide⟩ i)
        (hx i).1)
      (dxp_1159 x hx)
      (P2LmainB14.L1159.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨106, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨106, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L1160.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨107, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨107, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B2.L1161.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨108, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨108, by decide⟩ i)
        (hx i).1)
      (dxp_1162 x hx)
      (P2LmainB14.L1162.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨109, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨109, by decide⟩ i)
        (hx i).1)
      (dxp_1163 x hx)
      (P2LmainB14.L1163.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨110, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨110, by decide⟩ i)
        (hx i).1)
      (dxp_1164 x hx)
      (P2LmainB14.L1164.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨111, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨111, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B2.L1165.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨112, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨112, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L1166.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨113, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨113, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B1.L1167.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨114, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨114, by decide⟩ i)
        (hx i).1)
      (dxp_1168 x hx)
      (P2LmainB14.L1168.target_pos x hx)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨115, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨115, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B1.L1169.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨116, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨116, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B2.L1170.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨117, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨117, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L1171.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨118, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨118, by decide⟩ i)
        (hx i).1)
      (dxp_1172 x hx)
      (P2LmainB14.L1172.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨119, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨119, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L1173.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨120, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨120, by decide⟩ i)
        (hx i).1)
      (dxp_1174 x hx)
      (P2LmainB14.L1174.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨121, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨121, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L1175.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨122, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨122, by decide⟩ i)
        (hx i).1)
      (dxp_1176 x hx)
      (P2LmainB14.L1176.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨123, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨123, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L1177.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨124, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨124, by decide⟩ i)
        (hx i).1)
      (dxp_1178 x hx)
      (P2LmainB14.L1178.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨125, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨125, by decide⟩ i)
        (hx i).1)
      (dxp_1179 x hx)
      (P2LmainB14.L1179.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨126, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨126, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B2.L1180.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨127, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨127, by decide⟩ i)
        (hx i).1)
      (dxp_1181 x hx)
      (P2LmainB14.L1181.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨128, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨128, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B2.L1182.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨129, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨129, by decide⟩ i)
        (hx i).1)
      (dxp_1183 x hx)
      (P2LmainB14.L1183.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨130, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨130, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L1184.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨131, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨131, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B2.L1185.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨132, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨132, by decide⟩ i)
        (hx i).1)
      (dxp_1186 x hx)
      (P2LmainB14.L1186.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨133, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨133, by decide⟩ i)
        (hx i).1)
      (dxp_1187 x hx)
      (P2LmainB14.L1187.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨134, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨134, by decide⟩ i)
        (hx i).1)
      (dxp_1188 x hx)
      (P2LmainB14.L1188.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨135, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨135, by decide⟩ i)
        (hx i).1)
      (dxp_1189 x hx)
      (P2LmainB14.L1189.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨136, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨136, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B2.L1190.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨137, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨137, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B1.L1191.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨138, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨138, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L1192.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨139, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨139, by decide⟩ i)
        (hx i).1)
      (dxp_1193 x hx)
      (P2LmainB14.L1193.target_pos x hx)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨140, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨140, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B1.L1194.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨141, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨141, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L1195.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨142, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨142, by decide⟩ i)
        (hx i).1)
      (dxp_1196 x hx)
      (P2LmainB14.L1196.target_pos x hx)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨143, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨143, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B1.L1197.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨144, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨144, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B2.L1198.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨145, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨145, by decide⟩ i)
        (hx i).1)
      (dxp_1199 x hx)
      (P2LmainB14.L1199.target_pos x hx)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨146, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨146, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B1.L1200.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨147, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨147, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B2.L1201.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨148, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨148, by decide⟩ i)
        (hx i).1)
      (dxp_1202 x hx)
      (P2LmainB14.L1202.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨149, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨149, by decide⟩ i)
        (hx i).1)
      (dxp_1203 x hx)
      (P2LmainB14.L1203.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨150, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨150, by decide⟩ i)
        (hx i).1)
      (dxp_1204 x hx)
      (P2LmainB14.L1204.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨151, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨151, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L1205.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨152, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨152, by decide⟩ i)
        (hx i).1)
      (dxp_1206 x hx)
      (P2LmainB14.L1206.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨153, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨153, by decide⟩ i)
        (hx i).1)
      (dxp_1207 x hx)
      (P2LmainB14.L1207.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨154, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨154, by decide⟩ i)
        (hx i).1)
      (dxp_1208 x hx)
      (P2LmainB14.L1208.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨155, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨155, by decide⟩ i)
        (hx i).1)
      (dxp_1209 x hx)
      (P2LmainB15.L1209.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨156, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨156, by decide⟩ i)
        (hx i).1)
      (dxp_1210 x hx)
      (P2LmainB15.L1210.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨157, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨157, by decide⟩ i)
        (hx i).1)
      (dxp_1211 x hx)
      (P2LmainB15.L1211.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨158, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨158, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L1212.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨159, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨159, by decide⟩ i)
        (hx i).1)
      (dxp_1213 x hx)
      (P2LmainB15.L1213.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨160, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨160, by decide⟩ i)
        (hx i).1)
      (dxp_1214 x hx)
      (P2LmainB15.L1214.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨161, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨161, by decide⟩ i)
        (hx i).1)
      (dxp_1215 x hx)
      (P2LmainB15.L1215.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨162, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨162, by decide⟩ i)
        (hx i).1)
      (dxp_1216 x hx)
      (P2LmainB15.L1216.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨163, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨163, by decide⟩ i)
        (hx i).1)
      (dxp_1217 x hx)
      (P2LmainB15.L1217.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨164, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨164, by decide⟩ i)
        (hx i).1)
      (dxp_1218 x hx)
      (P2LmainB15.L1218.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨165, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨165, by decide⟩ i)
        (hx i).1)
      (dxp_1219 x hx)
      (P2LmainB15.L1219.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨166, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨166, by decide⟩ i)
        (hx i).1)
      (dxp_1220 x hx)
      (P2LmainB15.L1220.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨167, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨167, by decide⟩ i)
        (hx i).1)
      (dxp_1221 x hx)
      (P2LmainB15.L1221.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨168, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨168, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B2.L1222.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨169, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨169, by decide⟩ i)
        (hx i).1)
      (dxp_1223 x hx)
      (P2LmainB15.L1223.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨170, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨170, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B2.L1224.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨171, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨171, by decide⟩ i)
        (hx i).1)
      (dxp_1225 x hx)
      (P2LmainB15.L1225.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨172, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨172, by decide⟩ i)
        (hx i).1)
      (dxp_1226 x hx)
      (P2LmainB15.L1226.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨173, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨173, by decide⟩ i)
        (hx i).1)
      (dxp_1227 x hx)
      (P2LmainB15.L1227.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨174, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨174, by decide⟩ i)
        (hx i).1)
      (dxp_1228 x hx)
      (P2LmainB15.L1228.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨175, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨175, by decide⟩ i)
        (hx i).1)
      (dxp_1229 x hx)
      (P2LmainB15.L1229.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨176, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨176, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B2.L1230.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨177, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨177, by decide⟩ i)
        (hx i).1)
      (dxp_1231 x hx)
      (P2LmainB15.L1231.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨178, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨178, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B2.L1232.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨179, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨179, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B2.L1233.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨180, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨180, by decide⟩ i)
        (hx i).1)
      (dxp_1234 x hx)
      (P2LmainB15.L1234.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨181, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨181, by decide⟩ i)
        (hx i).1)
      (dxp_1235 x hx)
      (P2LmainB15.L1235.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨182, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨182, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B2.L1236.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨183, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨183, by decide⟩ i)
        (hx i).1)
      (dxp_1237 x hx)
      (P2LmainB15.L1237.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨184, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨184, by decide⟩ i)
        (hx i).1)
      (dxp_1238 x hx)
      (P2LmainB15.L1238.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨185, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨185, by decide⟩ i)
        (hx i).1)
      (dxp_1239 x hx)
      (P2LmainB15.L1239.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨186, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨186, by decide⟩ i)
        (hx i).1)
      (dxp_1240 x hx)
      (P2LmainB15.L1240.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨187, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨187, by decide⟩ i)
        (hx i).1)
      (dxp_1241 x hx)
      (P2LmainB16.L1241.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨188, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨188, by decide⟩ i)
        (hx i).1)
      (dxp_1242 x hx)
      (P2LmainB16.L1242.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨189, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨189, by decide⟩ i)
        (hx i).1)
      (dxp_1243 x hx)
      (P2LmainB16.L1243.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨190, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨190, by decide⟩ i)
        (hx i).1)
      (dxp_1244 x hx)
      (P2LmainB16.L1244.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨191, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨191, by decide⟩ i)
        (hx i).1)
      (dxp_1245 x hx)
      (P2LmainB16.L1245.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨192, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨192, by decide⟩ i)
        (hx i).1)
      (dxp_1246 x hx)
      (P2LmainB16.L1246.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨193, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨193, by decide⟩ i)
        (hx i).1)
      (dxp_1247 x hx)
      (P2LmainB16.L1247.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨194, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨194, by decide⟩ i)
        (hx i).1)
      (dxp_1248 x hx)
      (P2LmainB16.L1248.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell5.leafLo ⟨195, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨195, by decide⟩ i)
        (hx i).1)
      (dxp_1249 x hx)
      (P2LmainB16.L1249.target_pos x hx)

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
