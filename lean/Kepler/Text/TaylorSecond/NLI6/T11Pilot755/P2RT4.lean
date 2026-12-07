/-
P2RT4 — lane `t11-222-land-w1` (2026-12-06).

Cell 4: 151 leaves (main:61, c126:32, c135:21, s56:37).
Per-leaf disjunct dispatch + the cell cover through `CT755Cell4.coverTree`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.DeltaXTaylor
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Disj
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc126B1
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc135B2
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB10
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB11
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB8
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB9
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Ls56B0
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Ls56B1

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot755
namespace RT755Cell4

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero toQ_lt toQ_dZero)

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section

/-- Every cell leaf box has a strictly positive lower corner. -/
theorem leafLo_pos (j : Fin 151) (i : Fin 6) :
    (0 : ℚ) < ((CT755Cell4.leafLo j i).toQ) := by
  have h : (dZero.lt (CT755Cell4.leafLo j i)) = true := by
    revert j i
    decide +kernel
  have h2 := (toQ_lt dZero (CT755Cell4.leafLo j i)).mp h
  rwa [toQ_dZero] at h2

/-- Leaf 912 (main, cell 4 pos 9): `deltaX > 0` on the leaf box. -/
theorem dxp_912 (x : Fin 6 → ℝ)
    (hx : (CT755Cell4.leafB ⟨9, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell4.leafLo ⟨9, by decide⟩ i)
      (CT755Cell4.leafHi ⟨9, by decide⟩ i))
    (fun i => halfQ (CT755Cell4.leafLo ⟨9, by decide⟩ i)
      (CT755Cell4.leafHi ⟨9, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 913 (main, cell 4 pos 10): `deltaX > 0` on the leaf box. -/
theorem dxp_913 (x : Fin 6 → ℝ)
    (hx : (CT755Cell4.leafB ⟨10, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell4.leafLo ⟨10, by decide⟩ i)
      (CT755Cell4.leafHi ⟨10, by decide⟩ i))
    (fun i => halfQ (CT755Cell4.leafLo ⟨10, by decide⟩ i)
      (CT755Cell4.leafHi ⟨10, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 917 (main, cell 4 pos 14): `deltaX > 0` on the leaf box. -/
theorem dxp_917 (x : Fin 6 → ℝ)
    (hx : (CT755Cell4.leafB ⟨14, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell4.leafLo ⟨14, by decide⟩ i)
      (CT755Cell4.leafHi ⟨14, by decide⟩ i))
    (fun i => halfQ (CT755Cell4.leafLo ⟨14, by decide⟩ i)
      (CT755Cell4.leafHi ⟨14, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 918 (main, cell 4 pos 15): `deltaX > 0` on the leaf box. -/
theorem dxp_918 (x : Fin 6 → ℝ)
    (hx : (CT755Cell4.leafB ⟨15, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell4.leafLo ⟨15, by decide⟩ i)
      (CT755Cell4.leafHi ⟨15, by decide⟩ i))
    (fun i => halfQ (CT755Cell4.leafLo ⟨15, by decide⟩ i)
      (CT755Cell4.leafHi ⟨15, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 924 (main, cell 4 pos 21): `deltaX > 0` on the leaf box. -/
theorem dxp_924 (x : Fin 6 → ℝ)
    (hx : (CT755Cell4.leafB ⟨21, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell4.leafLo ⟨21, by decide⟩ i)
      (CT755Cell4.leafHi ⟨21, by decide⟩ i))
    (fun i => halfQ (CT755Cell4.leafLo ⟨21, by decide⟩ i)
      (CT755Cell4.leafHi ⟨21, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 930 (main, cell 4 pos 27): `deltaX > 0` on the leaf box. -/
theorem dxp_930 (x : Fin 6 → ℝ)
    (hx : (CT755Cell4.leafB ⟨27, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell4.leafLo ⟨27, by decide⟩ i)
      (CT755Cell4.leafHi ⟨27, by decide⟩ i))
    (fun i => halfQ (CT755Cell4.leafLo ⟨27, by decide⟩ i)
      (CT755Cell4.leafHi ⟨27, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 934 (main, cell 4 pos 31): `deltaX > 0` on the leaf box. -/
theorem dxp_934 (x : Fin 6 → ℝ)
    (hx : (CT755Cell4.leafB ⟨31, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell4.leafLo ⟨31, by decide⟩ i)
      (CT755Cell4.leafHi ⟨31, by decide⟩ i))
    (fun i => halfQ (CT755Cell4.leafLo ⟨31, by decide⟩ i)
      (CT755Cell4.leafHi ⟨31, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 935 (main, cell 4 pos 32): `deltaX > 0` on the leaf box. -/
theorem dxp_935 (x : Fin 6 → ℝ)
    (hx : (CT755Cell4.leafB ⟨32, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell4.leafLo ⟨32, by decide⟩ i)
      (CT755Cell4.leafHi ⟨32, by decide⟩ i))
    (fun i => halfQ (CT755Cell4.leafLo ⟨32, by decide⟩ i)
      (CT755Cell4.leafHi ⟨32, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 939 (main, cell 4 pos 36): `deltaX > 0` on the leaf box. -/
theorem dxp_939 (x : Fin 6 → ℝ)
    (hx : (CT755Cell4.leafB ⟨36, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell4.leafLo ⟨36, by decide⟩ i)
      (CT755Cell4.leafHi ⟨36, by decide⟩ i))
    (fun i => halfQ (CT755Cell4.leafLo ⟨36, by decide⟩ i)
      (CT755Cell4.leafHi ⟨36, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 940 (main, cell 4 pos 37): `deltaX > 0` on the leaf box. -/
theorem dxp_940 (x : Fin 6 → ℝ)
    (hx : (CT755Cell4.leafB ⟨37, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell4.leafLo ⟨37, by decide⟩ i)
      (CT755Cell4.leafHi ⟨37, by decide⟩ i))
    (fun i => halfQ (CT755Cell4.leafLo ⟨37, by decide⟩ i)
      (CT755Cell4.leafHi ⟨37, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 943 (main, cell 4 pos 40): `deltaX > 0` on the leaf box. -/
theorem dxp_943 (x : Fin 6 → ℝ)
    (hx : (CT755Cell4.leafB ⟨40, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell4.leafLo ⟨40, by decide⟩ i)
      (CT755Cell4.leafHi ⟨40, by decide⟩ i))
    (fun i => halfQ (CT755Cell4.leafLo ⟨40, by decide⟩ i)
      (CT755Cell4.leafHi ⟨40, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 945 (main, cell 4 pos 42): `deltaX > 0` on the leaf box. -/
theorem dxp_945 (x : Fin 6 → ℝ)
    (hx : (CT755Cell4.leafB ⟨42, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell4.leafLo ⟨42, by decide⟩ i)
      (CT755Cell4.leafHi ⟨42, by decide⟩ i))
    (fun i => halfQ (CT755Cell4.leafLo ⟨42, by decide⟩ i)
      (CT755Cell4.leafHi ⟨42, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 946 (main, cell 4 pos 43): `deltaX > 0` on the leaf box. -/
theorem dxp_946 (x : Fin 6 → ℝ)
    (hx : (CT755Cell4.leafB ⟨43, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell4.leafLo ⟨43, by decide⟩ i)
      (CT755Cell4.leafHi ⟨43, by decide⟩ i))
    (fun i => halfQ (CT755Cell4.leafLo ⟨43, by decide⟩ i)
      (CT755Cell4.leafHi ⟨43, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 947 (main, cell 4 pos 44): `deltaX > 0` on the leaf box. -/
theorem dxp_947 (x : Fin 6 → ℝ)
    (hx : (CT755Cell4.leafB ⟨44, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell4.leafLo ⟨44, by decide⟩ i)
      (CT755Cell4.leafHi ⟨44, by decide⟩ i))
    (fun i => halfQ (CT755Cell4.leafLo ⟨44, by decide⟩ i)
      (CT755Cell4.leafHi ⟨44, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 948 (main, cell 4 pos 45): `deltaX > 0` on the leaf box. -/
theorem dxp_948 (x : Fin 6 → ℝ)
    (hx : (CT755Cell4.leafB ⟨45, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell4.leafLo ⟨45, by decide⟩ i)
      (CT755Cell4.leafHi ⟨45, by decide⟩ i))
    (fun i => halfQ (CT755Cell4.leafLo ⟨45, by decide⟩ i)
      (CT755Cell4.leafHi ⟨45, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 949 (main, cell 4 pos 46): `deltaX > 0` on the leaf box. -/
theorem dxp_949 (x : Fin 6 → ℝ)
    (hx : (CT755Cell4.leafB ⟨46, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell4.leafLo ⟨46, by decide⟩ i)
      (CT755Cell4.leafHi ⟨46, by decide⟩ i))
    (fun i => halfQ (CT755Cell4.leafLo ⟨46, by decide⟩ i)
      (CT755Cell4.leafHi ⟨46, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 952 (main, cell 4 pos 49): `deltaX > 0` on the leaf box. -/
theorem dxp_952 (x : Fin 6 → ℝ)
    (hx : (CT755Cell4.leafB ⟨49, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell4.leafLo ⟨49, by decide⟩ i)
      (CT755Cell4.leafHi ⟨49, by decide⟩ i))
    (fun i => halfQ (CT755Cell4.leafLo ⟨49, by decide⟩ i)
      (CT755Cell4.leafHi ⟨49, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 954 (main, cell 4 pos 51): `deltaX > 0` on the leaf box. -/
theorem dxp_954 (x : Fin 6 → ℝ)
    (hx : (CT755Cell4.leafB ⟨51, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell4.leafLo ⟨51, by decide⟩ i)
      (CT755Cell4.leafHi ⟨51, by decide⟩ i))
    (fun i => halfQ (CT755Cell4.leafLo ⟨51, by decide⟩ i)
      (CT755Cell4.leafHi ⟨51, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 957 (main, cell 4 pos 54): `deltaX > 0` on the leaf box. -/
theorem dxp_957 (x : Fin 6 → ℝ)
    (hx : (CT755Cell4.leafB ⟨54, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell4.leafLo ⟨54, by decide⟩ i)
      (CT755Cell4.leafHi ⟨54, by decide⟩ i))
    (fun i => halfQ (CT755Cell4.leafLo ⟨54, by decide⟩ i)
      (CT755Cell4.leafHi ⟨54, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 958 (main, cell 4 pos 55): `deltaX > 0` on the leaf box. -/
theorem dxp_958 (x : Fin 6 → ℝ)
    (hx : (CT755Cell4.leafB ⟨55, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell4.leafLo ⟨55, by decide⟩ i)
      (CT755Cell4.leafHi ⟨55, by decide⟩ i))
    (fun i => halfQ (CT755Cell4.leafLo ⟨55, by decide⟩ i)
      (CT755Cell4.leafHi ⟨55, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 959 (main, cell 4 pos 56): `deltaX > 0` on the leaf box. -/
theorem dxp_959 (x : Fin 6 → ℝ)
    (hx : (CT755Cell4.leafB ⟨56, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell4.leafLo ⟨56, by decide⟩ i)
      (CT755Cell4.leafHi ⟨56, by decide⟩ i))
    (fun i => halfQ (CT755Cell4.leafLo ⟨56, by decide⟩ i)
      (CT755Cell4.leafHi ⟨56, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 961 (main, cell 4 pos 58): `deltaX > 0` on the leaf box. -/
theorem dxp_961 (x : Fin 6 → ℝ)
    (hx : (CT755Cell4.leafB ⟨58, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell4.leafLo ⟨58, by decide⟩ i)
      (CT755Cell4.leafHi ⟨58, by decide⟩ i))
    (fun i => halfQ (CT755Cell4.leafLo ⟨58, by decide⟩ i)
      (CT755Cell4.leafHi ⟨58, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 962 (main, cell 4 pos 59): `deltaX > 0` on the leaf box. -/
theorem dxp_962 (x : Fin 6 → ℝ)
    (hx : (CT755Cell4.leafB ⟨59, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell4.leafLo ⟨59, by decide⟩ i)
      (CT755Cell4.leafHi ⟨59, by decide⟩ i))
    (fun i => halfQ (CT755Cell4.leafLo ⟨59, by decide⟩ i)
      (CT755Cell4.leafHi ⟨59, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 963 (main, cell 4 pos 60): `deltaX > 0` on the leaf box. -/
theorem dxp_963 (x : Fin 6 → ℝ)
    (hx : (CT755Cell4.leafB ⟨60, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell4.leafLo ⟨60, by decide⟩ i)
      (CT755Cell4.leafHi ⟨60, by decide⟩ i))
    (fun i => halfQ (CT755Cell4.leafLo ⟨60, by decide⟩ i)
      (CT755Cell4.leafHi ⟨60, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 964 (main, cell 4 pos 61): `deltaX > 0` on the leaf box. -/
theorem dxp_964 (x : Fin 6 → ℝ)
    (hx : (CT755Cell4.leafB ⟨61, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell4.leafLo ⟨61, by decide⟩ i)
      (CT755Cell4.leafHi ⟨61, by decide⟩ i))
    (fun i => halfQ (CT755Cell4.leafLo ⟨61, by decide⟩ i)
      (CT755Cell4.leafHi ⟨61, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 965 (main, cell 4 pos 62): `deltaX > 0` on the leaf box. -/
theorem dxp_965 (x : Fin 6 → ℝ)
    (hx : (CT755Cell4.leafB ⟨62, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell4.leafLo ⟨62, by decide⟩ i)
      (CT755Cell4.leafHi ⟨62, by decide⟩ i))
    (fun i => halfQ (CT755Cell4.leafLo ⟨62, by decide⟩ i)
      (CT755Cell4.leafHi ⟨62, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 967 (main, cell 4 pos 64): `deltaX > 0` on the leaf box. -/
theorem dxp_967 (x : Fin 6 → ℝ)
    (hx : (CT755Cell4.leafB ⟨64, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell4.leafLo ⟨64, by decide⟩ i)
      (CT755Cell4.leafHi ⟨64, by decide⟩ i))
    (fun i => halfQ (CT755Cell4.leafLo ⟨64, by decide⟩ i)
      (CT755Cell4.leafHi ⟨64, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 968 (main, cell 4 pos 65): `deltaX > 0` on the leaf box. -/
theorem dxp_968 (x : Fin 6 → ℝ)
    (hx : (CT755Cell4.leafB ⟨65, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell4.leafLo ⟨65, by decide⟩ i)
      (CT755Cell4.leafHi ⟨65, by decide⟩ i))
    (fun i => halfQ (CT755Cell4.leafLo ⟨65, by decide⟩ i)
      (CT755Cell4.leafHi ⟨65, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 969 (main, cell 4 pos 66): `deltaX > 0` on the leaf box. -/
theorem dxp_969 (x : Fin 6 → ℝ)
    (hx : (CT755Cell4.leafB ⟨66, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell4.leafLo ⟨66, by decide⟩ i)
      (CT755Cell4.leafHi ⟨66, by decide⟩ i))
    (fun i => halfQ (CT755Cell4.leafLo ⟨66, by decide⟩ i)
      (CT755Cell4.leafHi ⟨66, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 970 (main, cell 4 pos 67): `deltaX > 0` on the leaf box. -/
theorem dxp_970 (x : Fin 6 → ℝ)
    (hx : (CT755Cell4.leafB ⟨67, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell4.leafLo ⟨67, by decide⟩ i)
      (CT755Cell4.leafHi ⟨67, by decide⟩ i))
    (fun i => halfQ (CT755Cell4.leafLo ⟨67, by decide⟩ i)
      (CT755Cell4.leafHi ⟨67, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 971 (main, cell 4 pos 68): `deltaX > 0` on the leaf box. -/
theorem dxp_971 (x : Fin 6 → ℝ)
    (hx : (CT755Cell4.leafB ⟨68, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell4.leafLo ⟨68, by decide⟩ i)
      (CT755Cell4.leafHi ⟨68, by decide⟩ i))
    (fun i => halfQ (CT755Cell4.leafLo ⟨68, by decide⟩ i)
      (CT755Cell4.leafHi ⟨68, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 983 (main, cell 4 pos 80): `deltaX > 0` on the leaf box. -/
theorem dxp_983 (x : Fin 6 → ℝ)
    (hx : (CT755Cell4.leafB ⟨80, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell4.leafLo ⟨80, by decide⟩ i)
      (CT755Cell4.leafHi ⟨80, by decide⟩ i))
    (fun i => halfQ (CT755Cell4.leafLo ⟨80, by decide⟩ i)
      (CT755Cell4.leafHi ⟨80, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 984 (main, cell 4 pos 81): `deltaX > 0` on the leaf box. -/
theorem dxp_984 (x : Fin 6 → ℝ)
    (hx : (CT755Cell4.leafB ⟨81, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell4.leafLo ⟨81, by decide⟩ i)
      (CT755Cell4.leafHi ⟨81, by decide⟩ i))
    (fun i => halfQ (CT755Cell4.leafLo ⟨81, by decide⟩ i)
      (CT755Cell4.leafHi ⟨81, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 988 (main, cell 4 pos 85): `deltaX > 0` on the leaf box. -/
theorem dxp_988 (x : Fin 6 → ℝ)
    (hx : (CT755Cell4.leafB ⟨85, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell4.leafLo ⟨85, by decide⟩ i)
      (CT755Cell4.leafHi ⟨85, by decide⟩ i))
    (fun i => halfQ (CT755Cell4.leafLo ⟨85, by decide⟩ i)
      (CT755Cell4.leafHi ⟨85, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 989 (main, cell 4 pos 86): `deltaX > 0` on the leaf box. -/
theorem dxp_989 (x : Fin 6 → ℝ)
    (hx : (CT755Cell4.leafB ⟨86, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell4.leafLo ⟨86, by decide⟩ i)
      (CT755Cell4.leafHi ⟨86, by decide⟩ i))
    (fun i => halfQ (CT755Cell4.leafLo ⟨86, by decide⟩ i)
      (CT755Cell4.leafHi ⟨86, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 996 (main, cell 4 pos 93): `deltaX > 0` on the leaf box. -/
theorem dxp_996 (x : Fin 6 → ℝ)
    (hx : (CT755Cell4.leafB ⟨93, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell4.leafLo ⟨93, by decide⟩ i)
      (CT755Cell4.leafHi ⟨93, by decide⟩ i))
    (fun i => halfQ (CT755Cell4.leafLo ⟨93, by decide⟩ i)
      (CT755Cell4.leafHi ⟨93, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 997 (main, cell 4 pos 94): `deltaX > 0` on the leaf box. -/
theorem dxp_997 (x : Fin 6 → ℝ)
    (hx : (CT755Cell4.leafB ⟨94, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell4.leafLo ⟨94, by decide⟩ i)
      (CT755Cell4.leafHi ⟨94, by decide⟩ i))
    (fun i => halfQ (CT755Cell4.leafLo ⟨94, by decide⟩ i)
      (CT755Cell4.leafHi ⟨94, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1004 (main, cell 4 pos 101): `deltaX > 0` on the leaf box. -/
theorem dxp_1004 (x : Fin 6 → ℝ)
    (hx : (CT755Cell4.leafB ⟨101, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell4.leafLo ⟨101, by decide⟩ i)
      (CT755Cell4.leafHi ⟨101, by decide⟩ i))
    (fun i => halfQ (CT755Cell4.leafLo ⟨101, by decide⟩ i)
      (CT755Cell4.leafHi ⟨101, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1006 (main, cell 4 pos 103): `deltaX > 0` on the leaf box. -/
theorem dxp_1006 (x : Fin 6 → ℝ)
    (hx : (CT755Cell4.leafB ⟨103, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell4.leafLo ⟨103, by decide⟩ i)
      (CT755Cell4.leafHi ⟨103, by decide⟩ i))
    (fun i => halfQ (CT755Cell4.leafLo ⟨103, by decide⟩ i)
      (CT755Cell4.leafHi ⟨103, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1011 (main, cell 4 pos 108): `deltaX > 0` on the leaf box. -/
theorem dxp_1011 (x : Fin 6 → ℝ)
    (hx : (CT755Cell4.leafB ⟨108, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell4.leafLo ⟨108, by decide⟩ i)
      (CT755Cell4.leafHi ⟨108, by decide⟩ i))
    (fun i => halfQ (CT755Cell4.leafLo ⟨108, by decide⟩ i)
      (CT755Cell4.leafHi ⟨108, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1012 (main, cell 4 pos 109): `deltaX > 0` on the leaf box. -/
theorem dxp_1012 (x : Fin 6 → ℝ)
    (hx : (CT755Cell4.leafB ⟨109, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell4.leafLo ⟨109, by decide⟩ i)
      (CT755Cell4.leafHi ⟨109, by decide⟩ i))
    (fun i => halfQ (CT755Cell4.leafLo ⟨109, by decide⟩ i)
      (CT755Cell4.leafHi ⟨109, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1016 (main, cell 4 pos 113): `deltaX > 0` on the leaf box. -/
theorem dxp_1016 (x : Fin 6 → ℝ)
    (hx : (CT755Cell4.leafB ⟨113, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell4.leafLo ⟨113, by decide⟩ i)
      (CT755Cell4.leafHi ⟨113, by decide⟩ i))
    (fun i => halfQ (CT755Cell4.leafLo ⟨113, by decide⟩ i)
      (CT755Cell4.leafHi ⟨113, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1017 (main, cell 4 pos 114): `deltaX > 0` on the leaf box. -/
theorem dxp_1017 (x : Fin 6 → ℝ)
    (hx : (CT755Cell4.leafB ⟨114, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell4.leafLo ⟨114, by decide⟩ i)
      (CT755Cell4.leafHi ⟨114, by decide⟩ i))
    (fun i => halfQ (CT755Cell4.leafLo ⟨114, by decide⟩ i)
      (CT755Cell4.leafHi ⟨114, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1023 (main, cell 4 pos 120): `deltaX > 0` on the leaf box. -/
theorem dxp_1023 (x : Fin 6 → ℝ)
    (hx : (CT755Cell4.leafB ⟨120, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell4.leafLo ⟨120, by decide⟩ i)
      (CT755Cell4.leafHi ⟨120, by decide⟩ i))
    (fun i => halfQ (CT755Cell4.leafLo ⟨120, by decide⟩ i)
      (CT755Cell4.leafHi ⟨120, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1026 (main, cell 4 pos 123): `deltaX > 0` on the leaf box. -/
theorem dxp_1026 (x : Fin 6 → ℝ)
    (hx : (CT755Cell4.leafB ⟨123, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell4.leafLo ⟨123, by decide⟩ i)
      (CT755Cell4.leafHi ⟨123, by decide⟩ i))
    (fun i => halfQ (CT755Cell4.leafLo ⟨123, by decide⟩ i)
      (CT755Cell4.leafHi ⟨123, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1027 (main, cell 4 pos 124): `deltaX > 0` on the leaf box. -/
theorem dxp_1027 (x : Fin 6 → ℝ)
    (hx : (CT755Cell4.leafB ⟨124, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell4.leafLo ⟨124, by decide⟩ i)
      (CT755Cell4.leafHi ⟨124, by decide⟩ i))
    (fun i => halfQ (CT755Cell4.leafLo ⟨124, by decide⟩ i)
      (CT755Cell4.leafHi ⟨124, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1028 (main, cell 4 pos 125): `deltaX > 0` on the leaf box. -/
theorem dxp_1028 (x : Fin 6 → ℝ)
    (hx : (CT755Cell4.leafB ⟨125, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell4.leafLo ⟨125, by decide⟩ i)
      (CT755Cell4.leafHi ⟨125, by decide⟩ i))
    (fun i => halfQ (CT755Cell4.leafLo ⟨125, by decide⟩ i)
      (CT755Cell4.leafHi ⟨125, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1034 (main, cell 4 pos 131): `deltaX > 0` on the leaf box. -/
theorem dxp_1034 (x : Fin 6 → ℝ)
    (hx : (CT755Cell4.leafB ⟨131, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell4.leafLo ⟨131, by decide⟩ i)
      (CT755Cell4.leafHi ⟨131, by decide⟩ i))
    (fun i => halfQ (CT755Cell4.leafLo ⟨131, by decide⟩ i)
      (CT755Cell4.leafHi ⟨131, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1037 (main, cell 4 pos 134): `deltaX > 0` on the leaf box. -/
theorem dxp_1037 (x : Fin 6 → ℝ)
    (hx : (CT755Cell4.leafB ⟨134, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell4.leafLo ⟨134, by decide⟩ i)
      (CT755Cell4.leafHi ⟨134, by decide⟩ i))
    (fun i => halfQ (CT755Cell4.leafLo ⟨134, by decide⟩ i)
      (CT755Cell4.leafHi ⟨134, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1038 (main, cell 4 pos 135): `deltaX > 0` on the leaf box. -/
theorem dxp_1038 (x : Fin 6 → ℝ)
    (hx : (CT755Cell4.leafB ⟨135, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell4.leafLo ⟨135, by decide⟩ i)
      (CT755Cell4.leafHi ⟨135, by decide⟩ i))
    (fun i => halfQ (CT755Cell4.leafLo ⟨135, by decide⟩ i)
      (CT755Cell4.leafHi ⟨135, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1039 (main, cell 4 pos 136): `deltaX > 0` on the leaf box. -/
theorem dxp_1039 (x : Fin 6 → ℝ)
    (hx : (CT755Cell4.leafB ⟨136, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell4.leafLo ⟨136, by decide⟩ i)
      (CT755Cell4.leafHi ⟨136, by decide⟩ i))
    (fun i => halfQ (CT755Cell4.leafLo ⟨136, by decide⟩ i)
      (CT755Cell4.leafHi ⟨136, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1041 (main, cell 4 pos 138): `deltaX > 0` on the leaf box. -/
theorem dxp_1041 (x : Fin 6 → ℝ)
    (hx : (CT755Cell4.leafB ⟨138, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell4.leafLo ⟨138, by decide⟩ i)
      (CT755Cell4.leafHi ⟨138, by decide⟩ i))
    (fun i => halfQ (CT755Cell4.leafLo ⟨138, by decide⟩ i)
      (CT755Cell4.leafHi ⟨138, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1042 (main, cell 4 pos 139): `deltaX > 0` on the leaf box. -/
theorem dxp_1042 (x : Fin 6 → ℝ)
    (hx : (CT755Cell4.leafB ⟨139, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell4.leafLo ⟨139, by decide⟩ i)
      (CT755Cell4.leafHi ⟨139, by decide⟩ i))
    (fun i => halfQ (CT755Cell4.leafLo ⟨139, by decide⟩ i)
      (CT755Cell4.leafHi ⟨139, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1043 (main, cell 4 pos 140): `deltaX > 0` on the leaf box. -/
theorem dxp_1043 (x : Fin 6 → ℝ)
    (hx : (CT755Cell4.leafB ⟨140, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell4.leafLo ⟨140, by decide⟩ i)
      (CT755Cell4.leafHi ⟨140, by decide⟩ i))
    (fun i => halfQ (CT755Cell4.leafLo ⟨140, by decide⟩ i)
      (CT755Cell4.leafHi ⟨140, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1044 (main, cell 4 pos 141): `deltaX > 0` on the leaf box. -/
theorem dxp_1044 (x : Fin 6 → ℝ)
    (hx : (CT755Cell4.leafB ⟨141, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell4.leafLo ⟨141, by decide⟩ i)
      (CT755Cell4.leafHi ⟨141, by decide⟩ i))
    (fun i => halfQ (CT755Cell4.leafLo ⟨141, by decide⟩ i)
      (CT755Cell4.leafHi ⟨141, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1045 (main, cell 4 pos 142): `deltaX > 0` on the leaf box. -/
theorem dxp_1045 (x : Fin 6 → ℝ)
    (hx : (CT755Cell4.leafB ⟨142, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell4.leafLo ⟨142, by decide⟩ i)
      (CT755Cell4.leafHi ⟨142, by decide⟩ i))
    (fun i => halfQ (CT755Cell4.leafLo ⟨142, by decide⟩ i)
      (CT755Cell4.leafHi ⟨142, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1047 (main, cell 4 pos 144): `deltaX > 0` on the leaf box. -/
theorem dxp_1047 (x : Fin 6 → ℝ)
    (hx : (CT755Cell4.leafB ⟨144, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell4.leafLo ⟨144, by decide⟩ i)
      (CT755Cell4.leafHi ⟨144, by decide⟩ i))
    (fun i => halfQ (CT755Cell4.leafLo ⟨144, by decide⟩ i)
      (CT755Cell4.leafHi ⟨144, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1048 (main, cell 4 pos 145): `deltaX > 0` on the leaf box. -/
theorem dxp_1048 (x : Fin 6 → ℝ)
    (hx : (CT755Cell4.leafB ⟨145, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell4.leafLo ⟨145, by decide⟩ i)
      (CT755Cell4.leafHi ⟨145, by decide⟩ i))
    (fun i => halfQ (CT755Cell4.leafLo ⟨145, by decide⟩ i)
      (CT755Cell4.leafHi ⟨145, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1049 (main, cell 4 pos 146): `deltaX > 0` on the leaf box. -/
theorem dxp_1049 (x : Fin 6 → ℝ)
    (hx : (CT755Cell4.leafB ⟨146, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell4.leafLo ⟨146, by decide⟩ i)
      (CT755Cell4.leafHi ⟨146, by decide⟩ i))
    (fun i => halfQ (CT755Cell4.leafLo ⟨146, by decide⟩ i)
      (CT755Cell4.leafHi ⟨146, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1050 (main, cell 4 pos 147): `deltaX > 0` on the leaf box. -/
theorem dxp_1050 (x : Fin 6 → ℝ)
    (hx : (CT755Cell4.leafB ⟨147, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell4.leafLo ⟨147, by decide⟩ i)
      (CT755Cell4.leafHi ⟨147, by decide⟩ i))
    (fun i => halfQ (CT755Cell4.leafLo ⟨147, by decide⟩ i)
      (CT755Cell4.leafHi ⟨147, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1051 (main, cell 4 pos 148): `deltaX > 0` on the leaf box. -/
theorem dxp_1051 (x : Fin 6 → ℝ)
    (hx : (CT755Cell4.leafB ⟨148, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell4.leafLo ⟨148, by decide⟩ i)
      (CT755Cell4.leafHi ⟨148, by decide⟩ i))
    (fun i => halfQ (CT755Cell4.leafLo ⟨148, by decide⟩ i)
      (CT755Cell4.leafHi ⟨148, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- The cell leaves as one dispatch. -/
theorem all_leaves (j : Fin 151) : ∀ x : Fin 6 → ℝ,
    (CT755Cell4.leafB j).mem x → SB755.P x := by
  intro x hx
  fin_cases j
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨0, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨0, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L903.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨1, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨1, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L904.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨2, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨2, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B2.L905.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L906.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨4, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨4, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L907.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨5, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨5, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B2.L908.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L909.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨7, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨7, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L910.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨8, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨8, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L911.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨9, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨9, by decide⟩ i)
        (hx i).1)
      (dxp_912 x hx)
      (P2LmainB8.L912.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨10, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨10, by decide⟩ i)
        (hx i).1)
      (dxp_913 x hx)
      (P2LmainB8.L913.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L914.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨12, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨12, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L915.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨13, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨13, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L916.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨14, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨14, by decide⟩ i)
        (hx i).1)
      (dxp_917 x hx)
      (P2LmainB9.L917.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨15, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨15, by decide⟩ i)
        (hx i).1)
      (dxp_918 x hx)
      (P2LmainB9.L918.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L919.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨17, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨17, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L920.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨18, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨18, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L921.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L922.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨20, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨20, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B2.L923.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨21, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨21, by decide⟩ i)
        (hx i).1)
      (dxp_924 x hx)
      (P2LmainB9.L924.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L925.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨23, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨23, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L926.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨24, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨24, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L927.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L928.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨26, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨26, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B2.L929.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨27, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨27, by decide⟩ i)
        (hx i).1)
      (dxp_930 x hx)
      (P2LmainB9.L930.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L931.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨29, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨29, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L932.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨30, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨30, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L933.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨31, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨31, by decide⟩ i)
        (hx i).1)
      (dxp_934 x hx)
      (P2LmainB9.L934.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨32, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨32, by decide⟩ i)
        (hx i).1)
      (dxp_935 x hx)
      (P2LmainB9.L935.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L936.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨34, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨34, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L937.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨35, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨35, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L938.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨36, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨36, by decide⟩ i)
        (hx i).1)
      (dxp_939 x hx)
      (P2LmainB9.L939.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨37, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨37, by decide⟩ i)
        (hx i).1)
      (dxp_940 x hx)
      (P2LmainB9.L940.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L941.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨39, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨39, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B2.L942.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨40, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨40, by decide⟩ i)
        (hx i).1)
      (dxp_943 x hx)
      (P2LmainB9.L943.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨41, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨41, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B2.L944.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨42, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨42, by decide⟩ i)
        (hx i).1)
      (dxp_945 x hx)
      (P2LmainB9.L945.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨43, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨43, by decide⟩ i)
        (hx i).1)
      (dxp_946 x hx)
      (P2LmainB9.L946.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨44, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨44, by decide⟩ i)
        (hx i).1)
      (dxp_947 x hx)
      (P2LmainB9.L947.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨45, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨45, by decide⟩ i)
        (hx i).1)
      (dxp_948 x hx)
      (P2LmainB9.L948.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨46, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨46, by decide⟩ i)
        (hx i).1)
      (dxp_949 x hx)
      (P2LmainB9.L949.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L950.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨48, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨48, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B2.L951.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨49, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨49, by decide⟩ i)
        (hx i).1)
      (dxp_952 x hx)
      (P2LmainB9.L952.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨50, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨50, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B2.L953.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨51, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨51, by decide⟩ i)
        (hx i).1)
      (dxp_954 x hx)
      (P2LmainB9.L954.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L955.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨53, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨53, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B2.L956.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨54, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨54, by decide⟩ i)
        (hx i).1)
      (dxp_957 x hx)
      (P2LmainB9.L957.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨55, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨55, by decide⟩ i)
        (hx i).1)
      (dxp_958 x hx)
      (P2LmainB9.L958.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨56, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨56, by decide⟩ i)
        (hx i).1)
      (dxp_959 x hx)
      (P2LmainB9.L959.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L960.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨58, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨58, by decide⟩ i)
        (hx i).1)
      (dxp_961 x hx)
      (P2LmainB9.L961.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨59, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨59, by decide⟩ i)
        (hx i).1)
      (dxp_962 x hx)
      (P2LmainB9.L962.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨60, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨60, by decide⟩ i)
        (hx i).1)
      (dxp_963 x hx)
      (P2LmainB9.L963.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨61, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨61, by decide⟩ i)
        (hx i).1)
      (dxp_964 x hx)
      (P2LmainB9.L964.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨62, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨62, by decide⟩ i)
        (hx i).1)
      (dxp_965 x hx)
      (P2LmainB9.L965.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L966.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨64, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨64, by decide⟩ i)
        (hx i).1)
      (dxp_967 x hx)
      (P2LmainB9.L967.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨65, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨65, by decide⟩ i)
        (hx i).1)
      (dxp_968 x hx)
      (P2LmainB10.L968.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨66, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨66, by decide⟩ i)
        (hx i).1)
      (dxp_969 x hx)
      (P2LmainB10.L969.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨67, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨67, by decide⟩ i)
        (hx i).1)
      (dxp_970 x hx)
      (P2LmainB10.L970.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨68, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨68, by decide⟩ i)
        (hx i).1)
      (dxp_971 x hx)
      (P2LmainB10.L971.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L972.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L973.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨71, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨71, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L974.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨72, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨72, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L975.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨73, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨73, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B2.L976.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L977.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨75, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨75, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L978.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨76, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨76, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B2.L979.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L980.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨78, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨78, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L981.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨79, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨79, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L982.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨80, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨80, by decide⟩ i)
        (hx i).1)
      (dxp_983 x hx)
      (P2LmainB10.L983.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨81, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨81, by decide⟩ i)
        (hx i).1)
      (dxp_984 x hx)
      (P2LmainB10.L984.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L985.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨83, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨83, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L986.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨84, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨84, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L987.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨85, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨85, by decide⟩ i)
        (hx i).1)
      (dxp_988 x hx)
      (P2LmainB10.L988.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨86, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨86, by decide⟩ i)
        (hx i).1)
      (dxp_989 x hx)
      (P2LmainB10.L989.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L990.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨88, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨88, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L991.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨89, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨89, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L992.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L993.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨91, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨91, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B2.L994.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L995.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨93, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨93, by decide⟩ i)
        (hx i).1)
      (dxp_996 x hx)
      (P2LmainB10.L996.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨94, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨94, by decide⟩ i)
        (hx i).1)
      (dxp_997 x hx)
      (P2LmainB10.L997.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L998.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨96, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨96, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L999.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨97, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨97, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L1000.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L1001.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨99, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨99, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B2.L1002.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L1003.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨101, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨101, by decide⟩ i)
        (hx i).1)
      (dxp_1004 x hx)
      (P2LmainB10.L1004.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨102, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨102, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L1005.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨103, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨103, by decide⟩ i)
        (hx i).1)
      (dxp_1006 x hx)
      (P2LmainB10.L1006.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨104, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨104, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L1007.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L1008.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨106, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨106, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L1009.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨107, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨107, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L1010.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨108, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨108, by decide⟩ i)
        (hx i).1)
      (dxp_1011 x hx)
      (P2LmainB10.L1011.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨109, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨109, by decide⟩ i)
        (hx i).1)
      (dxp_1012 x hx)
      (P2LmainB10.L1012.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L1013.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨111, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨111, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L1014.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨112, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨112, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L1015.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨113, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨113, by decide⟩ i)
        (hx i).1)
      (dxp_1016 x hx)
      (P2LmainB10.L1016.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨114, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨114, by decide⟩ i)
        (hx i).1)
      (dxp_1017 x hx)
      (P2LmainB10.L1017.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L1018.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨116, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨116, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B2.L1019.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L1020.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨118, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨118, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B2.L1021.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨119, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨119, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B2.L1022.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨120, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨120, by decide⟩ i)
        (hx i).1)
      (dxp_1023 x hx)
      (P2LmainB10.L1023.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L1024.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨122, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨122, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B2.L1025.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨123, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨123, by decide⟩ i)
        (hx i).1)
      (dxp_1026 x hx)
      (P2LmainB10.L1026.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨124, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨124, by decide⟩ i)
        (hx i).1)
      (dxp_1027 x hx)
      (P2LmainB10.L1027.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨125, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨125, by decide⟩ i)
        (hx i).1)
      (dxp_1028 x hx)
      (P2LmainB10.L1028.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L1029.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨127, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨127, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B2.L1030.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L1031.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨129, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨129, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B2.L1032.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨130, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨130, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B2.L1033.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨131, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨131, by decide⟩ i)
        (hx i).1)
      (dxp_1034 x hx)
      (P2LmainB10.L1034.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L1035.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨133, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨133, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B2.L1036.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨134, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨134, by decide⟩ i)
        (hx i).1)
      (dxp_1037 x hx)
      (P2LmainB10.L1037.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨135, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨135, by decide⟩ i)
        (hx i).1)
      (dxp_1038 x hx)
      (P2LmainB10.L1038.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨136, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨136, by decide⟩ i)
        (hx i).1)
      (dxp_1039 x hx)
      (P2LmainB10.L1039.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L1040.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨138, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨138, by decide⟩ i)
        (hx i).1)
      (dxp_1041 x hx)
      (P2LmainB10.L1041.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨139, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨139, by decide⟩ i)
        (hx i).1)
      (dxp_1042 x hx)
      (P2LmainB11.L1042.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨140, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨140, by decide⟩ i)
        (hx i).1)
      (dxp_1043 x hx)
      (P2LmainB11.L1043.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨141, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨141, by decide⟩ i)
        (hx i).1)
      (dxp_1044 x hx)
      (P2LmainB11.L1044.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨142, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨142, by decide⟩ i)
        (hx i).1)
      (dxp_1045 x hx)
      (P2LmainB11.L1045.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L1046.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨144, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨144, by decide⟩ i)
        (hx i).1)
      (dxp_1047 x hx)
      (P2LmainB11.L1047.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨145, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨145, by decide⟩ i)
        (hx i).1)
      (dxp_1048 x hx)
      (P2LmainB11.L1048.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨146, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨146, by decide⟩ i)
        (hx i).1)
      (dxp_1049 x hx)
      (P2LmainB11.L1049.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨147, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨147, by decide⟩ i)
        (hx i).1)
      (dxp_1050 x hx)
      (P2LmainB11.L1050.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell4.leafLo ⟨148, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨148, by decide⟩ i)
        (hx i).1)
      (dxp_1051 x hx)
      (P2LmainB11.L1051.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L1052.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L1053.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)

/-- **Cell cover**: the whole cell box satisfies the cover predicate. -/
theorem cell_cover (x : Fin 6 → ℝ) (hx : (SB755.cellBox 4).mem x) :
    SB755.P x :=
  CT755Cell4.coverTree_covers (fun j => all_leaves j) x hx

end

#print axioms cell_cover

end RT755Cell4
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
