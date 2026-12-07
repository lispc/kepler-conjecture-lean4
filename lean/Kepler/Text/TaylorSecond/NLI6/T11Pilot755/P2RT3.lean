/-
P2RT3 — lane `t11-222-land-w1` (2026-12-06).

Cell 3: 267 leaves (main:67, c234:1, c126:61, c135:130, s56:8).
Per-leaf disjunct dispatch + the cell cover through `CT755Cell3.coverTree`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.DeltaXTaylor
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Disj
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc126B0
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc126B1
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc135B0
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc135B1
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc135B2
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc234B1
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB6
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB7
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB8
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Ls56B0

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot755
namespace RT755Cell3

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero toQ_lt toQ_dZero)

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section

/-- Every cell leaf box has a strictly positive lower corner. -/
theorem leafLo_pos (j : Fin 267) (i : Fin 6) :
    (0 : ℚ) < ((CT755Cell3.leafLo j i).toQ) := by
  have h : (dZero.lt (CT755Cell3.leafLo j i)) = true := by
    revert j i
    decide +kernel
  have h2 := (toQ_lt dZero (CT755Cell3.leafLo j i)).mp h
  rwa [toQ_dZero] at h2

/-- Leaf 677 (main, cell 3 pos 41): `deltaX > 0` on the leaf box. -/
theorem dxp_677 (x : Fin 6 → ℝ)
    (hx : (CT755Cell3.leafB ⟨41, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell3.leafLo ⟨41, by decide⟩ i)
      (CT755Cell3.leafHi ⟨41, by decide⟩ i))
    (fun i => halfQ (CT755Cell3.leafLo ⟨41, by decide⟩ i)
      (CT755Cell3.leafHi ⟨41, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 679 (main, cell 3 pos 43): `deltaX > 0` on the leaf box. -/
theorem dxp_679 (x : Fin 6 → ℝ)
    (hx : (CT755Cell3.leafB ⟨43, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell3.leafLo ⟨43, by decide⟩ i)
      (CT755Cell3.leafHi ⟨43, by decide⟩ i))
    (fun i => halfQ (CT755Cell3.leafLo ⟨43, by decide⟩ i)
      (CT755Cell3.leafHi ⟨43, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 681 (main, cell 3 pos 45): `deltaX > 0` on the leaf box. -/
theorem dxp_681 (x : Fin 6 → ℝ)
    (hx : (CT755Cell3.leafB ⟨45, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell3.leafLo ⟨45, by decide⟩ i)
      (CT755Cell3.leafHi ⟨45, by decide⟩ i))
    (fun i => halfQ (CT755Cell3.leafLo ⟨45, by decide⟩ i)
      (CT755Cell3.leafHi ⟨45, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 682 (main, cell 3 pos 46): `deltaX > 0` on the leaf box. -/
theorem dxp_682 (x : Fin 6 → ℝ)
    (hx : (CT755Cell3.leafB ⟨46, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell3.leafLo ⟨46, by decide⟩ i)
      (CT755Cell3.leafHi ⟨46, by decide⟩ i))
    (fun i => halfQ (CT755Cell3.leafLo ⟨46, by decide⟩ i)
      (CT755Cell3.leafHi ⟨46, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 684 (main, cell 3 pos 48): `deltaX > 0` on the leaf box. -/
theorem dxp_684 (x : Fin 6 → ℝ)
    (hx : (CT755Cell3.leafB ⟨48, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell3.leafLo ⟨48, by decide⟩ i)
      (CT755Cell3.leafHi ⟨48, by decide⟩ i))
    (fun i => halfQ (CT755Cell3.leafLo ⟨48, by decide⟩ i)
      (CT755Cell3.leafHi ⟨48, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 689 (main, cell 3 pos 53): `deltaX > 0` on the leaf box. -/
theorem dxp_689 (x : Fin 6 → ℝ)
    (hx : (CT755Cell3.leafB ⟨53, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell3.leafLo ⟨53, by decide⟩ i)
      (CT755Cell3.leafHi ⟨53, by decide⟩ i))
    (fun i => halfQ (CT755Cell3.leafLo ⟨53, by decide⟩ i)
      (CT755Cell3.leafHi ⟨53, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 691 (main, cell 3 pos 55): `deltaX > 0` on the leaf box. -/
theorem dxp_691 (x : Fin 6 → ℝ)
    (hx : (CT755Cell3.leafB ⟨55, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell3.leafLo ⟨55, by decide⟩ i)
      (CT755Cell3.leafHi ⟨55, by decide⟩ i))
    (fun i => halfQ (CT755Cell3.leafLo ⟨55, by decide⟩ i)
      (CT755Cell3.leafHi ⟨55, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 692 (main, cell 3 pos 56): `deltaX > 0` on the leaf box. -/
theorem dxp_692 (x : Fin 6 → ℝ)
    (hx : (CT755Cell3.leafB ⟨56, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell3.leafLo ⟨56, by decide⟩ i)
      (CT755Cell3.leafHi ⟨56, by decide⟩ i))
    (fun i => halfQ (CT755Cell3.leafLo ⟨56, by decide⟩ i)
      (CT755Cell3.leafHi ⟨56, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 694 (main, cell 3 pos 58): `deltaX > 0` on the leaf box. -/
theorem dxp_694 (x : Fin 6 → ℝ)
    (hx : (CT755Cell3.leafB ⟨58, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell3.leafLo ⟨58, by decide⟩ i)
      (CT755Cell3.leafHi ⟨58, by decide⟩ i))
    (fun i => halfQ (CT755Cell3.leafLo ⟨58, by decide⟩ i)
      (CT755Cell3.leafHi ⟨58, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 695 (main, cell 3 pos 59): `deltaX > 0` on the leaf box. -/
theorem dxp_695 (x : Fin 6 → ℝ)
    (hx : (CT755Cell3.leafB ⟨59, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell3.leafLo ⟨59, by decide⟩ i)
      (CT755Cell3.leafHi ⟨59, by decide⟩ i))
    (fun i => halfQ (CT755Cell3.leafLo ⟨59, by decide⟩ i)
      (CT755Cell3.leafHi ⟨59, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 697 (main, cell 3 pos 61): `deltaX > 0` on the leaf box. -/
theorem dxp_697 (x : Fin 6 → ℝ)
    (hx : (CT755Cell3.leafB ⟨61, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell3.leafLo ⟨61, by decide⟩ i)
      (CT755Cell3.leafHi ⟨61, by decide⟩ i))
    (fun i => halfQ (CT755Cell3.leafLo ⟨61, by decide⟩ i)
      (CT755Cell3.leafHi ⟨61, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 723 (main, cell 3 pos 87): `deltaX > 0` on the leaf box. -/
theorem dxp_723 (x : Fin 6 → ℝ)
    (hx : (CT755Cell3.leafB ⟨87, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell3.leafLo ⟨87, by decide⟩ i)
      (CT755Cell3.leafHi ⟨87, by decide⟩ i))
    (fun i => halfQ (CT755Cell3.leafLo ⟨87, by decide⟩ i)
      (CT755Cell3.leafHi ⟨87, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 725 (main, cell 3 pos 89): `deltaX > 0` on the leaf box. -/
theorem dxp_725 (x : Fin 6 → ℝ)
    (hx : (CT755Cell3.leafB ⟨89, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell3.leafLo ⟨89, by decide⟩ i)
      (CT755Cell3.leafHi ⟨89, by decide⟩ i))
    (fun i => halfQ (CT755Cell3.leafLo ⟨89, by decide⟩ i)
      (CT755Cell3.leafHi ⟨89, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 726 (main, cell 3 pos 90): `deltaX > 0` on the leaf box. -/
theorem dxp_726 (x : Fin 6 → ℝ)
    (hx : (CT755Cell3.leafB ⟨90, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell3.leafLo ⟨90, by decide⟩ i)
      (CT755Cell3.leafHi ⟨90, by decide⟩ i))
    (fun i => halfQ (CT755Cell3.leafLo ⟨90, by decide⟩ i)
      (CT755Cell3.leafHi ⟨90, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 727 (main, cell 3 pos 91): `deltaX > 0` on the leaf box. -/
theorem dxp_727 (x : Fin 6 → ℝ)
    (hx : (CT755Cell3.leafB ⟨91, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell3.leafLo ⟨91, by decide⟩ i)
      (CT755Cell3.leafHi ⟨91, by decide⟩ i))
    (fun i => halfQ (CT755Cell3.leafLo ⟨91, by decide⟩ i)
      (CT755Cell3.leafHi ⟨91, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 728 (main, cell 3 pos 92): `deltaX > 0` on the leaf box. -/
theorem dxp_728 (x : Fin 6 → ℝ)
    (hx : (CT755Cell3.leafB ⟨92, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell3.leafLo ⟨92, by decide⟩ i)
      (CT755Cell3.leafHi ⟨92, by decide⟩ i))
    (fun i => halfQ (CT755Cell3.leafLo ⟨92, by decide⟩ i)
      (CT755Cell3.leafHi ⟨92, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 729 (main, cell 3 pos 93): `deltaX > 0` on the leaf box. -/
theorem dxp_729 (x : Fin 6 → ℝ)
    (hx : (CT755Cell3.leafB ⟨93, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell3.leafLo ⟨93, by decide⟩ i)
      (CT755Cell3.leafHi ⟨93, by decide⟩ i))
    (fun i => halfQ (CT755Cell3.leafLo ⟨93, by decide⟩ i)
      (CT755Cell3.leafHi ⟨93, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 732 (main, cell 3 pos 96): `deltaX > 0` on the leaf box. -/
theorem dxp_732 (x : Fin 6 → ℝ)
    (hx : (CT755Cell3.leafB ⟨96, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell3.leafLo ⟨96, by decide⟩ i)
      (CT755Cell3.leafHi ⟨96, by decide⟩ i))
    (fun i => halfQ (CT755Cell3.leafLo ⟨96, by decide⟩ i)
      (CT755Cell3.leafHi ⟨96, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 733 (main, cell 3 pos 97): `deltaX > 0` on the leaf box. -/
theorem dxp_733 (x : Fin 6 → ℝ)
    (hx : (CT755Cell3.leafB ⟨97, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell3.leafLo ⟨97, by decide⟩ i)
      (CT755Cell3.leafHi ⟨97, by decide⟩ i))
    (fun i => halfQ (CT755Cell3.leafLo ⟨97, by decide⟩ i)
      (CT755Cell3.leafHi ⟨97, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 734 (main, cell 3 pos 98): `deltaX > 0` on the leaf box. -/
theorem dxp_734 (x : Fin 6 → ℝ)
    (hx : (CT755Cell3.leafB ⟨98, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell3.leafLo ⟨98, by decide⟩ i)
      (CT755Cell3.leafHi ⟨98, by decide⟩ i))
    (fun i => halfQ (CT755Cell3.leafLo ⟨98, by decide⟩ i)
      (CT755Cell3.leafHi ⟨98, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 735 (main, cell 3 pos 99): `deltaX > 0` on the leaf box. -/
theorem dxp_735 (x : Fin 6 → ℝ)
    (hx : (CT755Cell3.leafB ⟨99, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell3.leafLo ⟨99, by decide⟩ i)
      (CT755Cell3.leafHi ⟨99, by decide⟩ i))
    (fun i => halfQ (CT755Cell3.leafLo ⟨99, by decide⟩ i)
      (CT755Cell3.leafHi ⟨99, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 736 (main, cell 3 pos 100): `deltaX > 0` on the leaf box. -/
theorem dxp_736 (x : Fin 6 → ℝ)
    (hx : (CT755Cell3.leafB ⟨100, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell3.leafLo ⟨100, by decide⟩ i)
      (CT755Cell3.leafHi ⟨100, by decide⟩ i))
    (fun i => halfQ (CT755Cell3.leafLo ⟨100, by decide⟩ i)
      (CT755Cell3.leafHi ⟨100, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 738 (main, cell 3 pos 102): `deltaX > 0` on the leaf box. -/
theorem dxp_738 (x : Fin 6 → ℝ)
    (hx : (CT755Cell3.leafB ⟨102, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell3.leafLo ⟨102, by decide⟩ i)
      (CT755Cell3.leafHi ⟨102, by decide⟩ i))
    (fun i => halfQ (CT755Cell3.leafLo ⟨102, by decide⟩ i)
      (CT755Cell3.leafHi ⟨102, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 740 (main, cell 3 pos 104): `deltaX > 0` on the leaf box. -/
theorem dxp_740 (x : Fin 6 → ℝ)
    (hx : (CT755Cell3.leafB ⟨104, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell3.leafLo ⟨104, by decide⟩ i)
      (CT755Cell3.leafHi ⟨104, by decide⟩ i))
    (fun i => halfQ (CT755Cell3.leafLo ⟨104, by decide⟩ i)
      (CT755Cell3.leafHi ⟨104, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 741 (main, cell 3 pos 105): `deltaX > 0` on the leaf box. -/
theorem dxp_741 (x : Fin 6 → ℝ)
    (hx : (CT755Cell3.leafB ⟨105, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell3.leafLo ⟨105, by decide⟩ i)
      (CT755Cell3.leafHi ⟨105, by decide⟩ i))
    (fun i => halfQ (CT755Cell3.leafLo ⟨105, by decide⟩ i)
      (CT755Cell3.leafHi ⟨105, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 742 (main, cell 3 pos 106): `deltaX > 0` on the leaf box. -/
theorem dxp_742 (x : Fin 6 → ℝ)
    (hx : (CT755Cell3.leafB ⟨106, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell3.leafLo ⟨106, by decide⟩ i)
      (CT755Cell3.leafHi ⟨106, by decide⟩ i))
    (fun i => halfQ (CT755Cell3.leafLo ⟨106, by decide⟩ i)
      (CT755Cell3.leafHi ⟨106, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 743 (main, cell 3 pos 107): `deltaX > 0` on the leaf box. -/
theorem dxp_743 (x : Fin 6 → ℝ)
    (hx : (CT755Cell3.leafB ⟨107, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell3.leafLo ⟨107, by decide⟩ i)
      (CT755Cell3.leafHi ⟨107, by decide⟩ i))
    (fun i => halfQ (CT755Cell3.leafLo ⟨107, by decide⟩ i)
      (CT755Cell3.leafHi ⟨107, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 744 (main, cell 3 pos 108): `deltaX > 0` on the leaf box. -/
theorem dxp_744 (x : Fin 6 → ℝ)
    (hx : (CT755Cell3.leafB ⟨108, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell3.leafLo ⟨108, by decide⟩ i)
      (CT755Cell3.leafHi ⟨108, by decide⟩ i))
    (fun i => halfQ (CT755Cell3.leafLo ⟨108, by decide⟩ i)
      (CT755Cell3.leafHi ⟨108, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 747 (main, cell 3 pos 111): `deltaX > 0` on the leaf box. -/
theorem dxp_747 (x : Fin 6 → ℝ)
    (hx : (CT755Cell3.leafB ⟨111, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell3.leafLo ⟨111, by decide⟩ i)
      (CT755Cell3.leafHi ⟨111, by decide⟩ i))
    (fun i => halfQ (CT755Cell3.leafLo ⟨111, by decide⟩ i)
      (CT755Cell3.leafHi ⟨111, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 748 (main, cell 3 pos 112): `deltaX > 0` on the leaf box. -/
theorem dxp_748 (x : Fin 6 → ℝ)
    (hx : (CT755Cell3.leafB ⟨112, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell3.leafLo ⟨112, by decide⟩ i)
      (CT755Cell3.leafHi ⟨112, by decide⟩ i))
    (fun i => halfQ (CT755Cell3.leafLo ⟨112, by decide⟩ i)
      (CT755Cell3.leafHi ⟨112, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 749 (main, cell 3 pos 113): `deltaX > 0` on the leaf box. -/
theorem dxp_749 (x : Fin 6 → ℝ)
    (hx : (CT755Cell3.leafB ⟨113, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell3.leafLo ⟨113, by decide⟩ i)
      (CT755Cell3.leafHi ⟨113, by decide⟩ i))
    (fun i => halfQ (CT755Cell3.leafLo ⟨113, by decide⟩ i)
      (CT755Cell3.leafHi ⟨113, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 750 (main, cell 3 pos 114): `deltaX > 0` on the leaf box. -/
theorem dxp_750 (x : Fin 6 → ℝ)
    (hx : (CT755Cell3.leafB ⟨114, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell3.leafLo ⟨114, by decide⟩ i)
      (CT755Cell3.leafHi ⟨114, by decide⟩ i))
    (fun i => halfQ (CT755Cell3.leafLo ⟨114, by decide⟩ i)
      (CT755Cell3.leafHi ⟨114, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 751 (main, cell 3 pos 115): `deltaX > 0` on the leaf box. -/
theorem dxp_751 (x : Fin 6 → ℝ)
    (hx : (CT755Cell3.leafB ⟨115, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell3.leafLo ⟨115, by decide⟩ i)
      (CT755Cell3.leafHi ⟨115, by decide⟩ i))
    (fun i => halfQ (CT755Cell3.leafLo ⟨115, by decide⟩ i)
      (CT755Cell3.leafHi ⟨115, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 806 (main, cell 3 pos 170): `deltaX > 0` on the leaf box. -/
theorem dxp_806 (x : Fin 6 → ℝ)
    (hx : (CT755Cell3.leafB ⟨170, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell3.leafLo ⟨170, by decide⟩ i)
      (CT755Cell3.leafHi ⟨170, by decide⟩ i))
    (fun i => halfQ (CT755Cell3.leafLo ⟨170, by decide⟩ i)
      (CT755Cell3.leafHi ⟨170, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 808 (main, cell 3 pos 172): `deltaX > 0` on the leaf box. -/
theorem dxp_808 (x : Fin 6 → ℝ)
    (hx : (CT755Cell3.leafB ⟨172, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell3.leafLo ⟨172, by decide⟩ i)
      (CT755Cell3.leafHi ⟨172, by decide⟩ i))
    (fun i => halfQ (CT755Cell3.leafLo ⟨172, by decide⟩ i)
      (CT755Cell3.leafHi ⟨172, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 810 (main, cell 3 pos 174): `deltaX > 0` on the leaf box. -/
theorem dxp_810 (x : Fin 6 → ℝ)
    (hx : (CT755Cell3.leafB ⟨174, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell3.leafLo ⟨174, by decide⟩ i)
      (CT755Cell3.leafHi ⟨174, by decide⟩ i))
    (fun i => halfQ (CT755Cell3.leafLo ⟨174, by decide⟩ i)
      (CT755Cell3.leafHi ⟨174, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 813 (main, cell 3 pos 177): `deltaX > 0` on the leaf box. -/
theorem dxp_813 (x : Fin 6 → ℝ)
    (hx : (CT755Cell3.leafB ⟨177, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell3.leafLo ⟨177, by decide⟩ i)
      (CT755Cell3.leafHi ⟨177, by decide⟩ i))
    (fun i => halfQ (CT755Cell3.leafLo ⟨177, by decide⟩ i)
      (CT755Cell3.leafHi ⟨177, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 815 (main, cell 3 pos 179): `deltaX > 0` on the leaf box. -/
theorem dxp_815 (x : Fin 6 → ℝ)
    (hx : (CT755Cell3.leafB ⟨179, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell3.leafLo ⟨179, by decide⟩ i)
      (CT755Cell3.leafHi ⟨179, by decide⟩ i))
    (fun i => halfQ (CT755Cell3.leafLo ⟨179, by decide⟩ i)
      (CT755Cell3.leafHi ⟨179, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 817 (main, cell 3 pos 181): `deltaX > 0` on the leaf box. -/
theorem dxp_817 (x : Fin 6 → ℝ)
    (hx : (CT755Cell3.leafB ⟨181, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell3.leafLo ⟨181, by decide⟩ i)
      (CT755Cell3.leafHi ⟨181, by decide⟩ i))
    (fun i => halfQ (CT755Cell3.leafLo ⟨181, by decide⟩ i)
      (CT755Cell3.leafHi ⟨181, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 822 (main, cell 3 pos 186): `deltaX > 0` on the leaf box. -/
theorem dxp_822 (x : Fin 6 → ℝ)
    (hx : (CT755Cell3.leafB ⟨186, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell3.leafLo ⟨186, by decide⟩ i)
      (CT755Cell3.leafHi ⟨186, by decide⟩ i))
    (fun i => halfQ (CT755Cell3.leafLo ⟨186, by decide⟩ i)
      (CT755Cell3.leafHi ⟨186, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 824 (main, cell 3 pos 188): `deltaX > 0` on the leaf box. -/
theorem dxp_824 (x : Fin 6 → ℝ)
    (hx : (CT755Cell3.leafB ⟨188, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell3.leafLo ⟨188, by decide⟩ i)
      (CT755Cell3.leafHi ⟨188, by decide⟩ i))
    (fun i => halfQ (CT755Cell3.leafLo ⟨188, by decide⟩ i)
      (CT755Cell3.leafHi ⟨188, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 827 (main, cell 3 pos 191): `deltaX > 0` on the leaf box. -/
theorem dxp_827 (x : Fin 6 → ℝ)
    (hx : (CT755Cell3.leafB ⟨191, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell3.leafLo ⟨191, by decide⟩ i)
      (CT755Cell3.leafHi ⟨191, by decide⟩ i))
    (fun i => halfQ (CT755Cell3.leafLo ⟨191, by decide⟩ i)
      (CT755Cell3.leafHi ⟨191, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 830 (main, cell 3 pos 194): `deltaX > 0` on the leaf box. -/
theorem dxp_830 (x : Fin 6 → ℝ)
    (hx : (CT755Cell3.leafB ⟨194, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell3.leafLo ⟨194, by decide⟩ i)
      (CT755Cell3.leafHi ⟨194, by decide⟩ i))
    (fun i => halfQ (CT755Cell3.leafLo ⟨194, by decide⟩ i)
      (CT755Cell3.leafHi ⟨194, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 832 (main, cell 3 pos 196): `deltaX > 0` on the leaf box. -/
theorem dxp_832 (x : Fin 6 → ℝ)
    (hx : (CT755Cell3.leafB ⟨196, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell3.leafLo ⟨196, by decide⟩ i)
      (CT755Cell3.leafHi ⟨196, by decide⟩ i))
    (fun i => halfQ (CT755Cell3.leafLo ⟨196, by decide⟩ i)
      (CT755Cell3.leafHi ⟨196, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 834 (main, cell 3 pos 198): `deltaX > 0` on the leaf box. -/
theorem dxp_834 (x : Fin 6 → ℝ)
    (hx : (CT755Cell3.leafB ⟨198, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell3.leafLo ⟨198, by decide⟩ i)
      (CT755Cell3.leafHi ⟨198, by decide⟩ i))
    (fun i => halfQ (CT755Cell3.leafLo ⟨198, by decide⟩ i)
      (CT755Cell3.leafHi ⟨198, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 860 (main, cell 3 pos 224): `deltaX > 0` on the leaf box. -/
theorem dxp_860 (x : Fin 6 → ℝ)
    (hx : (CT755Cell3.leafB ⟨224, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell3.leafLo ⟨224, by decide⟩ i)
      (CT755Cell3.leafHi ⟨224, by decide⟩ i))
    (fun i => halfQ (CT755Cell3.leafLo ⟨224, by decide⟩ i)
      (CT755Cell3.leafHi ⟨224, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 862 (main, cell 3 pos 226): `deltaX > 0` on the leaf box. -/
theorem dxp_862 (x : Fin 6 → ℝ)
    (hx : (CT755Cell3.leafB ⟨226, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell3.leafLo ⟨226, by decide⟩ i)
      (CT755Cell3.leafHi ⟨226, by decide⟩ i))
    (fun i => halfQ (CT755Cell3.leafLo ⟨226, by decide⟩ i)
      (CT755Cell3.leafHi ⟨226, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 863 (main, cell 3 pos 227): `deltaX > 0` on the leaf box. -/
theorem dxp_863 (x : Fin 6 → ℝ)
    (hx : (CT755Cell3.leafB ⟨227, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell3.leafLo ⟨227, by decide⟩ i)
      (CT755Cell3.leafHi ⟨227, by decide⟩ i))
    (fun i => halfQ (CT755Cell3.leafLo ⟨227, by decide⟩ i)
      (CT755Cell3.leafHi ⟨227, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 864 (main, cell 3 pos 228): `deltaX > 0` on the leaf box. -/
theorem dxp_864 (x : Fin 6 → ℝ)
    (hx : (CT755Cell3.leafB ⟨228, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell3.leafLo ⟨228, by decide⟩ i)
      (CT755Cell3.leafHi ⟨228, by decide⟩ i))
    (fun i => halfQ (CT755Cell3.leafLo ⟨228, by decide⟩ i)
      (CT755Cell3.leafHi ⟨228, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 865 (main, cell 3 pos 229): `deltaX > 0` on the leaf box. -/
theorem dxp_865 (x : Fin 6 → ℝ)
    (hx : (CT755Cell3.leafB ⟨229, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell3.leafLo ⟨229, by decide⟩ i)
      (CT755Cell3.leafHi ⟨229, by decide⟩ i))
    (fun i => halfQ (CT755Cell3.leafLo ⟨229, by decide⟩ i)
      (CT755Cell3.leafHi ⟨229, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 866 (main, cell 3 pos 230): `deltaX > 0` on the leaf box. -/
theorem dxp_866 (x : Fin 6 → ℝ)
    (hx : (CT755Cell3.leafB ⟨230, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell3.leafLo ⟨230, by decide⟩ i)
      (CT755Cell3.leafHi ⟨230, by decide⟩ i))
    (fun i => halfQ (CT755Cell3.leafLo ⟨230, by decide⟩ i)
      (CT755Cell3.leafHi ⟨230, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 869 (main, cell 3 pos 233): `deltaX > 0` on the leaf box. -/
theorem dxp_869 (x : Fin 6 → ℝ)
    (hx : (CT755Cell3.leafB ⟨233, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell3.leafLo ⟨233, by decide⟩ i)
      (CT755Cell3.leafHi ⟨233, by decide⟩ i))
    (fun i => halfQ (CT755Cell3.leafLo ⟨233, by decide⟩ i)
      (CT755Cell3.leafHi ⟨233, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 870 (main, cell 3 pos 234): `deltaX > 0` on the leaf box. -/
theorem dxp_870 (x : Fin 6 → ℝ)
    (hx : (CT755Cell3.leafB ⟨234, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell3.leafLo ⟨234, by decide⟩ i)
      (CT755Cell3.leafHi ⟨234, by decide⟩ i))
    (fun i => halfQ (CT755Cell3.leafLo ⟨234, by decide⟩ i)
      (CT755Cell3.leafHi ⟨234, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 871 (main, cell 3 pos 235): `deltaX > 0` on the leaf box. -/
theorem dxp_871 (x : Fin 6 → ℝ)
    (hx : (CT755Cell3.leafB ⟨235, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell3.leafLo ⟨235, by decide⟩ i)
      (CT755Cell3.leafHi ⟨235, by decide⟩ i))
    (fun i => halfQ (CT755Cell3.leafLo ⟨235, by decide⟩ i)
      (CT755Cell3.leafHi ⟨235, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 872 (main, cell 3 pos 236): `deltaX > 0` on the leaf box. -/
theorem dxp_872 (x : Fin 6 → ℝ)
    (hx : (CT755Cell3.leafB ⟨236, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell3.leafLo ⟨236, by decide⟩ i)
      (CT755Cell3.leafHi ⟨236, by decide⟩ i))
    (fun i => halfQ (CT755Cell3.leafLo ⟨236, by decide⟩ i)
      (CT755Cell3.leafHi ⟨236, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 873 (main, cell 3 pos 237): `deltaX > 0` on the leaf box. -/
theorem dxp_873 (x : Fin 6 → ℝ)
    (hx : (CT755Cell3.leafB ⟨237, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell3.leafLo ⟨237, by decide⟩ i)
      (CT755Cell3.leafHi ⟨237, by decide⟩ i))
    (fun i => halfQ (CT755Cell3.leafLo ⟨237, by decide⟩ i)
      (CT755Cell3.leafHi ⟨237, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 875 (main, cell 3 pos 239): `deltaX > 0` on the leaf box. -/
theorem dxp_875 (x : Fin 6 → ℝ)
    (hx : (CT755Cell3.leafB ⟨239, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell3.leafLo ⟨239, by decide⟩ i)
      (CT755Cell3.leafHi ⟨239, by decide⟩ i))
    (fun i => halfQ (CT755Cell3.leafLo ⟨239, by decide⟩ i)
      (CT755Cell3.leafHi ⟨239, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 877 (main, cell 3 pos 241): `deltaX > 0` on the leaf box. -/
theorem dxp_877 (x : Fin 6 → ℝ)
    (hx : (CT755Cell3.leafB ⟨241, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell3.leafLo ⟨241, by decide⟩ i)
      (CT755Cell3.leafHi ⟨241, by decide⟩ i))
    (fun i => halfQ (CT755Cell3.leafLo ⟨241, by decide⟩ i)
      (CT755Cell3.leafHi ⟨241, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 878 (main, cell 3 pos 242): `deltaX > 0` on the leaf box. -/
theorem dxp_878 (x : Fin 6 → ℝ)
    (hx : (CT755Cell3.leafB ⟨242, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell3.leafLo ⟨242, by decide⟩ i)
      (CT755Cell3.leafHi ⟨242, by decide⟩ i))
    (fun i => halfQ (CT755Cell3.leafLo ⟨242, by decide⟩ i)
      (CT755Cell3.leafHi ⟨242, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 879 (main, cell 3 pos 243): `deltaX > 0` on the leaf box. -/
theorem dxp_879 (x : Fin 6 → ℝ)
    (hx : (CT755Cell3.leafB ⟨243, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell3.leafLo ⟨243, by decide⟩ i)
      (CT755Cell3.leafHi ⟨243, by decide⟩ i))
    (fun i => halfQ (CT755Cell3.leafLo ⟨243, by decide⟩ i)
      (CT755Cell3.leafHi ⟨243, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 880 (main, cell 3 pos 244): `deltaX > 0` on the leaf box. -/
theorem dxp_880 (x : Fin 6 → ℝ)
    (hx : (CT755Cell3.leafB ⟨244, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell3.leafLo ⟨244, by decide⟩ i)
      (CT755Cell3.leafHi ⟨244, by decide⟩ i))
    (fun i => halfQ (CT755Cell3.leafLo ⟨244, by decide⟩ i)
      (CT755Cell3.leafHi ⟨244, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 881 (main, cell 3 pos 245): `deltaX > 0` on the leaf box. -/
theorem dxp_881 (x : Fin 6 → ℝ)
    (hx : (CT755Cell3.leafB ⟨245, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell3.leafLo ⟨245, by decide⟩ i)
      (CT755Cell3.leafHi ⟨245, by decide⟩ i))
    (fun i => halfQ (CT755Cell3.leafLo ⟨245, by decide⟩ i)
      (CT755Cell3.leafHi ⟨245, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 884 (main, cell 3 pos 248): `deltaX > 0` on the leaf box. -/
theorem dxp_884 (x : Fin 6 → ℝ)
    (hx : (CT755Cell3.leafB ⟨248, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell3.leafLo ⟨248, by decide⟩ i)
      (CT755Cell3.leafHi ⟨248, by decide⟩ i))
    (fun i => halfQ (CT755Cell3.leafLo ⟨248, by decide⟩ i)
      (CT755Cell3.leafHi ⟨248, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 885 (main, cell 3 pos 249): `deltaX > 0` on the leaf box. -/
theorem dxp_885 (x : Fin 6 → ℝ)
    (hx : (CT755Cell3.leafB ⟨249, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell3.leafLo ⟨249, by decide⟩ i)
      (CT755Cell3.leafHi ⟨249, by decide⟩ i))
    (fun i => halfQ (CT755Cell3.leafLo ⟨249, by decide⟩ i)
      (CT755Cell3.leafHi ⟨249, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 887 (main, cell 3 pos 251): `deltaX > 0` on the leaf box. -/
theorem dxp_887 (x : Fin 6 → ℝ)
    (hx : (CT755Cell3.leafB ⟨251, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell3.leafLo ⟨251, by decide⟩ i)
      (CT755Cell3.leafHi ⟨251, by decide⟩ i))
    (fun i => halfQ (CT755Cell3.leafLo ⟨251, by decide⟩ i)
      (CT755Cell3.leafHi ⟨251, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 888 (main, cell 3 pos 252): `deltaX > 0` on the leaf box. -/
theorem dxp_888 (x : Fin 6 → ℝ)
    (hx : (CT755Cell3.leafB ⟨252, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell3.leafLo ⟨252, by decide⟩ i)
      (CT755Cell3.leafHi ⟨252, by decide⟩ i))
    (fun i => halfQ (CT755Cell3.leafLo ⟨252, by decide⟩ i)
      (CT755Cell3.leafHi ⟨252, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 889 (main, cell 3 pos 253): `deltaX > 0` on the leaf box. -/
theorem dxp_889 (x : Fin 6 → ℝ)
    (hx : (CT755Cell3.leafB ⟨253, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell3.leafLo ⟨253, by decide⟩ i)
      (CT755Cell3.leafHi ⟨253, by decide⟩ i))
    (fun i => halfQ (CT755Cell3.leafLo ⟨253, by decide⟩ i)
      (CT755Cell3.leafHi ⟨253, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- The cell leaves as one dispatch. -/
theorem all_leaves (j : Fin 267) : ∀ x : Fin 6 → ℝ,
    (CT755Cell3.leafB j).mem x → SB755.P x := by
  intro x hx
  fin_cases j
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨0, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨0, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B0.L636.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨1, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨1, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B0.L637.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨2, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨2, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B0.L638.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨3, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨3, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B0.L639.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨4, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨4, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B0.L640.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨5, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨5, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B0.L641.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨6, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨6, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B0.L642.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨7, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨7, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B0.L643.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨8, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨8, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B0.L644.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨9, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨9, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B0.L645.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨10, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨10, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B0.L646.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨11, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨11, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B0.L647.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨12, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨12, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B0.L648.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨13, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨13, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B0.L649.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨14, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨14, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B0.L650.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨15, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨15, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B0.L651.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨16, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨16, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B0.L652.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨17, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨17, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B0.L653.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨18, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨18, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B0.L654.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨19, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨19, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B0.L655.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨20, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨20, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B0.L656.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨21, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨21, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B0.L657.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨22, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨22, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B0.L658.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨23, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨23, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B0.L659.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨24, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨24, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B0.L660.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨25, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨25, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B0.L661.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨26, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨26, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B0.L662.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨27, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨27, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B0.L663.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨28, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨28, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B0.L664.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨29, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨29, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B0.L665.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨30, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨30, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B0.L666.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨31, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨31, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B0.L667.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨32, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨32, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B0.L668.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨33, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨33, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B0.L669.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨34, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨34, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B0.L670.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨35, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨35, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B0.L671.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨36, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨36, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B0.L672.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨37, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨37, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B0.L673.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨38, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨38, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B0.L674.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨39, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨39, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B0.L675.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨40, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨40, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B0.L676.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨41, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨41, by decide⟩ i)
        (hx i).1)
      (dxp_677 x hx)
      (P2LmainB6.L677.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨42, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨42, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B0.L678.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨43, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨43, by decide⟩ i)
        (hx i).1)
      (dxp_679 x hx)
      (P2LmainB6.L679.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨44, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨44, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L680.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨45, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨45, by decide⟩ i)
        (hx i).1)
      (dxp_681 x hx)
      (P2LmainB6.L681.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨46, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨46, by decide⟩ i)
        (hx i).1)
      (dxp_682 x hx)
      (P2LmainB6.L682.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨47, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨47, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L683.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨48, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨48, by decide⟩ i)
        (hx i).1)
      (dxp_684 x hx)
      (P2LmainB6.L684.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨49, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨49, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B0.L685.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨50, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨50, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B0.L686.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨51, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨51, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B0.L687.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨52, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨52, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L688.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨53, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨53, by decide⟩ i)
        (hx i).1)
      (dxp_689 x hx)
      (P2LmainB6.L689.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨54, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨54, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L690.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨55, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨55, by decide⟩ i)
        (hx i).1)
      (dxp_691 x hx)
      (P2LmainB6.L691.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨56, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨56, by decide⟩ i)
        (hx i).1)
      (dxp_692 x hx)
      (P2LmainB6.L692.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨57, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨57, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L693.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨58, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨58, by decide⟩ i)
        (hx i).1)
      (dxp_694 x hx)
      (P2LmainB6.L694.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨59, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨59, by decide⟩ i)
        (hx i).1)
      (dxp_695 x hx)
      (P2LmainB6.L695.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨60, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨60, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L696.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨61, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨61, by decide⟩ i)
        (hx i).1)
      (dxp_697 x hx)
      (P2LmainB6.L697.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨62, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨62, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B0.L698.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨63, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨63, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B0.L699.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨64, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨64, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L700.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨65, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨65, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L701.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨66, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨66, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L702.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨67, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨67, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L703.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨68, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨68, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L704.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨69, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨69, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L705.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨70, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨70, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L706.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨71, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨71, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L707.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨72, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨72, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L708.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨73, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨73, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L709.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨74, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨74, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L710.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨75, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨75, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L711.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨76, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨76, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L712.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨77, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨77, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L713.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨78, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨78, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L714.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨79, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨79, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L715.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨80, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨80, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L716.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨81, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨81, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L717.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨82, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨82, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L718.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨83, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨83, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L719.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨84, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨84, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L720.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨85, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨85, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L721.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨86, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨86, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L722.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨87, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨87, by decide⟩ i)
        (hx i).1)
      (dxp_723 x hx)
      (P2LmainB6.L723.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨88, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨88, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L724.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨89, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨89, by decide⟩ i)
        (hx i).1)
      (dxp_725 x hx)
      (P2LmainB6.L725.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨90, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨90, by decide⟩ i)
        (hx i).1)
      (dxp_726 x hx)
      (P2LmainB6.L726.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨91, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨91, by decide⟩ i)
        (hx i).1)
      (dxp_727 x hx)
      (P2LmainB6.L727.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨92, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨92, by decide⟩ i)
        (hx i).1)
      (dxp_728 x hx)
      (P2LmainB6.L728.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨93, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨93, by decide⟩ i)
        (hx i).1)
      (dxp_729 x hx)
      (P2LmainB6.L729.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨94, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨94, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B0.L730.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨95, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨95, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L731.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨96, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨96, by decide⟩ i)
        (hx i).1)
      (dxp_732 x hx)
      (P2LmainB6.L732.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨97, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨97, by decide⟩ i)
        (hx i).1)
      (dxp_733 x hx)
      (P2LmainB6.L733.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨98, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨98, by decide⟩ i)
        (hx i).1)
      (dxp_734 x hx)
      (P2LmainB7.L734.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨99, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨99, by decide⟩ i)
        (hx i).1)
      (dxp_735 x hx)
      (P2LmainB7.L735.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨100, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨100, by decide⟩ i)
        (hx i).1)
      (dxp_736 x hx)
      (P2LmainB7.L736.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨101, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨101, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L737.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨102, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨102, by decide⟩ i)
        (hx i).1)
      (dxp_738 x hx)
      (P2LmainB7.L738.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨103, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨103, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L739.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨104, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨104, by decide⟩ i)
        (hx i).1)
      (dxp_740 x hx)
      (P2LmainB7.L740.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨105, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨105, by decide⟩ i)
        (hx i).1)
      (dxp_741 x hx)
      (P2LmainB7.L741.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨106, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨106, by decide⟩ i)
        (hx i).1)
      (dxp_742 x hx)
      (P2LmainB7.L742.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨107, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨107, by decide⟩ i)
        (hx i).1)
      (dxp_743 x hx)
      (P2LmainB7.L743.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨108, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨108, by decide⟩ i)
        (hx i).1)
      (dxp_744 x hx)
      (P2LmainB7.L744.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨109, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨109, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B0.L745.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨110, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨110, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L746.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨111, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨111, by decide⟩ i)
        (hx i).1)
      (dxp_747 x hx)
      (P2LmainB7.L747.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨112, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨112, by decide⟩ i)
        (hx i).1)
      (dxp_748 x hx)
      (P2LmainB7.L748.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨113, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨113, by decide⟩ i)
        (hx i).1)
      (dxp_749 x hx)
      (P2LmainB7.L749.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨114, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨114, by decide⟩ i)
        (hx i).1)
      (dxp_750 x hx)
      (P2LmainB7.L750.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨115, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨115, by decide⟩ i)
        (hx i).1)
      (dxp_751 x hx)
      (P2LmainB7.L751.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨116, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨116, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L752.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨117, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨117, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B0.L753.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨118, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨118, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B0.L754.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨119, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨119, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B0.L755.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L756.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨121, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨121, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B0.L757.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L758.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨123, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨123, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L759.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨124, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨124, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B0.L760.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L761.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨126, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨126, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B0.L762.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L763.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨128, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨128, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L764.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨129, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨129, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L765.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨130, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨130, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B0.L766.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨131, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨131, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B0.L767.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨132, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨132, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B0.L768.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨133, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨133, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B0.L769.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨134, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨134, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B0.L770.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨135, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨135, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L771.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨136, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨136, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L772.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨137, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨137, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L773.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨138, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨138, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L774.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨139, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨139, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L775.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨140, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨140, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L776.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨141, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨141, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L777.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨142, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨142, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L778.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨143, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨143, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L779.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨144, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨144, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L780.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨145, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨145, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L781.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨146, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨146, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L782.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨147, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨147, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L783.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨148, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨148, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L784.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨149, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨149, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L785.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨150, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨150, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L786.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨151, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨151, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L787.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨152, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨152, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L788.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨153, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨153, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L789.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨154, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨154, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L790.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨155, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨155, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L791.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨156, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨156, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L792.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨157, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨157, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L793.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨158, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨158, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L794.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨159, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨159, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L795.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨160, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨160, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L796.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨161, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨161, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B1.L797.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨162, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨162, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L798.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨163, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨163, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L799.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨164, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨164, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L800.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨165, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨165, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L801.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨166, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨166, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L802.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨167, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨167, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L803.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨168, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨168, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L804.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨169, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨169, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L805.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨170, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨170, by decide⟩ i)
        (hx i).1)
      (dxp_806 x hx)
      (P2LmainB7.L806.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨171, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨171, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L807.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨172, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨172, by decide⟩ i)
        (hx i).1)
      (dxp_808 x hx)
      (P2LmainB7.L808.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨173, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨173, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L809.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨174, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨174, by decide⟩ i)
        (hx i).1)
      (dxp_810 x hx)
      (P2LmainB7.L810.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨175, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨175, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L811.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨176, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨176, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L812.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨177, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨177, by decide⟩ i)
        (hx i).1)
      (dxp_813 x hx)
      (P2LmainB7.L813.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨178, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨178, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L814.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨179, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨179, by decide⟩ i)
        (hx i).1)
      (dxp_815 x hx)
      (P2LmainB7.L815.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨180, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨180, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L816.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨181, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨181, by decide⟩ i)
        (hx i).1)
      (dxp_817 x hx)
      (P2LmainB7.L817.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨182, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨182, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L818.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨183, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨183, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L819.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨184, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨184, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L820.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨185, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨185, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L821.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨186, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨186, by decide⟩ i)
        (hx i).1)
      (dxp_822 x hx)
      (P2LmainB7.L822.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨187, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨187, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L823.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨188, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨188, by decide⟩ i)
        (hx i).1)
      (dxp_824 x hx)
      (P2LmainB7.L824.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨189, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨189, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L825.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨190, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨190, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L826.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨191, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨191, by decide⟩ i)
        (hx i).1)
      (dxp_827 x hx)
      (P2LmainB7.L827.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨192, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨192, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L828.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨193, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨193, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L829.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨194, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨194, by decide⟩ i)
        (hx i).1)
      (dxp_830 x hx)
      (P2LmainB7.L830.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨195, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨195, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L831.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨196, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨196, by decide⟩ i)
        (hx i).1)
      (dxp_832 x hx)
      (P2LmainB7.L832.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨197, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨197, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L833.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨198, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨198, by decide⟩ i)
        (hx i).1)
      (dxp_834 x hx)
      (P2LmainB8.L834.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨199, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨199, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L835.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨200, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨200, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L836.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨201, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨201, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L837.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨202, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨202, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L838.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨203, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨203, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L839.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨204, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨204, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L840.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨205, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨205, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L841.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨206, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨206, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L842.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨207, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨207, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L843.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨208, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨208, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L844.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨209, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨209, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L845.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨210, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨210, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L846.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨211, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨211, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L847.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨212, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨212, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L848.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨213, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨213, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L849.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨214, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨214, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L850.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨215, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨215, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L851.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨216, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨216, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L852.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨217, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨217, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L853.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨218, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨218, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L854.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨219, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨219, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L855.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨220, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨220, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L856.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨221, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨221, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L857.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨222, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨222, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L858.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨223, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨223, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L859.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨224, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨224, by decide⟩ i)
        (hx i).1)
      (dxp_860 x hx)
      (P2LmainB8.L860.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨225, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨225, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L861.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨226, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨226, by decide⟩ i)
        (hx i).1)
      (dxp_862 x hx)
      (P2LmainB8.L862.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨227, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨227, by decide⟩ i)
        (hx i).1)
      (dxp_863 x hx)
      (P2LmainB8.L863.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨228, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨228, by decide⟩ i)
        (hx i).1)
      (dxp_864 x hx)
      (P2LmainB8.L864.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨229, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨229, by decide⟩ i)
        (hx i).1)
      (dxp_865 x hx)
      (P2LmainB8.L865.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨230, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨230, by decide⟩ i)
        (hx i).1)
      (dxp_866 x hx)
      (P2LmainB8.L866.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨231, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨231, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L867.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨232, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨232, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L868.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨233, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨233, by decide⟩ i)
        (hx i).1)
      (dxp_869 x hx)
      (P2LmainB8.L869.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨234, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨234, by decide⟩ i)
        (hx i).1)
      (dxp_870 x hx)
      (P2LmainB8.L870.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨235, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨235, by decide⟩ i)
        (hx i).1)
      (dxp_871 x hx)
      (P2LmainB8.L871.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨236, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨236, by decide⟩ i)
        (hx i).1)
      (dxp_872 x hx)
      (P2LmainB8.L872.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨237, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨237, by decide⟩ i)
        (hx i).1)
      (dxp_873 x hx)
      (P2LmainB8.L873.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨238, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨238, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L874.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨239, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨239, by decide⟩ i)
        (hx i).1)
      (dxp_875 x hx)
      (P2LmainB8.L875.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨240, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨240, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L876.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨241, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨241, by decide⟩ i)
        (hx i).1)
      (dxp_877 x hx)
      (P2LmainB8.L877.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨242, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨242, by decide⟩ i)
        (hx i).1)
      (dxp_878 x hx)
      (P2LmainB8.L878.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨243, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨243, by decide⟩ i)
        (hx i).1)
      (dxp_879 x hx)
      (P2LmainB8.L879.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨244, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨244, by decide⟩ i)
        (hx i).1)
      (dxp_880 x hx)
      (P2LmainB8.L880.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨245, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨245, by decide⟩ i)
        (hx i).1)
      (dxp_881 x hx)
      (P2LmainB8.L881.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨246, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨246, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L882.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨247, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨247, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L883.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨248, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨248, by decide⟩ i)
        (hx i).1)
      (dxp_884 x hx)
      (P2LmainB8.L884.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨249, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨249, by decide⟩ i)
        (hx i).1)
      (dxp_885 x hx)
      (P2LmainB8.L885.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨250, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨250, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B1.L886.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨251, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨251, by decide⟩ i)
        (hx i).1)
      (dxp_887 x hx)
      (P2LmainB8.L887.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨252, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨252, by decide⟩ i)
        (hx i).1)
      (dxp_888 x hx)
      (P2LmainB8.L888.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨253, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨253, by decide⟩ i)
        (hx i).1)
      (dxp_889 x hx)
      (P2LmainB8.L889.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨254, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨254, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B2.L890.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨255, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨255, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L891.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨256, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨256, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L892.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨257, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨257, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L893.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L894.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨259, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨259, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L895.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L896.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨261, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨261, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B2.L897.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨262, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨262, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L898.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L899.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨264, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨264, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B1.L900.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L901.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell3.leafLo ⟨266, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨266, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B2.L902.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)

/-- **Cell cover**: the whole cell box satisfies the cover predicate. -/
theorem cell_cover (x : Fin 6 → ℝ) (hx : (SB755.cellBox 3).mem x) :
    SB755.P x :=
  CT755Cell3.coverTree_covers (fun j => all_leaves j) x hx

end

#print axioms cell_cover

end RT755Cell3
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
