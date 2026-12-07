/-
P2RT16 — lane `t11-222-land-w1` (2026-12-06).

Cell 16: 358 leaves (main:119, c234:5, c126:32, c135:4, s56:198).
Per-leaf disjunct dispatch + the cell cover through `CT755Cell16.coverTree`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.DeltaXTaylor
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Disj
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc126B2
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc135B8
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc234B1
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB47
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB48
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB49
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB50
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB51
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB52
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Ls56B1
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Ls56B2

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot755
namespace RT755Cell16

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero toQ_lt toQ_dZero)

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section

/-- Every cell leaf box has a strictly positive lower corner. -/
theorem leafLo_pos (j : Fin 358) (i : Fin 6) :
    (0 : ℚ) < ((CT755Cell16.leafLo j i).toQ) := by
  have h : (dZero.lt (CT755Cell16.leafLo j i)) = true := by
    revert j i
    decide +kernel
  have h2 := (toQ_lt dZero (CT755Cell16.leafLo j i)).mp h
  rwa [toQ_dZero] at h2

/-- Leaf 2733 (main, cell 16 pos 28): `deltaX > 0` on the leaf box. -/
theorem dxp_2733 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨28, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨28, by decide⟩ i)
      (CT755Cell16.leafHi ⟨28, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨28, by decide⟩ i)
      (CT755Cell16.leafHi ⟨28, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2734 (main, cell 16 pos 29): `deltaX > 0` on the leaf box. -/
theorem dxp_2734 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨29, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨29, by decide⟩ i)
      (CT755Cell16.leafHi ⟨29, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨29, by decide⟩ i)
      (CT755Cell16.leafHi ⟨29, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2739 (main, cell 16 pos 34): `deltaX > 0` on the leaf box. -/
theorem dxp_2739 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨34, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨34, by decide⟩ i)
      (CT755Cell16.leafHi ⟨34, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨34, by decide⟩ i)
      (CT755Cell16.leafHi ⟨34, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2760 (main, cell 16 pos 55): `deltaX > 0` on the leaf box. -/
theorem dxp_2760 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨55, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨55, by decide⟩ i)
      (CT755Cell16.leafHi ⟨55, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨55, by decide⟩ i)
      (CT755Cell16.leafHi ⟨55, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2764 (main, cell 16 pos 59): `deltaX > 0` on the leaf box. -/
theorem dxp_2764 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨59, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨59, by decide⟩ i)
      (CT755Cell16.leafHi ⟨59, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨59, by decide⟩ i)
      (CT755Cell16.leafHi ⟨59, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2765 (main, cell 16 pos 60): `deltaX > 0` on the leaf box. -/
theorem dxp_2765 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨60, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨60, by decide⟩ i)
      (CT755Cell16.leafHi ⟨60, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨60, by decide⟩ i)
      (CT755Cell16.leafHi ⟨60, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2766 (main, cell 16 pos 61): `deltaX > 0` on the leaf box. -/
theorem dxp_2766 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨61, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨61, by decide⟩ i)
      (CT755Cell16.leafHi ⟨61, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨61, by decide⟩ i)
      (CT755Cell16.leafHi ⟨61, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2767 (main, cell 16 pos 62): `deltaX > 0` on the leaf box. -/
theorem dxp_2767 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨62, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨62, by decide⟩ i)
      (CT755Cell16.leafHi ⟨62, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨62, by decide⟩ i)
      (CT755Cell16.leafHi ⟨62, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2768 (main, cell 16 pos 63): `deltaX > 0` on the leaf box. -/
theorem dxp_2768 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨63, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨63, by decide⟩ i)
      (CT755Cell16.leafHi ⟨63, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨63, by decide⟩ i)
      (CT755Cell16.leafHi ⟨63, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2769 (main, cell 16 pos 64): `deltaX > 0` on the leaf box. -/
theorem dxp_2769 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨64, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨64, by decide⟩ i)
      (CT755Cell16.leafHi ⟨64, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨64, by decide⟩ i)
      (CT755Cell16.leafHi ⟨64, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2770 (main, cell 16 pos 65): `deltaX > 0` on the leaf box. -/
theorem dxp_2770 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨65, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨65, by decide⟩ i)
      (CT755Cell16.leafHi ⟨65, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨65, by decide⟩ i)
      (CT755Cell16.leafHi ⟨65, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2774 (main, cell 16 pos 69): `deltaX > 0` on the leaf box. -/
theorem dxp_2774 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨69, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨69, by decide⟩ i)
      (CT755Cell16.leafHi ⟨69, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨69, by decide⟩ i)
      (CT755Cell16.leafHi ⟨69, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2775 (main, cell 16 pos 70): `deltaX > 0` on the leaf box. -/
theorem dxp_2775 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨70, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨70, by decide⟩ i)
      (CT755Cell16.leafHi ⟨70, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨70, by decide⟩ i)
      (CT755Cell16.leafHi ⟨70, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2776 (main, cell 16 pos 71): `deltaX > 0` on the leaf box. -/
theorem dxp_2776 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨71, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨71, by decide⟩ i)
      (CT755Cell16.leafHi ⟨71, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨71, by decide⟩ i)
      (CT755Cell16.leafHi ⟨71, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2777 (main, cell 16 pos 72): `deltaX > 0` on the leaf box. -/
theorem dxp_2777 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨72, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨72, by decide⟩ i)
      (CT755Cell16.leafHi ⟨72, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨72, by decide⟩ i)
      (CT755Cell16.leafHi ⟨72, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2778 (main, cell 16 pos 73): `deltaX > 0` on the leaf box. -/
theorem dxp_2778 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨73, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨73, by decide⟩ i)
      (CT755Cell16.leafHi ⟨73, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨73, by decide⟩ i)
      (CT755Cell16.leafHi ⟨73, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2779 (main, cell 16 pos 74): `deltaX > 0` on the leaf box. -/
theorem dxp_2779 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨74, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨74, by decide⟩ i)
      (CT755Cell16.leafHi ⟨74, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨74, by decide⟩ i)
      (CT755Cell16.leafHi ⟨74, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2780 (main, cell 16 pos 75): `deltaX > 0` on the leaf box. -/
theorem dxp_2780 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨75, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨75, by decide⟩ i)
      (CT755Cell16.leafHi ⟨75, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨75, by decide⟩ i)
      (CT755Cell16.leafHi ⟨75, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2788 (main, cell 16 pos 83): `deltaX > 0` on the leaf box. -/
theorem dxp_2788 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨83, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨83, by decide⟩ i)
      (CT755Cell16.leafHi ⟨83, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨83, by decide⟩ i)
      (CT755Cell16.leafHi ⟨83, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2793 (main, cell 16 pos 88): `deltaX > 0` on the leaf box. -/
theorem dxp_2793 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨88, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨88, by decide⟩ i)
      (CT755Cell16.leafHi ⟨88, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨88, by decide⟩ i)
      (CT755Cell16.leafHi ⟨88, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2794 (main, cell 16 pos 89): `deltaX > 0` on the leaf box. -/
theorem dxp_2794 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨89, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨89, by decide⟩ i)
      (CT755Cell16.leafHi ⟨89, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨89, by decide⟩ i)
      (CT755Cell16.leafHi ⟨89, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2795 (main, cell 16 pos 90): `deltaX > 0` on the leaf box. -/
theorem dxp_2795 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨90, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨90, by decide⟩ i)
      (CT755Cell16.leafHi ⟨90, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨90, by decide⟩ i)
      (CT755Cell16.leafHi ⟨90, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2796 (main, cell 16 pos 91): `deltaX > 0` on the leaf box. -/
theorem dxp_2796 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨91, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨91, by decide⟩ i)
      (CT755Cell16.leafHi ⟨91, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨91, by decide⟩ i)
      (CT755Cell16.leafHi ⟨91, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2804 (main, cell 16 pos 99): `deltaX > 0` on the leaf box. -/
theorem dxp_2804 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨99, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨99, by decide⟩ i)
      (CT755Cell16.leafHi ⟨99, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨99, by decide⟩ i)
      (CT755Cell16.leafHi ⟨99, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2811 (main, cell 16 pos 106): `deltaX > 0` on the leaf box. -/
theorem dxp_2811 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨106, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨106, by decide⟩ i)
      (CT755Cell16.leafHi ⟨106, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨106, by decide⟩ i)
      (CT755Cell16.leafHi ⟨106, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2814 (main, cell 16 pos 109): `deltaX > 0` on the leaf box. -/
theorem dxp_2814 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨109, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨109, by decide⟩ i)
      (CT755Cell16.leafHi ⟨109, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨109, by decide⟩ i)
      (CT755Cell16.leafHi ⟨109, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2817 (main, cell 16 pos 112): `deltaX > 0` on the leaf box. -/
theorem dxp_2817 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨112, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨112, by decide⟩ i)
      (CT755Cell16.leafHi ⟨112, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨112, by decide⟩ i)
      (CT755Cell16.leafHi ⟨112, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2821 (main, cell 16 pos 116): `deltaX > 0` on the leaf box. -/
theorem dxp_2821 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨116, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨116, by decide⟩ i)
      (CT755Cell16.leafHi ⟨116, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨116, by decide⟩ i)
      (CT755Cell16.leafHi ⟨116, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2822 (main, cell 16 pos 117): `deltaX > 0` on the leaf box. -/
theorem dxp_2822 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨117, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨117, by decide⟩ i)
      (CT755Cell16.leafHi ⟨117, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨117, by decide⟩ i)
      (CT755Cell16.leafHi ⟨117, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2823 (main, cell 16 pos 118): `deltaX > 0` on the leaf box. -/
theorem dxp_2823 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨118, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨118, by decide⟩ i)
      (CT755Cell16.leafHi ⟨118, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨118, by decide⟩ i)
      (CT755Cell16.leafHi ⟨118, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2824 (main, cell 16 pos 119): `deltaX > 0` on the leaf box. -/
theorem dxp_2824 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨119, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨119, by decide⟩ i)
      (CT755Cell16.leafHi ⟨119, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨119, by decide⟩ i)
      (CT755Cell16.leafHi ⟨119, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2825 (main, cell 16 pos 120): `deltaX > 0` on the leaf box. -/
theorem dxp_2825 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨120, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨120, by decide⟩ i)
      (CT755Cell16.leafHi ⟨120, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨120, by decide⟩ i)
      (CT755Cell16.leafHi ⟨120, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2829 (main, cell 16 pos 124): `deltaX > 0` on the leaf box. -/
theorem dxp_2829 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨124, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨124, by decide⟩ i)
      (CT755Cell16.leafHi ⟨124, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨124, by decide⟩ i)
      (CT755Cell16.leafHi ⟨124, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2830 (main, cell 16 pos 125): `deltaX > 0` on the leaf box. -/
theorem dxp_2830 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨125, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨125, by decide⟩ i)
      (CT755Cell16.leafHi ⟨125, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨125, by decide⟩ i)
      (CT755Cell16.leafHi ⟨125, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2831 (main, cell 16 pos 126): `deltaX > 0` on the leaf box. -/
theorem dxp_2831 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨126, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨126, by decide⟩ i)
      (CT755Cell16.leafHi ⟨126, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨126, by decide⟩ i)
      (CT755Cell16.leafHi ⟨126, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2832 (main, cell 16 pos 127): `deltaX > 0` on the leaf box. -/
theorem dxp_2832 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨127, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨127, by decide⟩ i)
      (CT755Cell16.leafHi ⟨127, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨127, by decide⟩ i)
      (CT755Cell16.leafHi ⟨127, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2833 (main, cell 16 pos 128): `deltaX > 0` on the leaf box. -/
theorem dxp_2833 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨128, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨128, by decide⟩ i)
      (CT755Cell16.leafHi ⟨128, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨128, by decide⟩ i)
      (CT755Cell16.leafHi ⟨128, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2836 (main, cell 16 pos 131): `deltaX > 0` on the leaf box. -/
theorem dxp_2836 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨131, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨131, by decide⟩ i)
      (CT755Cell16.leafHi ⟨131, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨131, by decide⟩ i)
      (CT755Cell16.leafHi ⟨131, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2837 (main, cell 16 pos 132): `deltaX > 0` on the leaf box. -/
theorem dxp_2837 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨132, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨132, by decide⟩ i)
      (CT755Cell16.leafHi ⟨132, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨132, by decide⟩ i)
      (CT755Cell16.leafHi ⟨132, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2838 (main, cell 16 pos 133): `deltaX > 0` on the leaf box. -/
theorem dxp_2838 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨133, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨133, by decide⟩ i)
      (CT755Cell16.leafHi ⟨133, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨133, by decide⟩ i)
      (CT755Cell16.leafHi ⟨133, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2839 (main, cell 16 pos 134): `deltaX > 0` on the leaf box. -/
theorem dxp_2839 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨134, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨134, by decide⟩ i)
      (CT755Cell16.leafHi ⟨134, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨134, by decide⟩ i)
      (CT755Cell16.leafHi ⟨134, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2840 (main, cell 16 pos 135): `deltaX > 0` on the leaf box. -/
theorem dxp_2840 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨135, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨135, by decide⟩ i)
      (CT755Cell16.leafHi ⟨135, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨135, by decide⟩ i)
      (CT755Cell16.leafHi ⟨135, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2841 (main, cell 16 pos 136): `deltaX > 0` on the leaf box. -/
theorem dxp_2841 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨136, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨136, by decide⟩ i)
      (CT755Cell16.leafHi ⟨136, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨136, by decide⟩ i)
      (CT755Cell16.leafHi ⟨136, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2842 (main, cell 16 pos 137): `deltaX > 0` on the leaf box. -/
theorem dxp_2842 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨137, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨137, by decide⟩ i)
      (CT755Cell16.leafHi ⟨137, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨137, by decide⟩ i)
      (CT755Cell16.leafHi ⟨137, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2843 (main, cell 16 pos 138): `deltaX > 0` on the leaf box. -/
theorem dxp_2843 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨138, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨138, by decide⟩ i)
      (CT755Cell16.leafHi ⟨138, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨138, by decide⟩ i)
      (CT755Cell16.leafHi ⟨138, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2844 (main, cell 16 pos 139): `deltaX > 0` on the leaf box. -/
theorem dxp_2844 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨139, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨139, by decide⟩ i)
      (CT755Cell16.leafHi ⟨139, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨139, by decide⟩ i)
      (CT755Cell16.leafHi ⟨139, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2847 (main, cell 16 pos 142): `deltaX > 0` on the leaf box. -/
theorem dxp_2847 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨142, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨142, by decide⟩ i)
      (CT755Cell16.leafHi ⟨142, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨142, by decide⟩ i)
      (CT755Cell16.leafHi ⟨142, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2850 (main, cell 16 pos 145): `deltaX > 0` on the leaf box. -/
theorem dxp_2850 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨145, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨145, by decide⟩ i)
      (CT755Cell16.leafHi ⟨145, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨145, by decide⟩ i)
      (CT755Cell16.leafHi ⟨145, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2851 (main, cell 16 pos 146): `deltaX > 0` on the leaf box. -/
theorem dxp_2851 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨146, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨146, by decide⟩ i)
      (CT755Cell16.leafHi ⟨146, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨146, by decide⟩ i)
      (CT755Cell16.leafHi ⟨146, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2852 (main, cell 16 pos 147): `deltaX > 0` on the leaf box. -/
theorem dxp_2852 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨147, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨147, by decide⟩ i)
      (CT755Cell16.leafHi ⟨147, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨147, by decide⟩ i)
      (CT755Cell16.leafHi ⟨147, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2853 (main, cell 16 pos 148): `deltaX > 0` on the leaf box. -/
theorem dxp_2853 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨148, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨148, by decide⟩ i)
      (CT755Cell16.leafHi ⟨148, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨148, by decide⟩ i)
      (CT755Cell16.leafHi ⟨148, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2854 (main, cell 16 pos 149): `deltaX > 0` on the leaf box. -/
theorem dxp_2854 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨149, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨149, by decide⟩ i)
      (CT755Cell16.leafHi ⟨149, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨149, by decide⟩ i)
      (CT755Cell16.leafHi ⟨149, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2855 (main, cell 16 pos 150): `deltaX > 0` on the leaf box. -/
theorem dxp_2855 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨150, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨150, by decide⟩ i)
      (CT755Cell16.leafHi ⟨150, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨150, by decide⟩ i)
      (CT755Cell16.leafHi ⟨150, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2856 (main, cell 16 pos 151): `deltaX > 0` on the leaf box. -/
theorem dxp_2856 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨151, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨151, by decide⟩ i)
      (CT755Cell16.leafHi ⟨151, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨151, by decide⟩ i)
      (CT755Cell16.leafHi ⟨151, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2859 (main, cell 16 pos 154): `deltaX > 0` on the leaf box. -/
theorem dxp_2859 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨154, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨154, by decide⟩ i)
      (CT755Cell16.leafHi ⟨154, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨154, by decide⟩ i)
      (CT755Cell16.leafHi ⟨154, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2860 (main, cell 16 pos 155): `deltaX > 0` on the leaf box. -/
theorem dxp_2860 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨155, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨155, by decide⟩ i)
      (CT755Cell16.leafHi ⟨155, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨155, by decide⟩ i)
      (CT755Cell16.leafHi ⟨155, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2861 (main, cell 16 pos 156): `deltaX > 0` on the leaf box. -/
theorem dxp_2861 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨156, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨156, by decide⟩ i)
      (CT755Cell16.leafHi ⟨156, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨156, by decide⟩ i)
      (CT755Cell16.leafHi ⟨156, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2862 (main, cell 16 pos 157): `deltaX > 0` on the leaf box. -/
theorem dxp_2862 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨157, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨157, by decide⟩ i)
      (CT755Cell16.leafHi ⟨157, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨157, by decide⟩ i)
      (CT755Cell16.leafHi ⟨157, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2865 (main, cell 16 pos 160): `deltaX > 0` on the leaf box. -/
theorem dxp_2865 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨160, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨160, by decide⟩ i)
      (CT755Cell16.leafHi ⟨160, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨160, by decide⟩ i)
      (CT755Cell16.leafHi ⟨160, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2866 (main, cell 16 pos 161): `deltaX > 0` on the leaf box. -/
theorem dxp_2866 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨161, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨161, by decide⟩ i)
      (CT755Cell16.leafHi ⟨161, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨161, by decide⟩ i)
      (CT755Cell16.leafHi ⟨161, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2867 (main, cell 16 pos 162): `deltaX > 0` on the leaf box. -/
theorem dxp_2867 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨162, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨162, by decide⟩ i)
      (CT755Cell16.leafHi ⟨162, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨162, by decide⟩ i)
      (CT755Cell16.leafHi ⟨162, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2868 (main, cell 16 pos 163): `deltaX > 0` on the leaf box. -/
theorem dxp_2868 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨163, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨163, by decide⟩ i)
      (CT755Cell16.leafHi ⟨163, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨163, by decide⟩ i)
      (CT755Cell16.leafHi ⟨163, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2907 (main, cell 16 pos 202): `deltaX > 0` on the leaf box. -/
theorem dxp_2907 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨202, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨202, by decide⟩ i)
      (CT755Cell16.leafHi ⟨202, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨202, by decide⟩ i)
      (CT755Cell16.leafHi ⟨202, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2928 (main, cell 16 pos 223): `deltaX > 0` on the leaf box. -/
theorem dxp_2928 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨223, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨223, by decide⟩ i)
      (CT755Cell16.leafHi ⟨223, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨223, by decide⟩ i)
      (CT755Cell16.leafHi ⟨223, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2929 (main, cell 16 pos 224): `deltaX > 0` on the leaf box. -/
theorem dxp_2929 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨224, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨224, by decide⟩ i)
      (CT755Cell16.leafHi ⟨224, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨224, by decide⟩ i)
      (CT755Cell16.leafHi ⟨224, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2933 (main, cell 16 pos 228): `deltaX > 0` on the leaf box. -/
theorem dxp_2933 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨228, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨228, by decide⟩ i)
      (CT755Cell16.leafHi ⟨228, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨228, by decide⟩ i)
      (CT755Cell16.leafHi ⟨228, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2934 (main, cell 16 pos 229): `deltaX > 0` on the leaf box. -/
theorem dxp_2934 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨229, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨229, by decide⟩ i)
      (CT755Cell16.leafHi ⟨229, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨229, by decide⟩ i)
      (CT755Cell16.leafHi ⟨229, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2935 (main, cell 16 pos 230): `deltaX > 0` on the leaf box. -/
theorem dxp_2935 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨230, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨230, by decide⟩ i)
      (CT755Cell16.leafHi ⟨230, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨230, by decide⟩ i)
      (CT755Cell16.leafHi ⟨230, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2936 (main, cell 16 pos 231): `deltaX > 0` on the leaf box. -/
theorem dxp_2936 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨231, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨231, by decide⟩ i)
      (CT755Cell16.leafHi ⟨231, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨231, by decide⟩ i)
      (CT755Cell16.leafHi ⟨231, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2937 (main, cell 16 pos 232): `deltaX > 0` on the leaf box. -/
theorem dxp_2937 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨232, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨232, by decide⟩ i)
      (CT755Cell16.leafHi ⟨232, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨232, by decide⟩ i)
      (CT755Cell16.leafHi ⟨232, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2938 (main, cell 16 pos 233): `deltaX > 0` on the leaf box. -/
theorem dxp_2938 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨233, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨233, by decide⟩ i)
      (CT755Cell16.leafHi ⟨233, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨233, by decide⟩ i)
      (CT755Cell16.leafHi ⟨233, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2939 (main, cell 16 pos 234): `deltaX > 0` on the leaf box. -/
theorem dxp_2939 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨234, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨234, by decide⟩ i)
      (CT755Cell16.leafHi ⟨234, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨234, by decide⟩ i)
      (CT755Cell16.leafHi ⟨234, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2947 (main, cell 16 pos 242): `deltaX > 0` on the leaf box. -/
theorem dxp_2947 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨242, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨242, by decide⟩ i)
      (CT755Cell16.leafHi ⟨242, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨242, by decide⟩ i)
      (CT755Cell16.leafHi ⟨242, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2948 (main, cell 16 pos 243): `deltaX > 0` on the leaf box. -/
theorem dxp_2948 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨243, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨243, by decide⟩ i)
      (CT755Cell16.leafHi ⟨243, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨243, by decide⟩ i)
      (CT755Cell16.leafHi ⟨243, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2949 (main, cell 16 pos 244): `deltaX > 0` on the leaf box. -/
theorem dxp_2949 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨244, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨244, by decide⟩ i)
      (CT755Cell16.leafHi ⟨244, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨244, by decide⟩ i)
      (CT755Cell16.leafHi ⟨244, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2950 (main, cell 16 pos 245): `deltaX > 0` on the leaf box. -/
theorem dxp_2950 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨245, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨245, by decide⟩ i)
      (CT755Cell16.leafHi ⟨245, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨245, by decide⟩ i)
      (CT755Cell16.leafHi ⟨245, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2951 (main, cell 16 pos 246): `deltaX > 0` on the leaf box. -/
theorem dxp_2951 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨246, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨246, by decide⟩ i)
      (CT755Cell16.leafHi ⟨246, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨246, by decide⟩ i)
      (CT755Cell16.leafHi ⟨246, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2952 (main, cell 16 pos 247): `deltaX > 0` on the leaf box. -/
theorem dxp_2952 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨247, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨247, by decide⟩ i)
      (CT755Cell16.leafHi ⟨247, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨247, by decide⟩ i)
      (CT755Cell16.leafHi ⟨247, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2975 (main, cell 16 pos 270): `deltaX > 0` on the leaf box. -/
theorem dxp_2975 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨270, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨270, by decide⟩ i)
      (CT755Cell16.leafHi ⟨270, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨270, by decide⟩ i)
      (CT755Cell16.leafHi ⟨270, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2993 (main, cell 16 pos 288): `deltaX > 0` on the leaf box. -/
theorem dxp_2993 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨288, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨288, by decide⟩ i)
      (CT755Cell16.leafHi ⟨288, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨288, by decide⟩ i)
      (CT755Cell16.leafHi ⟨288, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2994 (main, cell 16 pos 289): `deltaX > 0` on the leaf box. -/
theorem dxp_2994 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨289, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨289, by decide⟩ i)
      (CT755Cell16.leafHi ⟨289, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨289, by decide⟩ i)
      (CT755Cell16.leafHi ⟨289, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2998 (main, cell 16 pos 293): `deltaX > 0` on the leaf box. -/
theorem dxp_2998 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨293, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨293, by decide⟩ i)
      (CT755Cell16.leafHi ⟨293, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨293, by decide⟩ i)
      (CT755Cell16.leafHi ⟨293, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2999 (main, cell 16 pos 294): `deltaX > 0` on the leaf box. -/
theorem dxp_2999 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨294, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨294, by decide⟩ i)
      (CT755Cell16.leafHi ⟨294, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨294, by decide⟩ i)
      (CT755Cell16.leafHi ⟨294, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3000 (main, cell 16 pos 295): `deltaX > 0` on the leaf box. -/
theorem dxp_3000 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨295, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨295, by decide⟩ i)
      (CT755Cell16.leafHi ⟨295, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨295, by decide⟩ i)
      (CT755Cell16.leafHi ⟨295, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3001 (main, cell 16 pos 296): `deltaX > 0` on the leaf box. -/
theorem dxp_3001 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨296, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨296, by decide⟩ i)
      (CT755Cell16.leafHi ⟨296, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨296, by decide⟩ i)
      (CT755Cell16.leafHi ⟨296, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3002 (main, cell 16 pos 297): `deltaX > 0` on the leaf box. -/
theorem dxp_3002 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨297, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨297, by decide⟩ i)
      (CT755Cell16.leafHi ⟨297, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨297, by decide⟩ i)
      (CT755Cell16.leafHi ⟨297, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3003 (main, cell 16 pos 298): `deltaX > 0` on the leaf box. -/
theorem dxp_3003 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨298, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨298, by decide⟩ i)
      (CT755Cell16.leafHi ⟨298, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨298, by decide⟩ i)
      (CT755Cell16.leafHi ⟨298, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3007 (main, cell 16 pos 302): `deltaX > 0` on the leaf box. -/
theorem dxp_3007 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨302, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨302, by decide⟩ i)
      (CT755Cell16.leafHi ⟨302, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨302, by decide⟩ i)
      (CT755Cell16.leafHi ⟨302, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3008 (main, cell 16 pos 303): `deltaX > 0` on the leaf box. -/
theorem dxp_3008 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨303, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨303, by decide⟩ i)
      (CT755Cell16.leafHi ⟨303, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨303, by decide⟩ i)
      (CT755Cell16.leafHi ⟨303, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3009 (main, cell 16 pos 304): `deltaX > 0` on the leaf box. -/
theorem dxp_3009 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨304, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨304, by decide⟩ i)
      (CT755Cell16.leafHi ⟨304, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨304, by decide⟩ i)
      (CT755Cell16.leafHi ⟨304, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3010 (main, cell 16 pos 305): `deltaX > 0` on the leaf box. -/
theorem dxp_3010 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨305, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨305, by decide⟩ i)
      (CT755Cell16.leafHi ⟨305, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨305, by decide⟩ i)
      (CT755Cell16.leafHi ⟨305, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3013 (main, cell 16 pos 308): `deltaX > 0` on the leaf box. -/
theorem dxp_3013 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨308, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨308, by decide⟩ i)
      (CT755Cell16.leafHi ⟨308, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨308, by decide⟩ i)
      (CT755Cell16.leafHi ⟨308, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3014 (main, cell 16 pos 309): `deltaX > 0` on the leaf box. -/
theorem dxp_3014 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨309, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨309, by decide⟩ i)
      (CT755Cell16.leafHi ⟨309, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨309, by decide⟩ i)
      (CT755Cell16.leafHi ⟨309, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3015 (main, cell 16 pos 310): `deltaX > 0` on the leaf box. -/
theorem dxp_3015 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨310, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨310, by decide⟩ i)
      (CT755Cell16.leafHi ⟨310, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨310, by decide⟩ i)
      (CT755Cell16.leafHi ⟨310, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3022 (main, cell 16 pos 317): `deltaX > 0` on the leaf box. -/
theorem dxp_3022 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨317, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨317, by decide⟩ i)
      (CT755Cell16.leafHi ⟨317, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨317, by decide⟩ i)
      (CT755Cell16.leafHi ⟨317, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3023 (main, cell 16 pos 318): `deltaX > 0` on the leaf box. -/
theorem dxp_3023 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨318, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨318, by decide⟩ i)
      (CT755Cell16.leafHi ⟨318, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨318, by decide⟩ i)
      (CT755Cell16.leafHi ⟨318, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3024 (main, cell 16 pos 319): `deltaX > 0` on the leaf box. -/
theorem dxp_3024 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨319, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨319, by decide⟩ i)
      (CT755Cell16.leafHi ⟨319, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨319, by decide⟩ i)
      (CT755Cell16.leafHi ⟨319, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3025 (main, cell 16 pos 320): `deltaX > 0` on the leaf box. -/
theorem dxp_3025 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨320, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨320, by decide⟩ i)
      (CT755Cell16.leafHi ⟨320, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨320, by decide⟩ i)
      (CT755Cell16.leafHi ⟨320, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3026 (main, cell 16 pos 321): `deltaX > 0` on the leaf box. -/
theorem dxp_3026 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨321, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨321, by decide⟩ i)
      (CT755Cell16.leafHi ⟨321, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨321, by decide⟩ i)
      (CT755Cell16.leafHi ⟨321, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3027 (main, cell 16 pos 322): `deltaX > 0` on the leaf box. -/
theorem dxp_3027 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨322, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨322, by decide⟩ i)
      (CT755Cell16.leafHi ⟨322, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨322, by decide⟩ i)
      (CT755Cell16.leafHi ⟨322, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3028 (main, cell 16 pos 323): `deltaX > 0` on the leaf box. -/
theorem dxp_3028 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨323, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨323, by decide⟩ i)
      (CT755Cell16.leafHi ⟨323, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨323, by decide⟩ i)
      (CT755Cell16.leafHi ⟨323, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3035 (main, cell 16 pos 330): `deltaX > 0` on the leaf box. -/
theorem dxp_3035 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨330, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨330, by decide⟩ i)
      (CT755Cell16.leafHi ⟨330, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨330, by decide⟩ i)
      (CT755Cell16.leafHi ⟨330, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3036 (main, cell 16 pos 331): `deltaX > 0` on the leaf box. -/
theorem dxp_3036 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨331, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨331, by decide⟩ i)
      (CT755Cell16.leafHi ⟨331, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨331, by decide⟩ i)
      (CT755Cell16.leafHi ⟨331, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3037 (main, cell 16 pos 332): `deltaX > 0` on the leaf box. -/
theorem dxp_3037 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨332, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨332, by decide⟩ i)
      (CT755Cell16.leafHi ⟨332, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨332, by decide⟩ i)
      (CT755Cell16.leafHi ⟨332, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3040 (main, cell 16 pos 335): `deltaX > 0` on the leaf box. -/
theorem dxp_3040 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨335, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨335, by decide⟩ i)
      (CT755Cell16.leafHi ⟨335, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨335, by decide⟩ i)
      (CT755Cell16.leafHi ⟨335, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3041 (main, cell 16 pos 336): `deltaX > 0` on the leaf box. -/
theorem dxp_3041 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨336, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨336, by decide⟩ i)
      (CT755Cell16.leafHi ⟨336, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨336, by decide⟩ i)
      (CT755Cell16.leafHi ⟨336, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3044 (main, cell 16 pos 339): `deltaX > 0` on the leaf box. -/
theorem dxp_3044 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨339, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨339, by decide⟩ i)
      (CT755Cell16.leafHi ⟨339, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨339, by decide⟩ i)
      (CT755Cell16.leafHi ⟨339, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3045 (main, cell 16 pos 340): `deltaX > 0` on the leaf box. -/
theorem dxp_3045 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨340, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨340, by decide⟩ i)
      (CT755Cell16.leafHi ⟨340, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨340, by decide⟩ i)
      (CT755Cell16.leafHi ⟨340, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3046 (main, cell 16 pos 341): `deltaX > 0` on the leaf box. -/
theorem dxp_3046 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨341, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨341, by decide⟩ i)
      (CT755Cell16.leafHi ⟨341, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨341, by decide⟩ i)
      (CT755Cell16.leafHi ⟨341, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3049 (main, cell 16 pos 344): `deltaX > 0` on the leaf box. -/
theorem dxp_3049 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨344, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨344, by decide⟩ i)
      (CT755Cell16.leafHi ⟨344, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨344, by decide⟩ i)
      (CT755Cell16.leafHi ⟨344, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3050 (main, cell 16 pos 345): `deltaX > 0` on the leaf box. -/
theorem dxp_3050 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨345, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨345, by decide⟩ i)
      (CT755Cell16.leafHi ⟨345, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨345, by decide⟩ i)
      (CT755Cell16.leafHi ⟨345, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3051 (main, cell 16 pos 346): `deltaX > 0` on the leaf box. -/
theorem dxp_3051 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨346, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨346, by decide⟩ i)
      (CT755Cell16.leafHi ⟨346, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨346, by decide⟩ i)
      (CT755Cell16.leafHi ⟨346, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3052 (main, cell 16 pos 347): `deltaX > 0` on the leaf box. -/
theorem dxp_3052 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨347, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨347, by decide⟩ i)
      (CT755Cell16.leafHi ⟨347, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨347, by decide⟩ i)
      (CT755Cell16.leafHi ⟨347, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3053 (main, cell 16 pos 348): `deltaX > 0` on the leaf box. -/
theorem dxp_3053 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨348, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨348, by decide⟩ i)
      (CT755Cell16.leafHi ⟨348, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨348, by decide⟩ i)
      (CT755Cell16.leafHi ⟨348, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3056 (main, cell 16 pos 351): `deltaX > 0` on the leaf box. -/
theorem dxp_3056 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨351, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨351, by decide⟩ i)
      (CT755Cell16.leafHi ⟨351, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨351, by decide⟩ i)
      (CT755Cell16.leafHi ⟨351, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3057 (main, cell 16 pos 352): `deltaX > 0` on the leaf box. -/
theorem dxp_3057 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨352, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨352, by decide⟩ i)
      (CT755Cell16.leafHi ⟨352, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨352, by decide⟩ i)
      (CT755Cell16.leafHi ⟨352, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3058 (main, cell 16 pos 353): `deltaX > 0` on the leaf box. -/
theorem dxp_3058 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨353, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨353, by decide⟩ i)
      (CT755Cell16.leafHi ⟨353, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨353, by decide⟩ i)
      (CT755Cell16.leafHi ⟨353, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3059 (main, cell 16 pos 354): `deltaX > 0` on the leaf box. -/
theorem dxp_3059 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨354, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨354, by decide⟩ i)
      (CT755Cell16.leafHi ⟨354, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨354, by decide⟩ i)
      (CT755Cell16.leafHi ⟨354, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 3060 (main, cell 16 pos 355): `deltaX > 0` on the leaf box. -/
theorem dxp_3060 (x : Fin 6 → ℝ)
    (hx : (CT755Cell16.leafB ⟨355, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell16.leafLo ⟨355, by decide⟩ i)
      (CT755Cell16.leafHi ⟨355, by decide⟩ i))
    (fun i => halfQ (CT755Cell16.leafLo ⟨355, by decide⟩ i)
      (CT755Cell16.leafHi ⟨355, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- The cell leaves as one dispatch. -/
theorem all_leaves (j : Fin 358) : ∀ x : Fin 6 → ℝ,
    (CT755Cell16.leafB j).mem x → SB755.P x := by
  intro x hx
  fin_cases j
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2705.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2706.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨2, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨2, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L2707.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨3, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨3, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L2708.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2709.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2710.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨6, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨6, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L2711.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨7, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨7, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L2712.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2713.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2714.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨10, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨10, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L2715.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨11, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨11, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L2716.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2717.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2718.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨14, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨14, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L2719.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨15, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨15, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L2720.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2721.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2722.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨18, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨18, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L2723.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨19, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨19, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L2724.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2725.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2726.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2727.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2728.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2729.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2730.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2731.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2732.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨28, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨28, by decide⟩ i)
        (hx i).1)
      (dxp_2733 x hx)
      (P2LmainB47.L2733.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨29, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨29, by decide⟩ i)
        (hx i).1)
      (dxp_2734 x hx)
      (P2LmainB47.L2734.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2735.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2736.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2737.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2738.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨34, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨34, by decide⟩ i)
        (hx i).1)
      (dxp_2739 x hx)
      (P2LmainB47.L2739.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2740.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2741.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨37, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨37, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L2742.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨38, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨38, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L2743.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2744.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2745.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2746.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2747.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2748.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2749.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2750.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2751.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2752.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2753.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2754.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2755.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2756.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2757.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2758.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2759.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨55, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨55, by decide⟩ i)
        (hx i).1)
      (dxp_2760 x hx)
      (P2LmainB47.L2760.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2761.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2762.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨58, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨58, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L2763.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨59, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨59, by decide⟩ i)
        (hx i).1)
      (dxp_2764 x hx)
      (P2LmainB47.L2764.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨60, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨60, by decide⟩ i)
        (hx i).1)
      (dxp_2765 x hx)
      (P2LmainB48.L2765.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨61, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨61, by decide⟩ i)
        (hx i).1)
      (dxp_2766 x hx)
      (P2LmainB48.L2766.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨62, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨62, by decide⟩ i)
        (hx i).1)
      (dxp_2767 x hx)
      (P2LmainB48.L2767.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨63, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨63, by decide⟩ i)
        (hx i).1)
      (dxp_2768 x hx)
      (P2LmainB48.L2768.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨64, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨64, by decide⟩ i)
        (hx i).1)
      (dxp_2769 x hx)
      (P2LmainB48.L2769.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨65, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨65, by decide⟩ i)
        (hx i).1)
      (dxp_2770 x hx)
      (P2LmainB48.L2770.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2771.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2772.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨68, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨68, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L2773.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨69, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨69, by decide⟩ i)
        (hx i).1)
      (dxp_2774 x hx)
      (P2LmainB48.L2774.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨70, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨70, by decide⟩ i)
        (hx i).1)
      (dxp_2775 x hx)
      (P2LmainB48.L2775.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨71, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨71, by decide⟩ i)
        (hx i).1)
      (dxp_2776 x hx)
      (P2LmainB48.L2776.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨72, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨72, by decide⟩ i)
        (hx i).1)
      (dxp_2777 x hx)
      (P2LmainB48.L2777.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨73, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨73, by decide⟩ i)
        (hx i).1)
      (dxp_2778 x hx)
      (P2LmainB48.L2778.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨74, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨74, by decide⟩ i)
        (hx i).1)
      (dxp_2779 x hx)
      (P2LmainB48.L2779.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨75, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨75, by decide⟩ i)
        (hx i).1)
      (dxp_2780 x hx)
      (P2LmainB48.L2780.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2781.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2782.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨78, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨78, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L2783.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2784.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2785.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2786.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2787.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨83, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨83, by decide⟩ i)
        (hx i).1)
      (dxp_2788 x hx)
      (P2LmainB48.L2788.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2789.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2790.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2791.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2792.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨88, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨88, by decide⟩ i)
        (hx i).1)
      (dxp_2793 x hx)
      (P2LmainB48.L2793.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨89, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨89, by decide⟩ i)
        (hx i).1)
      (dxp_2794 x hx)
      (P2LmainB48.L2794.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨90, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨90, by decide⟩ i)
        (hx i).1)
      (dxp_2795 x hx)
      (P2LmainB48.L2795.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨91, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨91, by decide⟩ i)
        (hx i).1)
      (dxp_2796 x hx)
      (P2LmainB48.L2796.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2797.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2798.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨94, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨94, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L2799.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2800.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2801.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2802.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2803.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨99, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨99, by decide⟩ i)
        (hx i).1)
      (dxp_2804 x hx)
      (P2LmainB48.L2804.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2805.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2806.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2807.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2808.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2809.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2810.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨106, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨106, by decide⟩ i)
        (hx i).1)
      (dxp_2811 x hx)
      (P2LmainB48.L2811.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2812.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2813.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨109, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨109, by decide⟩ i)
        (hx i).1)
      (dxp_2814 x hx)
      (P2LmainB48.L2814.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2815.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2816.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨112, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨112, by decide⟩ i)
        (hx i).1)
      (dxp_2817 x hx)
      (P2LmainB48.L2817.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2818.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2819.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨115, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨115, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L2820.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨116, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨116, by decide⟩ i)
        (hx i).1)
      (dxp_2821 x hx)
      (P2LmainB48.L2821.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨117, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨117, by decide⟩ i)
        (hx i).1)
      (dxp_2822 x hx)
      (P2LmainB48.L2822.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨118, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨118, by decide⟩ i)
        (hx i).1)
      (dxp_2823 x hx)
      (P2LmainB48.L2823.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨119, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨119, by decide⟩ i)
        (hx i).1)
      (dxp_2824 x hx)
      (P2LmainB49.L2824.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨120, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨120, by decide⟩ i)
        (hx i).1)
      (dxp_2825 x hx)
      (P2LmainB49.L2825.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2826.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2827.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨123, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨123, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L2828.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨124, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨124, by decide⟩ i)
        (hx i).1)
      (dxp_2829 x hx)
      (P2LmainB49.L2829.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨125, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨125, by decide⟩ i)
        (hx i).1)
      (dxp_2830 x hx)
      (P2LmainB49.L2830.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨126, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨126, by decide⟩ i)
        (hx i).1)
      (dxp_2831 x hx)
      (P2LmainB49.L2831.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨127, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨127, by decide⟩ i)
        (hx i).1)
      (dxp_2832 x hx)
      (P2LmainB49.L2832.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨128, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨128, by decide⟩ i)
        (hx i).1)
      (dxp_2833 x hx)
      (P2LmainB49.L2833.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2834.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2835.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨131, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨131, by decide⟩ i)
        (hx i).1)
      (dxp_2836 x hx)
      (P2LmainB49.L2836.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨132, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨132, by decide⟩ i)
        (hx i).1)
      (dxp_2837 x hx)
      (P2LmainB49.L2837.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨133, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨133, by decide⟩ i)
        (hx i).1)
      (dxp_2838 x hx)
      (P2LmainB49.L2838.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨134, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨134, by decide⟩ i)
        (hx i).1)
      (dxp_2839 x hx)
      (P2LmainB49.L2839.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨135, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨135, by decide⟩ i)
        (hx i).1)
      (dxp_2840 x hx)
      (P2LmainB49.L2840.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨136, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨136, by decide⟩ i)
        (hx i).1)
      (dxp_2841 x hx)
      (P2LmainB49.L2841.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨137, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨137, by decide⟩ i)
        (hx i).1)
      (dxp_2842 x hx)
      (P2LmainB49.L2842.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨138, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨138, by decide⟩ i)
        (hx i).1)
      (dxp_2843 x hx)
      (P2LmainB49.L2843.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨139, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨139, by decide⟩ i)
        (hx i).1)
      (dxp_2844 x hx)
      (P2LmainB49.L2844.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2845.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2846.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨142, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨142, by decide⟩ i)
        (hx i).1)
      (dxp_2847 x hx)
      (P2LmainB49.L2847.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2848.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2849.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨145, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨145, by decide⟩ i)
        (hx i).1)
      (dxp_2850 x hx)
      (P2LmainB49.L2850.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨146, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨146, by decide⟩ i)
        (hx i).1)
      (dxp_2851 x hx)
      (P2LmainB49.L2851.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨147, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨147, by decide⟩ i)
        (hx i).1)
      (dxp_2852 x hx)
      (P2LmainB49.L2852.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨148, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨148, by decide⟩ i)
        (hx i).1)
      (dxp_2853 x hx)
      (P2LmainB49.L2853.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨149, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨149, by decide⟩ i)
        (hx i).1)
      (dxp_2854 x hx)
      (P2LmainB49.L2854.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨150, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨150, by decide⟩ i)
        (hx i).1)
      (dxp_2855 x hx)
      (P2LmainB49.L2855.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨151, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨151, by decide⟩ i)
        (hx i).1)
      (dxp_2856 x hx)
      (P2LmainB49.L2856.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2857.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2858.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨154, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨154, by decide⟩ i)
        (hx i).1)
      (dxp_2859 x hx)
      (P2LmainB49.L2859.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨155, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨155, by decide⟩ i)
        (hx i).1)
      (dxp_2860 x hx)
      (P2LmainB50.L2860.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨156, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨156, by decide⟩ i)
        (hx i).1)
      (dxp_2861 x hx)
      (P2LmainB50.L2861.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨157, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨157, by decide⟩ i)
        (hx i).1)
      (dxp_2862 x hx)
      (P2LmainB50.L2862.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2863.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2864.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨160, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨160, by decide⟩ i)
        (hx i).1)
      (dxp_2865 x hx)
      (P2LmainB50.L2865.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨161, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨161, by decide⟩ i)
        (hx i).1)
      (dxp_2866 x hx)
      (P2LmainB50.L2866.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨162, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨162, by decide⟩ i)
        (hx i).1)
      (dxp_2867 x hx)
      (P2LmainB50.L2867.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨163, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨163, by decide⟩ i)
        (hx i).1)
      (dxp_2868 x hx)
      (P2LmainB50.L2868.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2869.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2870.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2871.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2872.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨168, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨168, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L2873.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨169, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨169, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L2874.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2875.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2876.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨172, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨172, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L2877.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨173, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨173, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L2878.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2879.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2880.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨176, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨176, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L2881.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨177, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨177, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L2882.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2883.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2884.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨180, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨180, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L2885.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨181, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨181, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L2886.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2887.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2888.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨184, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨184, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L2889.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨185, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨185, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L2890.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2891.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2892.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2893.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2894.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2895.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2896.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2897.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2898.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2899.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2900.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2901.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2902.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2903.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2904.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2905.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2906.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨202, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨202, by decide⟩ i)
        (hx i).1)
      (dxp_2907 x hx)
      (P2LmainB50.L2907.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2908.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2909.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨205, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨205, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L2910.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨206, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨206, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B8.L2911.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2912.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2913.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2914.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2915.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2916.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2917.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2918.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2919.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2920.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2921.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2922.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2923.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2924.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2925.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2926.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2927.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨223, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨223, by decide⟩ i)
        (hx i).1)
      (dxp_2928 x hx)
      (P2LmainB50.L2928.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨224, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨224, by decide⟩ i)
        (hx i).1)
      (dxp_2929 x hx)
      (P2LmainB50.L2929.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2930.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2931.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨227, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨227, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L2932.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨228, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨228, by decide⟩ i)
        (hx i).1)
      (dxp_2933 x hx)
      (P2LmainB50.L2933.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨229, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨229, by decide⟩ i)
        (hx i).1)
      (dxp_2934 x hx)
      (P2LmainB50.L2934.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨230, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨230, by decide⟩ i)
        (hx i).1)
      (dxp_2935 x hx)
      (P2LmainB50.L2935.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨231, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨231, by decide⟩ i)
        (hx i).1)
      (dxp_2936 x hx)
      (P2LmainB50.L2936.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨232, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨232, by decide⟩ i)
        (hx i).1)
      (dxp_2937 x hx)
      (P2LmainB50.L2937.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨233, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨233, by decide⟩ i)
        (hx i).1)
      (dxp_2938 x hx)
      (P2LmainB50.L2938.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨234, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨234, by decide⟩ i)
        (hx i).1)
      (dxp_2939 x hx)
      (P2LmainB50.L2939.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2940.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2941.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨237, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨237, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L2942.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2943.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2944.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2945.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2946.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨242, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨242, by decide⟩ i)
        (hx i).1)
      (dxp_2947 x hx)
      (P2LmainB50.L2947.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨243, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨243, by decide⟩ i)
        (hx i).1)
      (dxp_2948 x hx)
      (P2LmainB50.L2948.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨244, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨244, by decide⟩ i)
        (hx i).1)
      (dxp_2949 x hx)
      (P2LmainB50.L2949.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨245, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨245, by decide⟩ i)
        (hx i).1)
      (dxp_2950 x hx)
      (P2LmainB50.L2950.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨246, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨246, by decide⟩ i)
        (hx i).1)
      (dxp_2951 x hx)
      (P2LmainB50.L2951.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨247, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨247, by decide⟩ i)
        (hx i).1)
      (dxp_2952 x hx)
      (P2LmainB50.L2952.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2953.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2954.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨250, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨250, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L2955.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2956.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2957.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2958.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2959.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2960.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2961.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2962.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2963.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B1.L2964.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L2965.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨261, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨261, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B1.L2966.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L2967.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L2968.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L2969.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L2970.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L2971.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L2972.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L2973.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L2974.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨270, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨270, by decide⟩ i)
        (hx i).1)
      (dxp_2975 x hx)
      (P2LmainB50.L2975.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L2976.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L2977.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨273, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨273, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L2978.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L2979.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L2980.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨276, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨276, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B1.L2981.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L2982.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L2983.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L2984.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L2985.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨281, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨281, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B1.L2986.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L2987.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L2988.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨284, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨284, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B1.L2989.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L2990.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L2991.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨287, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨287, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B1.L2992.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨288, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨288, by decide⟩ i)
        (hx i).1)
      (dxp_2993 x hx)
      (P2LmainB50.L2993.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨289, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨289, by decide⟩ i)
        (hx i).1)
      (dxp_2994 x hx)
      (P2LmainB51.L2994.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L2995.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L2996.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨292, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨292, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L2997.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨293, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨293, by decide⟩ i)
        (hx i).1)
      (dxp_2998 x hx)
      (P2LmainB51.L2998.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨294, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨294, by decide⟩ i)
        (hx i).1)
      (dxp_2999 x hx)
      (P2LmainB51.L2999.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨295, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨295, by decide⟩ i)
        (hx i).1)
      (dxp_3000 x hx)
      (P2LmainB51.L3000.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨296, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨296, by decide⟩ i)
        (hx i).1)
      (dxp_3001 x hx)
      (P2LmainB51.L3001.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨297, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨297, by decide⟩ i)
        (hx i).1)
      (dxp_3002 x hx)
      (P2LmainB51.L3002.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨298, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨298, by decide⟩ i)
        (hx i).1)
      (dxp_3003 x hx)
      (P2LmainB51.L3003.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3004.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3005.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨301, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨301, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L3006.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨302, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨302, by decide⟩ i)
        (hx i).1)
      (dxp_3007 x hx)
      (P2LmainB51.L3007.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨303, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨303, by decide⟩ i)
        (hx i).1)
      (dxp_3008 x hx)
      (P2LmainB51.L3008.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨304, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨304, by decide⟩ i)
        (hx i).1)
      (dxp_3009 x hx)
      (P2LmainB51.L3009.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨305, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨305, by decide⟩ i)
        (hx i).1)
      (dxp_3010 x hx)
      (P2LmainB51.L3010.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3011.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3012.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨308, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨308, by decide⟩ i)
        (hx i).1)
      (dxp_3013 x hx)
      (P2LmainB51.L3013.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨309, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨309, by decide⟩ i)
        (hx i).1)
      (dxp_3014 x hx)
      (P2LmainB51.L3014.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨310, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨310, by decide⟩ i)
        (hx i).1)
      (dxp_3015 x hx)
      (P2LmainB51.L3015.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3016.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3017.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3018.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3019.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3020.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3021.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨317, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨317, by decide⟩ i)
        (hx i).1)
      (dxp_3022 x hx)
      (P2LmainB51.L3022.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨318, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨318, by decide⟩ i)
        (hx i).1)
      (dxp_3023 x hx)
      (P2LmainB51.L3023.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨319, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨319, by decide⟩ i)
        (hx i).1)
      (dxp_3024 x hx)
      (P2LmainB51.L3024.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨320, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨320, by decide⟩ i)
        (hx i).1)
      (dxp_3025 x hx)
      (P2LmainB51.L3025.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨321, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨321, by decide⟩ i)
        (hx i).1)
      (dxp_3026 x hx)
      (P2LmainB51.L3026.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨322, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨322, by decide⟩ i)
        (hx i).1)
      (dxp_3027 x hx)
      (P2LmainB51.L3027.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨323, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨323, by decide⟩ i)
        (hx i).1)
      (dxp_3028 x hx)
      (P2LmainB51.L3028.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3029.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3030.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3031.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3032.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3033.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3034.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨330, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨330, by decide⟩ i)
        (hx i).1)
      (dxp_3035 x hx)
      (P2LmainB51.L3035.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨331, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨331, by decide⟩ i)
        (hx i).1)
      (dxp_3036 x hx)
      (P2LmainB51.L3036.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨332, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨332, by decide⟩ i)
        (hx i).1)
      (dxp_3037 x hx)
      (P2LmainB51.L3037.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3038.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3039.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨335, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨335, by decide⟩ i)
        (hx i).1)
      (dxp_3040 x hx)
      (P2LmainB51.L3040.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨336, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨336, by decide⟩ i)
        (hx i).1)
      (dxp_3041 x hx)
      (P2LmainB52.L3041.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3042.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3043.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨339, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨339, by decide⟩ i)
        (hx i).1)
      (dxp_3044 x hx)
      (P2LmainB52.L3044.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨340, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨340, by decide⟩ i)
        (hx i).1)
      (dxp_3045 x hx)
      (P2LmainB52.L3045.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨341, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨341, by decide⟩ i)
        (hx i).1)
      (dxp_3046 x hx)
      (P2LmainB52.L3046.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3047.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3048.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨344, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨344, by decide⟩ i)
        (hx i).1)
      (dxp_3049 x hx)
      (P2LmainB52.L3049.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨345, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨345, by decide⟩ i)
        (hx i).1)
      (dxp_3050 x hx)
      (P2LmainB52.L3050.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨346, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨346, by decide⟩ i)
        (hx i).1)
      (dxp_3051 x hx)
      (P2LmainB52.L3051.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨347, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨347, by decide⟩ i)
        (hx i).1)
      (dxp_3052 x hx)
      (P2LmainB52.L3052.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨348, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨348, by decide⟩ i)
        (hx i).1)
      (dxp_3053 x hx)
      (P2LmainB52.L3053.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3054.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3055.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨351, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨351, by decide⟩ i)
        (hx i).1)
      (dxp_3056 x hx)
      (P2LmainB52.L3056.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨352, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨352, by decide⟩ i)
        (hx i).1)
      (dxp_3057 x hx)
      (P2LmainB52.L3057.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨353, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨353, by decide⟩ i)
        (hx i).1)
      (dxp_3058 x hx)
      (P2LmainB52.L3058.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨354, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨354, by decide⟩ i)
        (hx i).1)
      (dxp_3059 x hx)
      (P2LmainB52.L3059.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell16.leafLo ⟨355, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨355, by decide⟩ i)
        (hx i).1)
      (dxp_3060 x hx)
      (P2LmainB52.L3060.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3061.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B2.L3062.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)

/-- **Cell cover**: the whole cell box satisfies the cover predicate. -/
theorem cell_cover (x : Fin 6 → ℝ) (hx : (SB755.cellBox 16).mem x) :
    SB755.P x :=
  CT755Cell16.coverTree_covers (fun j => all_leaves j) x hx

end

#print axioms cell_cover

end RT755Cell16
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
