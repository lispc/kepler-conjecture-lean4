/-
P2RT11 — lane `t11-222-land-w1` (2026-12-06).

Cell 11: 267 leaves (main:110, c126:41, c135:116).
Per-leaf disjunct dispatch + the cell cover through `CT755Cell11.coverTree`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.DeltaXTaylor
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Disj
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc126B2
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc135B5
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc135B6
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB29
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB30
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB31
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB32
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB33

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot755
namespace RT755Cell11

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero toQ_lt toQ_dZero)

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section

/-- Every cell leaf box has a strictly positive lower corner. -/
theorem leafLo_pos (j : Fin 267) (i : Fin 6) :
    (0 : ℚ) < ((CT755Cell11.leafLo j i).toQ) := by
  have h : (dZero.lt (CT755Cell11.leafLo j i)) = true := by
    revert j i
    decide +kernel
  have h2 := (toQ_lt dZero (CT755Cell11.leafLo j i)).mp h
  rwa [toQ_dZero] at h2

/-- Leaf 1921 (main, cell 11 pos 11): `deltaX > 0` on the leaf box. -/
theorem dxp_1921 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨11, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨11, by decide⟩ i)
      (CT755Cell11.leafHi ⟨11, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨11, by decide⟩ i)
      (CT755Cell11.leafHi ⟨11, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1922 (main, cell 11 pos 12): `deltaX > 0` on the leaf box. -/
theorem dxp_1922 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨12, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨12, by decide⟩ i)
      (CT755Cell11.leafHi ⟨12, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨12, by decide⟩ i)
      (CT755Cell11.leafHi ⟨12, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1923 (main, cell 11 pos 13): `deltaX > 0` on the leaf box. -/
theorem dxp_1923 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨13, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨13, by decide⟩ i)
      (CT755Cell11.leafHi ⟨13, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨13, by decide⟩ i)
      (CT755Cell11.leafHi ⟨13, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1985 (main, cell 11 pos 75): `deltaX > 0` on the leaf box. -/
theorem dxp_1985 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨75, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨75, by decide⟩ i)
      (CT755Cell11.leafHi ⟨75, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨75, by decide⟩ i)
      (CT755Cell11.leafHi ⟨75, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1988 (main, cell 11 pos 78): `deltaX > 0` on the leaf box. -/
theorem dxp_1988 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨78, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨78, by decide⟩ i)
      (CT755Cell11.leafHi ⟨78, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨78, by decide⟩ i)
      (CT755Cell11.leafHi ⟨78, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1991 (main, cell 11 pos 81): `deltaX > 0` on the leaf box. -/
theorem dxp_1991 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨81, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨81, by decide⟩ i)
      (CT755Cell11.leafHi ⟨81, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨81, by decide⟩ i)
      (CT755Cell11.leafHi ⟨81, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1992 (main, cell 11 pos 82): `deltaX > 0` on the leaf box. -/
theorem dxp_1992 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨82, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨82, by decide⟩ i)
      (CT755Cell11.leafHi ⟨82, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨82, by decide⟩ i)
      (CT755Cell11.leafHi ⟨82, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1993 (main, cell 11 pos 83): `deltaX > 0` on the leaf box. -/
theorem dxp_1993 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨83, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨83, by decide⟩ i)
      (CT755Cell11.leafHi ⟨83, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨83, by decide⟩ i)
      (CT755Cell11.leafHi ⟨83, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1994 (main, cell 11 pos 84): `deltaX > 0` on the leaf box. -/
theorem dxp_1994 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨84, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨84, by decide⟩ i)
      (CT755Cell11.leafHi ⟨84, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨84, by decide⟩ i)
      (CT755Cell11.leafHi ⟨84, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1996 (main, cell 11 pos 86): `deltaX > 0` on the leaf box. -/
theorem dxp_1996 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨86, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨86, by decide⟩ i)
      (CT755Cell11.leafHi ⟨86, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨86, by decide⟩ i)
      (CT755Cell11.leafHi ⟨86, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1997 (main, cell 11 pos 87): `deltaX > 0` on the leaf box. -/
theorem dxp_1997 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨87, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨87, by decide⟩ i)
      (CT755Cell11.leafHi ⟨87, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨87, by decide⟩ i)
      (CT755Cell11.leafHi ⟨87, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1998 (main, cell 11 pos 88): `deltaX > 0` on the leaf box. -/
theorem dxp_1998 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨88, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨88, by decide⟩ i)
      (CT755Cell11.leafHi ⟨88, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨88, by decide⟩ i)
      (CT755Cell11.leafHi ⟨88, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 1999 (main, cell 11 pos 89): `deltaX > 0` on the leaf box. -/
theorem dxp_1999 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨89, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨89, by decide⟩ i)
      (CT755Cell11.leafHi ⟨89, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨89, by decide⟩ i)
      (CT755Cell11.leafHi ⟨89, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2000 (main, cell 11 pos 90): `deltaX > 0` on the leaf box. -/
theorem dxp_2000 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨90, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨90, by decide⟩ i)
      (CT755Cell11.leafHi ⟨90, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨90, by decide⟩ i)
      (CT755Cell11.leafHi ⟨90, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2001 (main, cell 11 pos 91): `deltaX > 0` on the leaf box. -/
theorem dxp_2001 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨91, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨91, by decide⟩ i)
      (CT755Cell11.leafHi ⟨91, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨91, by decide⟩ i)
      (CT755Cell11.leafHi ⟨91, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2002 (main, cell 11 pos 92): `deltaX > 0` on the leaf box. -/
theorem dxp_2002 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨92, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨92, by decide⟩ i)
      (CT755Cell11.leafHi ⟨92, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨92, by decide⟩ i)
      (CT755Cell11.leafHi ⟨92, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2003 (main, cell 11 pos 93): `deltaX > 0` on the leaf box. -/
theorem dxp_2003 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨93, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨93, by decide⟩ i)
      (CT755Cell11.leafHi ⟨93, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨93, by decide⟩ i)
      (CT755Cell11.leafHi ⟨93, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2005 (main, cell 11 pos 95): `deltaX > 0` on the leaf box. -/
theorem dxp_2005 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨95, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨95, by decide⟩ i)
      (CT755Cell11.leafHi ⟨95, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨95, by decide⟩ i)
      (CT755Cell11.leafHi ⟨95, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2006 (main, cell 11 pos 96): `deltaX > 0` on the leaf box. -/
theorem dxp_2006 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨96, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨96, by decide⟩ i)
      (CT755Cell11.leafHi ⟨96, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨96, by decide⟩ i)
      (CT755Cell11.leafHi ⟨96, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2008 (main, cell 11 pos 98): `deltaX > 0` on the leaf box. -/
theorem dxp_2008 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨98, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨98, by decide⟩ i)
      (CT755Cell11.leafHi ⟨98, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨98, by decide⟩ i)
      (CT755Cell11.leafHi ⟨98, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2011 (main, cell 11 pos 101): `deltaX > 0` on the leaf box. -/
theorem dxp_2011 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨101, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨101, by decide⟩ i)
      (CT755Cell11.leafHi ⟨101, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨101, by decide⟩ i)
      (CT755Cell11.leafHi ⟨101, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2013 (main, cell 11 pos 103): `deltaX > 0` on the leaf box. -/
theorem dxp_2013 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨103, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨103, by decide⟩ i)
      (CT755Cell11.leafHi ⟨103, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨103, by decide⟩ i)
      (CT755Cell11.leafHi ⟨103, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2017 (main, cell 11 pos 107): `deltaX > 0` on the leaf box. -/
theorem dxp_2017 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨107, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨107, by decide⟩ i)
      (CT755Cell11.leafHi ⟨107, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨107, by decide⟩ i)
      (CT755Cell11.leafHi ⟨107, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2020 (main, cell 11 pos 110): `deltaX > 0` on the leaf box. -/
theorem dxp_2020 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨110, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨110, by decide⟩ i)
      (CT755Cell11.leafHi ⟨110, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨110, by decide⟩ i)
      (CT755Cell11.leafHi ⟨110, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2022 (main, cell 11 pos 112): `deltaX > 0` on the leaf box. -/
theorem dxp_2022 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨112, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨112, by decide⟩ i)
      (CT755Cell11.leafHi ⟨112, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨112, by decide⟩ i)
      (CT755Cell11.leafHi ⟨112, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2024 (main, cell 11 pos 114): `deltaX > 0` on the leaf box. -/
theorem dxp_2024 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨114, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨114, by decide⟩ i)
      (CT755Cell11.leafHi ⟨114, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨114, by decide⟩ i)
      (CT755Cell11.leafHi ⟨114, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2026 (main, cell 11 pos 116): `deltaX > 0` on the leaf box. -/
theorem dxp_2026 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨116, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨116, by decide⟩ i)
      (CT755Cell11.leafHi ⟨116, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨116, by decide⟩ i)
      (CT755Cell11.leafHi ⟨116, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2027 (main, cell 11 pos 117): `deltaX > 0` on the leaf box. -/
theorem dxp_2027 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨117, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨117, by decide⟩ i)
      (CT755Cell11.leafHi ⟨117, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨117, by decide⟩ i)
      (CT755Cell11.leafHi ⟨117, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2028 (main, cell 11 pos 118): `deltaX > 0` on the leaf box. -/
theorem dxp_2028 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨118, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨118, by decide⟩ i)
      (CT755Cell11.leafHi ⟨118, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨118, by decide⟩ i)
      (CT755Cell11.leafHi ⟨118, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2030 (main, cell 11 pos 120): `deltaX > 0` on the leaf box. -/
theorem dxp_2030 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨120, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨120, by decide⟩ i)
      (CT755Cell11.leafHi ⟨120, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨120, by decide⟩ i)
      (CT755Cell11.leafHi ⟨120, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2032 (main, cell 11 pos 122): `deltaX > 0` on the leaf box. -/
theorem dxp_2032 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨122, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨122, by decide⟩ i)
      (CT755Cell11.leafHi ⟨122, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨122, by decide⟩ i)
      (CT755Cell11.leafHi ⟨122, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2035 (main, cell 11 pos 125): `deltaX > 0` on the leaf box. -/
theorem dxp_2035 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨125, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨125, by decide⟩ i)
      (CT755Cell11.leafHi ⟨125, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨125, by decide⟩ i)
      (CT755Cell11.leafHi ⟨125, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2038 (main, cell 11 pos 128): `deltaX > 0` on the leaf box. -/
theorem dxp_2038 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨128, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨128, by decide⟩ i)
      (CT755Cell11.leafHi ⟨128, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨128, by decide⟩ i)
      (CT755Cell11.leafHi ⟨128, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2041 (main, cell 11 pos 131): `deltaX > 0` on the leaf box. -/
theorem dxp_2041 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨131, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨131, by decide⟩ i)
      (CT755Cell11.leafHi ⟨131, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨131, by decide⟩ i)
      (CT755Cell11.leafHi ⟨131, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2044 (main, cell 11 pos 134): `deltaX > 0` on the leaf box. -/
theorem dxp_2044 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨134, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨134, by decide⟩ i)
      (CT755Cell11.leafHi ⟨134, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨134, by decide⟩ i)
      (CT755Cell11.leafHi ⟨134, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2045 (main, cell 11 pos 135): `deltaX > 0` on the leaf box. -/
theorem dxp_2045 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨135, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨135, by decide⟩ i)
      (CT755Cell11.leafHi ⟨135, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨135, by decide⟩ i)
      (CT755Cell11.leafHi ⟨135, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2046 (main, cell 11 pos 136): `deltaX > 0` on the leaf box. -/
theorem dxp_2046 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨136, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨136, by decide⟩ i)
      (CT755Cell11.leafHi ⟨136, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨136, by decide⟩ i)
      (CT755Cell11.leafHi ⟨136, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2047 (main, cell 11 pos 137): `deltaX > 0` on the leaf box. -/
theorem dxp_2047 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨137, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨137, by decide⟩ i)
      (CT755Cell11.leafHi ⟨137, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨137, by decide⟩ i)
      (CT755Cell11.leafHi ⟨137, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2049 (main, cell 11 pos 139): `deltaX > 0` on the leaf box. -/
theorem dxp_2049 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨139, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨139, by decide⟩ i)
      (CT755Cell11.leafHi ⟨139, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨139, by decide⟩ i)
      (CT755Cell11.leafHi ⟨139, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2050 (main, cell 11 pos 140): `deltaX > 0` on the leaf box. -/
theorem dxp_2050 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨140, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨140, by decide⟩ i)
      (CT755Cell11.leafHi ⟨140, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨140, by decide⟩ i)
      (CT755Cell11.leafHi ⟨140, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2051 (main, cell 11 pos 141): `deltaX > 0` on the leaf box. -/
theorem dxp_2051 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨141, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨141, by decide⟩ i)
      (CT755Cell11.leafHi ⟨141, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨141, by decide⟩ i)
      (CT755Cell11.leafHi ⟨141, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2052 (main, cell 11 pos 142): `deltaX > 0` on the leaf box. -/
theorem dxp_2052 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨142, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨142, by decide⟩ i)
      (CT755Cell11.leafHi ⟨142, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨142, by decide⟩ i)
      (CT755Cell11.leafHi ⟨142, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2053 (main, cell 11 pos 143): `deltaX > 0` on the leaf box. -/
theorem dxp_2053 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨143, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨143, by decide⟩ i)
      (CT755Cell11.leafHi ⟨143, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨143, by decide⟩ i)
      (CT755Cell11.leafHi ⟨143, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2054 (main, cell 11 pos 144): `deltaX > 0` on the leaf box. -/
theorem dxp_2054 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨144, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨144, by decide⟩ i)
      (CT755Cell11.leafHi ⟨144, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨144, by decide⟩ i)
      (CT755Cell11.leafHi ⟨144, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2055 (main, cell 11 pos 145): `deltaX > 0` on the leaf box. -/
theorem dxp_2055 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨145, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨145, by decide⟩ i)
      (CT755Cell11.leafHi ⟨145, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨145, by decide⟩ i)
      (CT755Cell11.leafHi ⟨145, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2056 (main, cell 11 pos 146): `deltaX > 0` on the leaf box. -/
theorem dxp_2056 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨146, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨146, by decide⟩ i)
      (CT755Cell11.leafHi ⟨146, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨146, by decide⟩ i)
      (CT755Cell11.leafHi ⟨146, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2057 (main, cell 11 pos 147): `deltaX > 0` on the leaf box. -/
theorem dxp_2057 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨147, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨147, by decide⟩ i)
      (CT755Cell11.leafHi ⟨147, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨147, by decide⟩ i)
      (CT755Cell11.leafHi ⟨147, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2058 (main, cell 11 pos 148): `deltaX > 0` on the leaf box. -/
theorem dxp_2058 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨148, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨148, by decide⟩ i)
      (CT755Cell11.leafHi ⟨148, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨148, by decide⟩ i)
      (CT755Cell11.leafHi ⟨148, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2060 (main, cell 11 pos 150): `deltaX > 0` on the leaf box. -/
theorem dxp_2060 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨150, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨150, by decide⟩ i)
      (CT755Cell11.leafHi ⟨150, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨150, by decide⟩ i)
      (CT755Cell11.leafHi ⟨150, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2061 (main, cell 11 pos 151): `deltaX > 0` on the leaf box. -/
theorem dxp_2061 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨151, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨151, by decide⟩ i)
      (CT755Cell11.leafHi ⟨151, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨151, by decide⟩ i)
      (CT755Cell11.leafHi ⟨151, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2062 (main, cell 11 pos 152): `deltaX > 0` on the leaf box. -/
theorem dxp_2062 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨152, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨152, by decide⟩ i)
      (CT755Cell11.leafHi ⟨152, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨152, by decide⟩ i)
      (CT755Cell11.leafHi ⟨152, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2064 (main, cell 11 pos 154): `deltaX > 0` on the leaf box. -/
theorem dxp_2064 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨154, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨154, by decide⟩ i)
      (CT755Cell11.leafHi ⟨154, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨154, by decide⟩ i)
      (CT755Cell11.leafHi ⟨154, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2068 (main, cell 11 pos 158): `deltaX > 0` on the leaf box. -/
theorem dxp_2068 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨158, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨158, by decide⟩ i)
      (CT755Cell11.leafHi ⟨158, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨158, by decide⟩ i)
      (CT755Cell11.leafHi ⟨158, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2071 (main, cell 11 pos 161): `deltaX > 0` on the leaf box. -/
theorem dxp_2071 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨161, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨161, by decide⟩ i)
      (CT755Cell11.leafHi ⟨161, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨161, by decide⟩ i)
      (CT755Cell11.leafHi ⟨161, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2075 (main, cell 11 pos 165): `deltaX > 0` on the leaf box. -/
theorem dxp_2075 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨165, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨165, by decide⟩ i)
      (CT755Cell11.leafHi ⟨165, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨165, by decide⟩ i)
      (CT755Cell11.leafHi ⟨165, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2078 (main, cell 11 pos 168): `deltaX > 0` on the leaf box. -/
theorem dxp_2078 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨168, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨168, by decide⟩ i)
      (CT755Cell11.leafHi ⟨168, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨168, by decide⟩ i)
      (CT755Cell11.leafHi ⟨168, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2080 (main, cell 11 pos 170): `deltaX > 0` on the leaf box. -/
theorem dxp_2080 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨170, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨170, by decide⟩ i)
      (CT755Cell11.leafHi ⟨170, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨170, by decide⟩ i)
      (CT755Cell11.leafHi ⟨170, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2082 (main, cell 11 pos 172): `deltaX > 0` on the leaf box. -/
theorem dxp_2082 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨172, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨172, by decide⟩ i)
      (CT755Cell11.leafHi ⟨172, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨172, by decide⟩ i)
      (CT755Cell11.leafHi ⟨172, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2084 (main, cell 11 pos 174): `deltaX > 0` on the leaf box. -/
theorem dxp_2084 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨174, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨174, by decide⟩ i)
      (CT755Cell11.leafHi ⟨174, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨174, by decide⟩ i)
      (CT755Cell11.leafHi ⟨174, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2085 (main, cell 11 pos 175): `deltaX > 0` on the leaf box. -/
theorem dxp_2085 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨175, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨175, by decide⟩ i)
      (CT755Cell11.leafHi ⟨175, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨175, by decide⟩ i)
      (CT755Cell11.leafHi ⟨175, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2086 (main, cell 11 pos 176): `deltaX > 0` on the leaf box. -/
theorem dxp_2086 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨176, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨176, by decide⟩ i)
      (CT755Cell11.leafHi ⟨176, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨176, by decide⟩ i)
      (CT755Cell11.leafHi ⟨176, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2087 (main, cell 11 pos 177): `deltaX > 0` on the leaf box. -/
theorem dxp_2087 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨177, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨177, by decide⟩ i)
      (CT755Cell11.leafHi ⟨177, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨177, by decide⟩ i)
      (CT755Cell11.leafHi ⟨177, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2089 (main, cell 11 pos 179): `deltaX > 0` on the leaf box. -/
theorem dxp_2089 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨179, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨179, by decide⟩ i)
      (CT755Cell11.leafHi ⟨179, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨179, by decide⟩ i)
      (CT755Cell11.leafHi ⟨179, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2092 (main, cell 11 pos 182): `deltaX > 0` on the leaf box. -/
theorem dxp_2092 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨182, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨182, by decide⟩ i)
      (CT755Cell11.leafHi ⟨182, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨182, by decide⟩ i)
      (CT755Cell11.leafHi ⟨182, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2095 (main, cell 11 pos 185): `deltaX > 0` on the leaf box. -/
theorem dxp_2095 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨185, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨185, by decide⟩ i)
      (CT755Cell11.leafHi ⟨185, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨185, by decide⟩ i)
      (CT755Cell11.leafHi ⟨185, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2098 (main, cell 11 pos 188): `deltaX > 0` on the leaf box. -/
theorem dxp_2098 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨188, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨188, by decide⟩ i)
      (CT755Cell11.leafHi ⟨188, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨188, by decide⟩ i)
      (CT755Cell11.leafHi ⟨188, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2100 (main, cell 11 pos 190): `deltaX > 0` on the leaf box. -/
theorem dxp_2100 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨190, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨190, by decide⟩ i)
      (CT755Cell11.leafHi ⟨190, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨190, by decide⟩ i)
      (CT755Cell11.leafHi ⟨190, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2104 (main, cell 11 pos 194): `deltaX > 0` on the leaf box. -/
theorem dxp_2104 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨194, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨194, by decide⟩ i)
      (CT755Cell11.leafHi ⟨194, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨194, by decide⟩ i)
      (CT755Cell11.leafHi ⟨194, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2105 (main, cell 11 pos 195): `deltaX > 0` on the leaf box. -/
theorem dxp_2105 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨195, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨195, by decide⟩ i)
      (CT755Cell11.leafHi ⟨195, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨195, by decide⟩ i)
      (CT755Cell11.leafHi ⟨195, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2107 (main, cell 11 pos 197): `deltaX > 0` on the leaf box. -/
theorem dxp_2107 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨197, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨197, by decide⟩ i)
      (CT755Cell11.leafHi ⟨197, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨197, by decide⟩ i)
      (CT755Cell11.leafHi ⟨197, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2111 (main, cell 11 pos 201): `deltaX > 0` on the leaf box. -/
theorem dxp_2111 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨201, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨201, by decide⟩ i)
      (CT755Cell11.leafHi ⟨201, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨201, by decide⟩ i)
      (CT755Cell11.leafHi ⟨201, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2112 (main, cell 11 pos 202): `deltaX > 0` on the leaf box. -/
theorem dxp_2112 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨202, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨202, by decide⟩ i)
      (CT755Cell11.leafHi ⟨202, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨202, by decide⟩ i)
      (CT755Cell11.leafHi ⟨202, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2114 (main, cell 11 pos 204): `deltaX > 0` on the leaf box. -/
theorem dxp_2114 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨204, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨204, by decide⟩ i)
      (CT755Cell11.leafHi ⟨204, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨204, by decide⟩ i)
      (CT755Cell11.leafHi ⟨204, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2118 (main, cell 11 pos 208): `deltaX > 0` on the leaf box. -/
theorem dxp_2118 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨208, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨208, by decide⟩ i)
      (CT755Cell11.leafHi ⟨208, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨208, by decide⟩ i)
      (CT755Cell11.leafHi ⟨208, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2119 (main, cell 11 pos 209): `deltaX > 0` on the leaf box. -/
theorem dxp_2119 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨209, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨209, by decide⟩ i)
      (CT755Cell11.leafHi ⟨209, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨209, by decide⟩ i)
      (CT755Cell11.leafHi ⟨209, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2120 (main, cell 11 pos 210): `deltaX > 0` on the leaf box. -/
theorem dxp_2120 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨210, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨210, by decide⟩ i)
      (CT755Cell11.leafHi ⟨210, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨210, by decide⟩ i)
      (CT755Cell11.leafHi ⟨210, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2122 (main, cell 11 pos 212): `deltaX > 0` on the leaf box. -/
theorem dxp_2122 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨212, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨212, by decide⟩ i)
      (CT755Cell11.leafHi ⟨212, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨212, by decide⟩ i)
      (CT755Cell11.leafHi ⟨212, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2125 (main, cell 11 pos 215): `deltaX > 0` on the leaf box. -/
theorem dxp_2125 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨215, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨215, by decide⟩ i)
      (CT755Cell11.leafHi ⟨215, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨215, by decide⟩ i)
      (CT755Cell11.leafHi ⟨215, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2127 (main, cell 11 pos 217): `deltaX > 0` on the leaf box. -/
theorem dxp_2127 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨217, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨217, by decide⟩ i)
      (CT755Cell11.leafHi ⟨217, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨217, by decide⟩ i)
      (CT755Cell11.leafHi ⟨217, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2129 (main, cell 11 pos 219): `deltaX > 0` on the leaf box. -/
theorem dxp_2129 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨219, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨219, by decide⟩ i)
      (CT755Cell11.leafHi ⟨219, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨219, by decide⟩ i)
      (CT755Cell11.leafHi ⟨219, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2130 (main, cell 11 pos 220): `deltaX > 0` on the leaf box. -/
theorem dxp_2130 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨220, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨220, by decide⟩ i)
      (CT755Cell11.leafHi ⟨220, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨220, by decide⟩ i)
      (CT755Cell11.leafHi ⟨220, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2131 (main, cell 11 pos 221): `deltaX > 0` on the leaf box. -/
theorem dxp_2131 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨221, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨221, by decide⟩ i)
      (CT755Cell11.leafHi ⟨221, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨221, by decide⟩ i)
      (CT755Cell11.leafHi ⟨221, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2132 (main, cell 11 pos 222): `deltaX > 0` on the leaf box. -/
theorem dxp_2132 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨222, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨222, by decide⟩ i)
      (CT755Cell11.leafHi ⟨222, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨222, by decide⟩ i)
      (CT755Cell11.leafHi ⟨222, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2134 (main, cell 11 pos 224): `deltaX > 0` on the leaf box. -/
theorem dxp_2134 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨224, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨224, by decide⟩ i)
      (CT755Cell11.leafHi ⟨224, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨224, by decide⟩ i)
      (CT755Cell11.leafHi ⟨224, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2136 (main, cell 11 pos 226): `deltaX > 0` on the leaf box. -/
theorem dxp_2136 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨226, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨226, by decide⟩ i)
      (CT755Cell11.leafHi ⟨226, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨226, by decide⟩ i)
      (CT755Cell11.leafHi ⟨226, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2138 (main, cell 11 pos 228): `deltaX > 0` on the leaf box. -/
theorem dxp_2138 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨228, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨228, by decide⟩ i)
      (CT755Cell11.leafHi ⟨228, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨228, by decide⟩ i)
      (CT755Cell11.leafHi ⟨228, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2139 (main, cell 11 pos 229): `deltaX > 0` on the leaf box. -/
theorem dxp_2139 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨229, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨229, by decide⟩ i)
      (CT755Cell11.leafHi ⟨229, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨229, by decide⟩ i)
      (CT755Cell11.leafHi ⟨229, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2141 (main, cell 11 pos 231): `deltaX > 0` on the leaf box. -/
theorem dxp_2141 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨231, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨231, by decide⟩ i)
      (CT755Cell11.leafHi ⟨231, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨231, by decide⟩ i)
      (CT755Cell11.leafHi ⟨231, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2143 (main, cell 11 pos 233): `deltaX > 0` on the leaf box. -/
theorem dxp_2143 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨233, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨233, by decide⟩ i)
      (CT755Cell11.leafHi ⟨233, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨233, by decide⟩ i)
      (CT755Cell11.leafHi ⟨233, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2144 (main, cell 11 pos 234): `deltaX > 0` on the leaf box. -/
theorem dxp_2144 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨234, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨234, by decide⟩ i)
      (CT755Cell11.leafHi ⟨234, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨234, by decide⟩ i)
      (CT755Cell11.leafHi ⟨234, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2145 (main, cell 11 pos 235): `deltaX > 0` on the leaf box. -/
theorem dxp_2145 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨235, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨235, by decide⟩ i)
      (CT755Cell11.leafHi ⟨235, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨235, by decide⟩ i)
      (CT755Cell11.leafHi ⟨235, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2146 (main, cell 11 pos 236): `deltaX > 0` on the leaf box. -/
theorem dxp_2146 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨236, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨236, by decide⟩ i)
      (CT755Cell11.leafHi ⟨236, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨236, by decide⟩ i)
      (CT755Cell11.leafHi ⟨236, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2148 (main, cell 11 pos 238): `deltaX > 0` on the leaf box. -/
theorem dxp_2148 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨238, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨238, by decide⟩ i)
      (CT755Cell11.leafHi ⟨238, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨238, by decide⟩ i)
      (CT755Cell11.leafHi ⟨238, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2150 (main, cell 11 pos 240): `deltaX > 0` on the leaf box. -/
theorem dxp_2150 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨240, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨240, by decide⟩ i)
      (CT755Cell11.leafHi ⟨240, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨240, by decide⟩ i)
      (CT755Cell11.leafHi ⟨240, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2152 (main, cell 11 pos 242): `deltaX > 0` on the leaf box. -/
theorem dxp_2152 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨242, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨242, by decide⟩ i)
      (CT755Cell11.leafHi ⟨242, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨242, by decide⟩ i)
      (CT755Cell11.leafHi ⟨242, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2154 (main, cell 11 pos 244): `deltaX > 0` on the leaf box. -/
theorem dxp_2154 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨244, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨244, by decide⟩ i)
      (CT755Cell11.leafHi ⟨244, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨244, by decide⟩ i)
      (CT755Cell11.leafHi ⟨244, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2156 (main, cell 11 pos 246): `deltaX > 0` on the leaf box. -/
theorem dxp_2156 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨246, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨246, by decide⟩ i)
      (CT755Cell11.leafHi ⟨246, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨246, by decide⟩ i)
      (CT755Cell11.leafHi ⟨246, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2157 (main, cell 11 pos 247): `deltaX > 0` on the leaf box. -/
theorem dxp_2157 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨247, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨247, by decide⟩ i)
      (CT755Cell11.leafHi ⟨247, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨247, by decide⟩ i)
      (CT755Cell11.leafHi ⟨247, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2158 (main, cell 11 pos 248): `deltaX > 0` on the leaf box. -/
theorem dxp_2158 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨248, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨248, by decide⟩ i)
      (CT755Cell11.leafHi ⟨248, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨248, by decide⟩ i)
      (CT755Cell11.leafHi ⟨248, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2160 (main, cell 11 pos 250): `deltaX > 0` on the leaf box. -/
theorem dxp_2160 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨250, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨250, by decide⟩ i)
      (CT755Cell11.leafHi ⟨250, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨250, by decide⟩ i)
      (CT755Cell11.leafHi ⟨250, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2162 (main, cell 11 pos 252): `deltaX > 0` on the leaf box. -/
theorem dxp_2162 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨252, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨252, by decide⟩ i)
      (CT755Cell11.leafHi ⟨252, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨252, by decide⟩ i)
      (CT755Cell11.leafHi ⟨252, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2164 (main, cell 11 pos 254): `deltaX > 0` on the leaf box. -/
theorem dxp_2164 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨254, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨254, by decide⟩ i)
      (CT755Cell11.leafHi ⟨254, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨254, by decide⟩ i)
      (CT755Cell11.leafHi ⟨254, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2165 (main, cell 11 pos 255): `deltaX > 0` on the leaf box. -/
theorem dxp_2165 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨255, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨255, by decide⟩ i)
      (CT755Cell11.leafHi ⟨255, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨255, by decide⟩ i)
      (CT755Cell11.leafHi ⟨255, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2167 (main, cell 11 pos 257): `deltaX > 0` on the leaf box. -/
theorem dxp_2167 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨257, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨257, by decide⟩ i)
      (CT755Cell11.leafHi ⟨257, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨257, by decide⟩ i)
      (CT755Cell11.leafHi ⟨257, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2169 (main, cell 11 pos 259): `deltaX > 0` on the leaf box. -/
theorem dxp_2169 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨259, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨259, by decide⟩ i)
      (CT755Cell11.leafHi ⟨259, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨259, by decide⟩ i)
      (CT755Cell11.leafHi ⟨259, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2170 (main, cell 11 pos 260): `deltaX > 0` on the leaf box. -/
theorem dxp_2170 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨260, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨260, by decide⟩ i)
      (CT755Cell11.leafHi ⟨260, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨260, by decide⟩ i)
      (CT755Cell11.leafHi ⟨260, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2171 (main, cell 11 pos 261): `deltaX > 0` on the leaf box. -/
theorem dxp_2171 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨261, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨261, by decide⟩ i)
      (CT755Cell11.leafHi ⟨261, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨261, by decide⟩ i)
      (CT755Cell11.leafHi ⟨261, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2172 (main, cell 11 pos 262): `deltaX > 0` on the leaf box. -/
theorem dxp_2172 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨262, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨262, by decide⟩ i)
      (CT755Cell11.leafHi ⟨262, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨262, by decide⟩ i)
      (CT755Cell11.leafHi ⟨262, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2174 (main, cell 11 pos 264): `deltaX > 0` on the leaf box. -/
theorem dxp_2174 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨264, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨264, by decide⟩ i)
      (CT755Cell11.leafHi ⟨264, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨264, by decide⟩ i)
      (CT755Cell11.leafHi ⟨264, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 2176 (main, cell 11 pos 266): `deltaX > 0` on the leaf box. -/
theorem dxp_2176 (x : Fin 6 → ℝ)
    (hx : (CT755Cell11.leafB ⟨266, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell11.leafLo ⟨266, by decide⟩ i)
      (CT755Cell11.leafHi ⟨266, by decide⟩ i))
    (fun i => halfQ (CT755Cell11.leafLo ⟨266, by decide⟩ i)
      (CT755Cell11.leafHi ⟨266, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- The cell leaves as one dispatch. -/
theorem all_leaves (j : Fin 267) : ∀ x : Fin 6 → ℝ,
    (CT755Cell11.leafB j).mem x → SB755.P x := by
  intro x hx
  fin_cases j
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨0, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨0, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B5.L1910.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨1, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨1, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B5.L1911.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨2, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨2, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B5.L1912.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨3, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨3, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B5.L1913.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨4, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨4, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B5.L1914.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨5, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨5, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B5.L1915.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨6, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨6, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B5.L1916.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨7, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨7, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B5.L1917.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨8, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨8, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B5.L1918.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨9, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨9, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B5.L1919.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨10, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨10, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B5.L1920.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨11, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨11, by decide⟩ i)
        (hx i).1)
      (dxp_1921 x hx)
      (P2LmainB29.L1921.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨12, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨12, by decide⟩ i)
        (hx i).1)
      (dxp_1922 x hx)
      (P2LmainB29.L1922.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨13, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨13, by decide⟩ i)
        (hx i).1)
      (dxp_1923 x hx)
      (P2LmainB29.L1923.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨14, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨14, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B5.L1924.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨15, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨15, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B5.L1925.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨16, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨16, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B5.L1926.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨17, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨17, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B5.L1927.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨18, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨18, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B5.L1928.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨19, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨19, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L1929.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨20, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨20, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B5.L1930.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨21, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨21, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L1931.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨22, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨22, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L1932.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨23, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨23, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B5.L1933.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨24, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨24, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L1934.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨25, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨25, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B5.L1935.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨26, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨26, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B5.L1936.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨27, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨27, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B5.L1937.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨28, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨28, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B5.L1938.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨29, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨29, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B5.L1939.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨30, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨30, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B5.L1940.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨31, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨31, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B5.L1941.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨32, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨32, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B5.L1942.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨33, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨33, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B5.L1943.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨34, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨34, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B5.L1944.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨35, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨35, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B5.L1945.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨36, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨36, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B5.L1946.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨37, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨37, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B5.L1947.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨38, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨38, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B5.L1948.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨39, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨39, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B5.L1949.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨40, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨40, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B5.L1950.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨41, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨41, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B5.L1951.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨42, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨42, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B5.L1952.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨43, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨43, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B5.L1953.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨44, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨44, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B5.L1954.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨45, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨45, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B5.L1955.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨46, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨46, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B5.L1956.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨47, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨47, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B5.L1957.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨48, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨48, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B5.L1958.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨49, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨49, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B5.L1959.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨50, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨50, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B5.L1960.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨51, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨51, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B5.L1961.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨52, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨52, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B5.L1962.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨53, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨53, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B5.L1963.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨54, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨54, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B5.L1964.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨55, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨55, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B5.L1965.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨56, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨56, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B5.L1966.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨57, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨57, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L1967.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨58, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨58, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B5.L1968.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨59, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨59, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L1969.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨60, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨60, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L1970.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨61, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨61, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B5.L1971.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨62, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨62, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L1972.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨63, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨63, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B5.L1973.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨64, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨64, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B5.L1974.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨65, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨65, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B5.L1975.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨66, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨66, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B5.L1976.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨67, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨67, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B5.L1977.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨68, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨68, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B5.L1978.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨69, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨69, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B5.L1979.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨70, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨70, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B5.L1980.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨71, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨71, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B5.L1981.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨72, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨72, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B5.L1982.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨73, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨73, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B5.L1983.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨74, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨74, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L1984.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨75, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨75, by decide⟩ i)
        (hx i).1)
      (dxp_1985 x hx)
      (P2LmainB29.L1985.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨76, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨76, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L1986.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨77, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨77, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L1987.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨78, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨78, by decide⟩ i)
        (hx i).1)
      (dxp_1988 x hx)
      (P2LmainB29.L1988.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨79, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨79, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L1989.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨80, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨80, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B5.L1990.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨81, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨81, by decide⟩ i)
        (hx i).1)
      (dxp_1991 x hx)
      (P2LmainB29.L1991.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨82, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨82, by decide⟩ i)
        (hx i).1)
      (dxp_1992 x hx)
      (P2LmainB29.L1992.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨83, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨83, by decide⟩ i)
        (hx i).1)
      (dxp_1993 x hx)
      (P2LmainB29.L1993.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨84, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨84, by decide⟩ i)
        (hx i).1)
      (dxp_1994 x hx)
      (P2LmainB29.L1994.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨85, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨85, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B5.L1995.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨86, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨86, by decide⟩ i)
        (hx i).1)
      (dxp_1996 x hx)
      (P2LmainB29.L1996.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨87, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨87, by decide⟩ i)
        (hx i).1)
      (dxp_1997 x hx)
      (P2LmainB29.L1997.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨88, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨88, by decide⟩ i)
        (hx i).1)
      (dxp_1998 x hx)
      (P2LmainB29.L1998.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨89, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨89, by decide⟩ i)
        (hx i).1)
      (dxp_1999 x hx)
      (P2LmainB29.L1999.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨90, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨90, by decide⟩ i)
        (hx i).1)
      (dxp_2000 x hx)
      (P2LmainB29.L2000.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨91, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨91, by decide⟩ i)
        (hx i).1)
      (dxp_2001 x hx)
      (P2LmainB29.L2001.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨92, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨92, by decide⟩ i)
        (hx i).1)
      (dxp_2002 x hx)
      (P2LmainB29.L2002.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨93, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨93, by decide⟩ i)
        (hx i).1)
      (dxp_2003 x hx)
      (P2LmainB29.L2003.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨94, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨94, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B5.L2004.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨95, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨95, by decide⟩ i)
        (hx i).1)
      (dxp_2005 x hx)
      (P2LmainB29.L2005.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨96, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨96, by decide⟩ i)
        (hx i).1)
      (dxp_2006 x hx)
      (P2LmainB29.L2006.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨97, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨97, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B5.L2007.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨98, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨98, by decide⟩ i)
        (hx i).1)
      (dxp_2008 x hx)
      (P2LmainB29.L2008.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨99, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨99, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L2009.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨100, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨100, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B5.L2010.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨101, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨101, by decide⟩ i)
        (hx i).1)
      (dxp_2011 x hx)
      (P2LmainB29.L2011.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨102, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨102, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L2012.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨103, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨103, by decide⟩ i)
        (hx i).1)
      (dxp_2013 x hx)
      (P2LmainB29.L2013.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨104, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨104, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L2014.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨105, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨105, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B5.L2015.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨106, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨106, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L2016.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨107, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨107, by decide⟩ i)
        (hx i).1)
      (dxp_2017 x hx)
      (P2LmainB29.L2017.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨108, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨108, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L2018.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨109, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨109, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L2019.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨110, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨110, by decide⟩ i)
        (hx i).1)
      (dxp_2020 x hx)
      (P2LmainB30.L2020.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨111, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨111, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L2021.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨112, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨112, by decide⟩ i)
        (hx i).1)
      (dxp_2022 x hx)
      (P2LmainB30.L2022.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨113, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨113, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L2023.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨114, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨114, by decide⟩ i)
        (hx i).1)
      (dxp_2024 x hx)
      (P2LmainB30.L2024.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨115, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨115, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L2025.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨116, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨116, by decide⟩ i)
        (hx i).1)
      (dxp_2026 x hx)
      (P2LmainB30.L2026.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨117, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨117, by decide⟩ i)
        (hx i).1)
      (dxp_2027 x hx)
      (P2LmainB30.L2027.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨118, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨118, by decide⟩ i)
        (hx i).1)
      (dxp_2028 x hx)
      (P2LmainB30.L2028.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨119, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨119, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B5.L2029.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨120, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨120, by decide⟩ i)
        (hx i).1)
      (dxp_2030 x hx)
      (P2LmainB30.L2030.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨121, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨121, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L2031.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨122, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨122, by decide⟩ i)
        (hx i).1)
      (dxp_2032 x hx)
      (P2LmainB30.L2032.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨123, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨123, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L2033.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨124, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨124, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B5.L2034.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨125, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨125, by decide⟩ i)
        (hx i).1)
      (dxp_2035 x hx)
      (P2LmainB30.L2035.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨126, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨126, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B5.L2036.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨127, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨127, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L2037.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨128, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨128, by decide⟩ i)
        (hx i).1)
      (dxp_2038 x hx)
      (P2LmainB30.L2038.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨129, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨129, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L2039.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨130, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨130, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L2040.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨131, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨131, by decide⟩ i)
        (hx i).1)
      (dxp_2041 x hx)
      (P2LmainB30.L2041.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨132, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨132, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L2042.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨133, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨133, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B5.L2043.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨134, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨134, by decide⟩ i)
        (hx i).1)
      (dxp_2044 x hx)
      (P2LmainB30.L2044.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨135, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨135, by decide⟩ i)
        (hx i).1)
      (dxp_2045 x hx)
      (P2LmainB30.L2045.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨136, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨136, by decide⟩ i)
        (hx i).1)
      (dxp_2046 x hx)
      (P2LmainB30.L2046.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨137, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨137, by decide⟩ i)
        (hx i).1)
      (dxp_2047 x hx)
      (P2LmainB30.L2047.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨138, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨138, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B5.L2048.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨139, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨139, by decide⟩ i)
        (hx i).1)
      (dxp_2049 x hx)
      (P2LmainB30.L2049.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨140, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨140, by decide⟩ i)
        (hx i).1)
      (dxp_2050 x hx)
      (P2LmainB30.L2050.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨141, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨141, by decide⟩ i)
        (hx i).1)
      (dxp_2051 x hx)
      (P2LmainB30.L2051.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨142, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨142, by decide⟩ i)
        (hx i).1)
      (dxp_2052 x hx)
      (P2LmainB30.L2052.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨143, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨143, by decide⟩ i)
        (hx i).1)
      (dxp_2053 x hx)
      (P2LmainB30.L2053.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨144, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨144, by decide⟩ i)
        (hx i).1)
      (dxp_2054 x hx)
      (P2LmainB30.L2054.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨145, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨145, by decide⟩ i)
        (hx i).1)
      (dxp_2055 x hx)
      (P2LmainB30.L2055.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨146, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨146, by decide⟩ i)
        (hx i).1)
      (dxp_2056 x hx)
      (P2LmainB30.L2056.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨147, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨147, by decide⟩ i)
        (hx i).1)
      (dxp_2057 x hx)
      (P2LmainB30.L2057.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨148, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨148, by decide⟩ i)
        (hx i).1)
      (dxp_2058 x hx)
      (P2LmainB30.L2058.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨149, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨149, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B5.L2059.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨150, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨150, by decide⟩ i)
        (hx i).1)
      (dxp_2060 x hx)
      (P2LmainB31.L2060.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨151, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨151, by decide⟩ i)
        (hx i).1)
      (dxp_2061 x hx)
      (P2LmainB31.L2061.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨152, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨152, by decide⟩ i)
        (hx i).1)
      (dxp_2062 x hx)
      (P2LmainB31.L2062.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨153, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨153, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B6.L2063.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨154, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨154, by decide⟩ i)
        (hx i).1)
      (dxp_2064 x hx)
      (P2LmainB31.L2064.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨155, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨155, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L2065.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨156, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨156, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B6.L2066.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨157, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨157, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L2067.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨158, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨158, by decide⟩ i)
        (hx i).1)
      (dxp_2068 x hx)
      (P2LmainB31.L2068.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨159, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨159, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L2069.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨160, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨160, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L2070.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨161, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨161, by decide⟩ i)
        (hx i).1)
      (dxp_2071 x hx)
      (P2LmainB31.L2071.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨162, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨162, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L2072.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨163, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨163, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B6.L2073.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨164, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨164, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L2074.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨165, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨165, by decide⟩ i)
        (hx i).1)
      (dxp_2075 x hx)
      (P2LmainB31.L2075.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨166, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨166, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L2076.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨167, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨167, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L2077.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨168, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨168, by decide⟩ i)
        (hx i).1)
      (dxp_2078 x hx)
      (P2LmainB31.L2078.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨169, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨169, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L2079.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨170, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨170, by decide⟩ i)
        (hx i).1)
      (dxp_2080 x hx)
      (P2LmainB31.L2080.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨171, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨171, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L2081.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨172, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨172, by decide⟩ i)
        (hx i).1)
      (dxp_2082 x hx)
      (P2LmainB31.L2082.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨173, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨173, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L2083.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨174, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨174, by decide⟩ i)
        (hx i).1)
      (dxp_2084 x hx)
      (P2LmainB31.L2084.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨175, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨175, by decide⟩ i)
        (hx i).1)
      (dxp_2085 x hx)
      (P2LmainB31.L2085.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨176, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨176, by decide⟩ i)
        (hx i).1)
      (dxp_2086 x hx)
      (P2LmainB31.L2086.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨177, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨177, by decide⟩ i)
        (hx i).1)
      (dxp_2087 x hx)
      (P2LmainB31.L2087.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨178, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨178, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B6.L2088.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨179, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨179, by decide⟩ i)
        (hx i).1)
      (dxp_2089 x hx)
      (P2LmainB31.L2089.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨180, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨180, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L2090.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨181, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨181, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L2091.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨182, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨182, by decide⟩ i)
        (hx i).1)
      (dxp_2092 x hx)
      (P2LmainB31.L2092.target_pos x hx)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨183, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨183, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B2.L2093.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨184, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨184, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B6.L2094.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨185, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨185, by decide⟩ i)
        (hx i).1)
      (dxp_2095 x hx)
      (P2LmainB31.L2095.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨186, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨186, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B6.L2096.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨187, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨187, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B6.L2097.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨188, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨188, by decide⟩ i)
        (hx i).1)
      (dxp_2098 x hx)
      (P2LmainB31.L2098.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨189, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨189, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B6.L2099.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨190, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨190, by decide⟩ i)
        (hx i).1)
      (dxp_2100 x hx)
      (P2LmainB31.L2100.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨191, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨191, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B6.L2101.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨192, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨192, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B6.L2102.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨193, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨193, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B6.L2103.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨194, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨194, by decide⟩ i)
        (hx i).1)
      (dxp_2104 x hx)
      (P2LmainB31.L2104.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨195, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨195, by decide⟩ i)
        (hx i).1)
      (dxp_2105 x hx)
      (P2LmainB31.L2105.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨196, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨196, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B6.L2106.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨197, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨197, by decide⟩ i)
        (hx i).1)
      (dxp_2107 x hx)
      (P2LmainB31.L2107.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨198, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨198, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B6.L2108.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨199, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨199, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B6.L2109.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨200, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨200, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B6.L2110.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨201, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨201, by decide⟩ i)
        (hx i).1)
      (dxp_2111 x hx)
      (P2LmainB31.L2111.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨202, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨202, by decide⟩ i)
        (hx i).1)
      (dxp_2112 x hx)
      (P2LmainB31.L2112.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨203, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨203, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B6.L2113.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨204, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨204, by decide⟩ i)
        (hx i).1)
      (dxp_2114 x hx)
      (P2LmainB31.L2114.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨205, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨205, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B6.L2115.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨206, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨206, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B6.L2116.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨207, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨207, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B6.L2117.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨208, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨208, by decide⟩ i)
        (hx i).1)
      (dxp_2118 x hx)
      (P2LmainB32.L2118.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨209, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨209, by decide⟩ i)
        (hx i).1)
      (dxp_2119 x hx)
      (P2LmainB32.L2119.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨210, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨210, by decide⟩ i)
        (hx i).1)
      (dxp_2120 x hx)
      (P2LmainB32.L2120.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨211, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨211, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B6.L2121.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨212, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨212, by decide⟩ i)
        (hx i).1)
      (dxp_2122 x hx)
      (P2LmainB32.L2122.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨213, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨213, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B6.L2123.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨214, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨214, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B6.L2124.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨215, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨215, by decide⟩ i)
        (hx i).1)
      (dxp_2125 x hx)
      (P2LmainB32.L2125.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨216, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨216, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B6.L2126.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨217, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨217, by decide⟩ i)
        (hx i).1)
      (dxp_2127 x hx)
      (P2LmainB32.L2127.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨218, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨218, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B6.L2128.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨219, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨219, by decide⟩ i)
        (hx i).1)
      (dxp_2129 x hx)
      (P2LmainB32.L2129.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨220, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨220, by decide⟩ i)
        (hx i).1)
      (dxp_2130 x hx)
      (P2LmainB32.L2130.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨221, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨221, by decide⟩ i)
        (hx i).1)
      (dxp_2131 x hx)
      (P2LmainB32.L2131.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨222, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨222, by decide⟩ i)
        (hx i).1)
      (dxp_2132 x hx)
      (P2LmainB32.L2132.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨223, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨223, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B6.L2133.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨224, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨224, by decide⟩ i)
        (hx i).1)
      (dxp_2134 x hx)
      (P2LmainB32.L2134.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨225, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨225, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B6.L2135.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨226, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨226, by decide⟩ i)
        (hx i).1)
      (dxp_2136 x hx)
      (P2LmainB32.L2136.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨227, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨227, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B6.L2137.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨228, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨228, by decide⟩ i)
        (hx i).1)
      (dxp_2138 x hx)
      (P2LmainB32.L2138.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨229, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨229, by decide⟩ i)
        (hx i).1)
      (dxp_2139 x hx)
      (P2LmainB32.L2139.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨230, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨230, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B6.L2140.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨231, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨231, by decide⟩ i)
        (hx i).1)
      (dxp_2141 x hx)
      (P2LmainB32.L2141.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨232, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨232, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B6.L2142.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨233, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨233, by decide⟩ i)
        (hx i).1)
      (dxp_2143 x hx)
      (P2LmainB32.L2143.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨234, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨234, by decide⟩ i)
        (hx i).1)
      (dxp_2144 x hx)
      (P2LmainB32.L2144.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨235, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨235, by decide⟩ i)
        (hx i).1)
      (dxp_2145 x hx)
      (P2LmainB32.L2145.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨236, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨236, by decide⟩ i)
        (hx i).1)
      (dxp_2146 x hx)
      (P2LmainB32.L2146.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨237, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨237, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B6.L2147.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨238, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨238, by decide⟩ i)
        (hx i).1)
      (dxp_2148 x hx)
      (P2LmainB32.L2148.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨239, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨239, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B6.L2149.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨240, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨240, by decide⟩ i)
        (hx i).1)
      (dxp_2150 x hx)
      (P2LmainB32.L2150.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨241, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨241, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B6.L2151.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨242, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨242, by decide⟩ i)
        (hx i).1)
      (dxp_2152 x hx)
      (P2LmainB32.L2152.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨243, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨243, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B6.L2153.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨244, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨244, by decide⟩ i)
        (hx i).1)
      (dxp_2154 x hx)
      (P2LmainB32.L2154.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨245, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨245, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B6.L2155.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨246, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨246, by decide⟩ i)
        (hx i).1)
      (dxp_2156 x hx)
      (P2LmainB32.L2156.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨247, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨247, by decide⟩ i)
        (hx i).1)
      (dxp_2157 x hx)
      (P2LmainB32.L2157.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨248, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨248, by decide⟩ i)
        (hx i).1)
      (dxp_2158 x hx)
      (P2LmainB33.L2158.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨249, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨249, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B6.L2159.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨250, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨250, by decide⟩ i)
        (hx i).1)
      (dxp_2160 x hx)
      (P2LmainB33.L2160.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨251, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨251, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B6.L2161.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨252, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨252, by decide⟩ i)
        (hx i).1)
      (dxp_2162 x hx)
      (P2LmainB33.L2162.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨253, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨253, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B6.L2163.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨254, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨254, by decide⟩ i)
        (hx i).1)
      (dxp_2164 x hx)
      (P2LmainB33.L2164.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨255, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨255, by decide⟩ i)
        (hx i).1)
      (dxp_2165 x hx)
      (P2LmainB33.L2165.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨256, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨256, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B6.L2166.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨257, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨257, by decide⟩ i)
        (hx i).1)
      (dxp_2167 x hx)
      (P2LmainB33.L2167.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨258, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨258, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B6.L2168.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨259, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨259, by decide⟩ i)
        (hx i).1)
      (dxp_2169 x hx)
      (P2LmainB33.L2169.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨260, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨260, by decide⟩ i)
        (hx i).1)
      (dxp_2170 x hx)
      (P2LmainB33.L2170.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨261, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨261, by decide⟩ i)
        (hx i).1)
      (dxp_2171 x hx)
      (P2LmainB33.L2171.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨262, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨262, by decide⟩ i)
        (hx i).1)
      (dxp_2172 x hx)
      (P2LmainB33.L2172.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨263, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨263, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B6.L2173.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨264, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨264, by decide⟩ i)
        (hx i).1)
      (dxp_2174 x hx)
      (P2LmainB33.L2174.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨265, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨265, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B6.L2175.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell11.leafLo ⟨266, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨266, by decide⟩ i)
        (hx i).1)
      (dxp_2176 x hx)
      (P2LmainB33.L2176.target_pos x hx)

/-- **Cell cover**: the whole cell box satisfies the cover predicate. -/
theorem cell_cover (x : Fin 6 → ℝ) (hx : (SB755.cellBox 11).mem x) :
    SB755.P x :=
  CT755Cell11.coverTree_covers (fun j => all_leaves j) x hx

end

#print axioms cell_cover

end RT755Cell11
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
