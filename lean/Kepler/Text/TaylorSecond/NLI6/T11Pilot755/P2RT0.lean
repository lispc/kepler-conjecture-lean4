/-
P2RT0 — lane `t11-222-land-w1` (2026-12-06).

Cell 0: 386 leaves (main:96, c234:67, c126:24, c135:12, s45:100, s56:87).
Per-leaf disjunct dispatch + the cell cover through `CT755Cell0.coverTree`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.DeltaXTaylor
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Disj
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc126B0
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc135B0
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc234B0
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB0
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB1
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB2
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB3
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Ls45B0
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Ls56B0

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot755
namespace RT755Cell0

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero toQ_lt toQ_dZero)

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section

/-- Every cell leaf box has a strictly positive lower corner. -/
theorem leafLo_pos (j : Fin 386) (i : Fin 6) :
    (0 : ℚ) < ((CT755Cell0.leafLo j i).toQ) := by
  have h : (dZero.lt (CT755Cell0.leafLo j i)) = true := by
    revert j i
    decide +kernel
  have h2 := (toQ_lt dZero (CT755Cell0.leafLo j i)).mp h
  rwa [toQ_dZero] at h2

/-- Leaf 64 (main, cell 0 pos 64): `deltaX > 0` on the leaf box. -/
theorem dxp_64 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨64, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨64, by decide⟩ i)
      (CT755Cell0.leafHi ⟨64, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨64, by decide⟩ i)
      (CT755Cell0.leafHi ⟨64, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 85 (main, cell 0 pos 85): `deltaX > 0` on the leaf box. -/
theorem dxp_85 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨85, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨85, by decide⟩ i)
      (CT755Cell0.leafHi ⟨85, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨85, by decide⟩ i)
      (CT755Cell0.leafHi ⟨85, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 88 (main, cell 0 pos 88): `deltaX > 0` on the leaf box. -/
theorem dxp_88 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨88, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨88, by decide⟩ i)
      (CT755Cell0.leafHi ⟨88, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨88, by decide⟩ i)
      (CT755Cell0.leafHi ⟨88, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 90 (main, cell 0 pos 90): `deltaX > 0` on the leaf box. -/
theorem dxp_90 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨90, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨90, by decide⟩ i)
      (CT755Cell0.leafHi ⟨90, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨90, by decide⟩ i)
      (CT755Cell0.leafHi ⟨90, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 108 (main, cell 0 pos 108): `deltaX > 0` on the leaf box. -/
theorem dxp_108 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨108, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨108, by decide⟩ i)
      (CT755Cell0.leafHi ⟨108, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨108, by decide⟩ i)
      (CT755Cell0.leafHi ⟨108, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 114 (main, cell 0 pos 114): `deltaX > 0` on the leaf box. -/
theorem dxp_114 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨114, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨114, by decide⟩ i)
      (CT755Cell0.leafHi ⟨114, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨114, by decide⟩ i)
      (CT755Cell0.leafHi ⟨114, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 119 (main, cell 0 pos 119): `deltaX > 0` on the leaf box. -/
theorem dxp_119 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨119, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨119, by decide⟩ i)
      (CT755Cell0.leafHi ⟨119, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨119, by decide⟩ i)
      (CT755Cell0.leafHi ⟨119, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 125 (main, cell 0 pos 125): `deltaX > 0` on the leaf box. -/
theorem dxp_125 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨125, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨125, by decide⟩ i)
      (CT755Cell0.leafHi ⟨125, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨125, by decide⟩ i)
      (CT755Cell0.leafHi ⟨125, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 130 (main, cell 0 pos 130): `deltaX > 0` on the leaf box. -/
theorem dxp_130 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨130, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨130, by decide⟩ i)
      (CT755Cell0.leafHi ⟨130, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨130, by decide⟩ i)
      (CT755Cell0.leafHi ⟨130, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 133 (main, cell 0 pos 133): `deltaX > 0` on the leaf box. -/
theorem dxp_133 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨133, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨133, by decide⟩ i)
      (CT755Cell0.leafHi ⟨133, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨133, by decide⟩ i)
      (CT755Cell0.leafHi ⟨133, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 137 (main, cell 0 pos 137): `deltaX > 0` on the leaf box. -/
theorem dxp_137 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨137, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨137, by decide⟩ i)
      (CT755Cell0.leafHi ⟨137, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨137, by decide⟩ i)
      (CT755Cell0.leafHi ⟨137, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 140 (main, cell 0 pos 140): `deltaX > 0` on the leaf box. -/
theorem dxp_140 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨140, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨140, by decide⟩ i)
      (CT755Cell0.leafHi ⟨140, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨140, by decide⟩ i)
      (CT755Cell0.leafHi ⟨140, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 148 (main, cell 0 pos 148): `deltaX > 0` on the leaf box. -/
theorem dxp_148 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨148, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨148, by decide⟩ i)
      (CT755Cell0.leafHi ⟨148, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨148, by decide⟩ i)
      (CT755Cell0.leafHi ⟨148, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 149 (main, cell 0 pos 149): `deltaX > 0` on the leaf box. -/
theorem dxp_149 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨149, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨149, by decide⟩ i)
      (CT755Cell0.leafHi ⟨149, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨149, by decide⟩ i)
      (CT755Cell0.leafHi ⟨149, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 150 (main, cell 0 pos 150): `deltaX > 0` on the leaf box. -/
theorem dxp_150 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨150, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨150, by decide⟩ i)
      (CT755Cell0.leafHi ⟨150, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨150, by decide⟩ i)
      (CT755Cell0.leafHi ⟨150, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 151 (main, cell 0 pos 151): `deltaX > 0` on the leaf box. -/
theorem dxp_151 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨151, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨151, by decide⟩ i)
      (CT755Cell0.leafHi ⟨151, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨151, by decide⟩ i)
      (CT755Cell0.leafHi ⟨151, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 152 (main, cell 0 pos 152): `deltaX > 0` on the leaf box. -/
theorem dxp_152 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨152, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨152, by decide⟩ i)
      (CT755Cell0.leafHi ⟨152, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨152, by decide⟩ i)
      (CT755Cell0.leafHi ⟨152, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 153 (main, cell 0 pos 153): `deltaX > 0` on the leaf box. -/
theorem dxp_153 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨153, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨153, by decide⟩ i)
      (CT755Cell0.leafHi ⟨153, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨153, by decide⟩ i)
      (CT755Cell0.leafHi ⟨153, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 157 (main, cell 0 pos 157): `deltaX > 0` on the leaf box. -/
theorem dxp_157 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨157, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨157, by decide⟩ i)
      (CT755Cell0.leafHi ⟨157, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨157, by decide⟩ i)
      (CT755Cell0.leafHi ⟨157, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 160 (main, cell 0 pos 160): `deltaX > 0` on the leaf box. -/
theorem dxp_160 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨160, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨160, by decide⟩ i)
      (CT755Cell0.leafHi ⟨160, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨160, by decide⟩ i)
      (CT755Cell0.leafHi ⟨160, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 162 (main, cell 0 pos 162): `deltaX > 0` on the leaf box. -/
theorem dxp_162 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨162, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨162, by decide⟩ i)
      (CT755Cell0.leafHi ⟨162, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨162, by decide⟩ i)
      (CT755Cell0.leafHi ⟨162, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 164 (main, cell 0 pos 164): `deltaX > 0` on the leaf box. -/
theorem dxp_164 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨164, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨164, by decide⟩ i)
      (CT755Cell0.leafHi ⟨164, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨164, by decide⟩ i)
      (CT755Cell0.leafHi ⟨164, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 166 (main, cell 0 pos 166): `deltaX > 0` on the leaf box. -/
theorem dxp_166 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨166, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨166, by decide⟩ i)
      (CT755Cell0.leafHi ⟨166, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨166, by decide⟩ i)
      (CT755Cell0.leafHi ⟨166, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 167 (main, cell 0 pos 167): `deltaX > 0` on the leaf box. -/
theorem dxp_167 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨167, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨167, by decide⟩ i)
      (CT755Cell0.leafHi ⟨167, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨167, by decide⟩ i)
      (CT755Cell0.leafHi ⟨167, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 169 (main, cell 0 pos 169): `deltaX > 0` on the leaf box. -/
theorem dxp_169 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨169, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨169, by decide⟩ i)
      (CT755Cell0.leafHi ⟨169, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨169, by decide⟩ i)
      (CT755Cell0.leafHi ⟨169, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 170 (main, cell 0 pos 170): `deltaX > 0` on the leaf box. -/
theorem dxp_170 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨170, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨170, by decide⟩ i)
      (CT755Cell0.leafHi ⟨170, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨170, by decide⟩ i)
      (CT755Cell0.leafHi ⟨170, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 171 (main, cell 0 pos 171): `deltaX > 0` on the leaf box. -/
theorem dxp_171 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨171, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨171, by decide⟩ i)
      (CT755Cell0.leafHi ⟨171, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨171, by decide⟩ i)
      (CT755Cell0.leafHi ⟨171, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 186 (main, cell 0 pos 186): `deltaX > 0` on the leaf box. -/
theorem dxp_186 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨186, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨186, by decide⟩ i)
      (CT755Cell0.leafHi ⟨186, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨186, by decide⟩ i)
      (CT755Cell0.leafHi ⟨186, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 188 (main, cell 0 pos 188): `deltaX > 0` on the leaf box. -/
theorem dxp_188 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨188, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨188, by decide⟩ i)
      (CT755Cell0.leafHi ⟨188, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨188, by decide⟩ i)
      (CT755Cell0.leafHi ⟨188, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 189 (main, cell 0 pos 189): `deltaX > 0` on the leaf box. -/
theorem dxp_189 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨189, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨189, by decide⟩ i)
      (CT755Cell0.leafHi ⟨189, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨189, by decide⟩ i)
      (CT755Cell0.leafHi ⟨189, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 191 (main, cell 0 pos 191): `deltaX > 0` on the leaf box. -/
theorem dxp_191 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨191, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨191, by decide⟩ i)
      (CT755Cell0.leafHi ⟨191, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨191, by decide⟩ i)
      (CT755Cell0.leafHi ⟨191, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 192 (main, cell 0 pos 192): `deltaX > 0` on the leaf box. -/
theorem dxp_192 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨192, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨192, by decide⟩ i)
      (CT755Cell0.leafHi ⟨192, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨192, by decide⟩ i)
      (CT755Cell0.leafHi ⟨192, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 193 (main, cell 0 pos 193): `deltaX > 0` on the leaf box. -/
theorem dxp_193 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨193, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨193, by decide⟩ i)
      (CT755Cell0.leafHi ⟨193, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨193, by decide⟩ i)
      (CT755Cell0.leafHi ⟨193, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 196 (main, cell 0 pos 196): `deltaX > 0` on the leaf box. -/
theorem dxp_196 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨196, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨196, by decide⟩ i)
      (CT755Cell0.leafHi ⟨196, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨196, by decide⟩ i)
      (CT755Cell0.leafHi ⟨196, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 198 (main, cell 0 pos 198): `deltaX > 0` on the leaf box. -/
theorem dxp_198 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨198, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨198, by decide⟩ i)
      (CT755Cell0.leafHi ⟨198, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨198, by decide⟩ i)
      (CT755Cell0.leafHi ⟨198, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 200 (main, cell 0 pos 200): `deltaX > 0` on the leaf box. -/
theorem dxp_200 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨200, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨200, by decide⟩ i)
      (CT755Cell0.leafHi ⟨200, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨200, by decide⟩ i)
      (CT755Cell0.leafHi ⟨200, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 202 (main, cell 0 pos 202): `deltaX > 0` on the leaf box. -/
theorem dxp_202 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨202, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨202, by decide⟩ i)
      (CT755Cell0.leafHi ⟨202, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨202, by decide⟩ i)
      (CT755Cell0.leafHi ⟨202, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 203 (main, cell 0 pos 203): `deltaX > 0` on the leaf box. -/
theorem dxp_203 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨203, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨203, by decide⟩ i)
      (CT755Cell0.leafHi ⟨203, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨203, by decide⟩ i)
      (CT755Cell0.leafHi ⟨203, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 204 (main, cell 0 pos 204): `deltaX > 0` on the leaf box. -/
theorem dxp_204 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨204, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨204, by decide⟩ i)
      (CT755Cell0.leafHi ⟨204, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨204, by decide⟩ i)
      (CT755Cell0.leafHi ⟨204, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 208 (main, cell 0 pos 208): `deltaX > 0` on the leaf box. -/
theorem dxp_208 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨208, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨208, by decide⟩ i)
      (CT755Cell0.leafHi ⟨208, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨208, by decide⟩ i)
      (CT755Cell0.leafHi ⟨208, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 209 (main, cell 0 pos 209): `deltaX > 0` on the leaf box. -/
theorem dxp_209 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨209, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨209, by decide⟩ i)
      (CT755Cell0.leafHi ⟨209, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨209, by decide⟩ i)
      (CT755Cell0.leafHi ⟨209, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 210 (main, cell 0 pos 210): `deltaX > 0` on the leaf box. -/
theorem dxp_210 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨210, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨210, by decide⟩ i)
      (CT755Cell0.leafHi ⟨210, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨210, by decide⟩ i)
      (CT755Cell0.leafHi ⟨210, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 212 (main, cell 0 pos 212): `deltaX > 0` on the leaf box. -/
theorem dxp_212 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨212, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨212, by decide⟩ i)
      (CT755Cell0.leafHi ⟨212, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨212, by decide⟩ i)
      (CT755Cell0.leafHi ⟨212, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 213 (main, cell 0 pos 213): `deltaX > 0` on the leaf box. -/
theorem dxp_213 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨213, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨213, by decide⟩ i)
      (CT755Cell0.leafHi ⟨213, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨213, by decide⟩ i)
      (CT755Cell0.leafHi ⟨213, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 214 (main, cell 0 pos 214): `deltaX > 0` on the leaf box. -/
theorem dxp_214 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨214, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨214, by decide⟩ i)
      (CT755Cell0.leafHi ⟨214, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨214, by decide⟩ i)
      (CT755Cell0.leafHi ⟨214, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 217 (main, cell 0 pos 217): `deltaX > 0` on the leaf box. -/
theorem dxp_217 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨217, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨217, by decide⟩ i)
      (CT755Cell0.leafHi ⟨217, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨217, by decide⟩ i)
      (CT755Cell0.leafHi ⟨217, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 219 (main, cell 0 pos 219): `deltaX > 0` on the leaf box. -/
theorem dxp_219 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨219, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨219, by decide⟩ i)
      (CT755Cell0.leafHi ⟨219, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨219, by decide⟩ i)
      (CT755Cell0.leafHi ⟨219, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 221 (main, cell 0 pos 221): `deltaX > 0` on the leaf box. -/
theorem dxp_221 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨221, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨221, by decide⟩ i)
      (CT755Cell0.leafHi ⟨221, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨221, by decide⟩ i)
      (CT755Cell0.leafHi ⟨221, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 223 (main, cell 0 pos 223): `deltaX > 0` on the leaf box. -/
theorem dxp_223 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨223, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨223, by decide⟩ i)
      (CT755Cell0.leafHi ⟨223, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨223, by decide⟩ i)
      (CT755Cell0.leafHi ⟨223, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 224 (main, cell 0 pos 224): `deltaX > 0` on the leaf box. -/
theorem dxp_224 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨224, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨224, by decide⟩ i)
      (CT755Cell0.leafHi ⟨224, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨224, by decide⟩ i)
      (CT755Cell0.leafHi ⟨224, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 225 (main, cell 0 pos 225): `deltaX > 0` on the leaf box. -/
theorem dxp_225 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨225, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨225, by decide⟩ i)
      (CT755Cell0.leafHi ⟨225, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨225, by decide⟩ i)
      (CT755Cell0.leafHi ⟨225, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 228 (main, cell 0 pos 228): `deltaX > 0` on the leaf box. -/
theorem dxp_228 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨228, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨228, by decide⟩ i)
      (CT755Cell0.leafHi ⟨228, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨228, by decide⟩ i)
      (CT755Cell0.leafHi ⟨228, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 229 (main, cell 0 pos 229): `deltaX > 0` on the leaf box. -/
theorem dxp_229 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨229, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨229, by decide⟩ i)
      (CT755Cell0.leafHi ⟨229, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨229, by decide⟩ i)
      (CT755Cell0.leafHi ⟨229, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 230 (main, cell 0 pos 230): `deltaX > 0` on the leaf box. -/
theorem dxp_230 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨230, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨230, by decide⟩ i)
      (CT755Cell0.leafHi ⟨230, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨230, by decide⟩ i)
      (CT755Cell0.leafHi ⟨230, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 231 (main, cell 0 pos 231): `deltaX > 0` on the leaf box. -/
theorem dxp_231 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨231, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨231, by decide⟩ i)
      (CT755Cell0.leafHi ⟨231, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨231, by decide⟩ i)
      (CT755Cell0.leafHi ⟨231, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 233 (main, cell 0 pos 233): `deltaX > 0` on the leaf box. -/
theorem dxp_233 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨233, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨233, by decide⟩ i)
      (CT755Cell0.leafHi ⟨233, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨233, by decide⟩ i)
      (CT755Cell0.leafHi ⟨233, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 234 (main, cell 0 pos 234): `deltaX > 0` on the leaf box. -/
theorem dxp_234 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨234, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨234, by decide⟩ i)
      (CT755Cell0.leafHi ⟨234, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨234, by decide⟩ i)
      (CT755Cell0.leafHi ⟨234, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 235 (main, cell 0 pos 235): `deltaX > 0` on the leaf box. -/
theorem dxp_235 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨235, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨235, by decide⟩ i)
      (CT755Cell0.leafHi ⟨235, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨235, by decide⟩ i)
      (CT755Cell0.leafHi ⟨235, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 236 (main, cell 0 pos 236): `deltaX > 0` on the leaf box. -/
theorem dxp_236 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨236, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨236, by decide⟩ i)
      (CT755Cell0.leafHi ⟨236, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨236, by decide⟩ i)
      (CT755Cell0.leafHi ⟨236, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 237 (main, cell 0 pos 237): `deltaX > 0` on the leaf box. -/
theorem dxp_237 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨237, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨237, by decide⟩ i)
      (CT755Cell0.leafHi ⟨237, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨237, by decide⟩ i)
      (CT755Cell0.leafHi ⟨237, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 264 (main, cell 0 pos 264): `deltaX > 0` on the leaf box. -/
theorem dxp_264 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨264, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨264, by decide⟩ i)
      (CT755Cell0.leafHi ⟨264, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨264, by decide⟩ i)
      (CT755Cell0.leafHi ⟨264, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 271 (main, cell 0 pos 271): `deltaX > 0` on the leaf box. -/
theorem dxp_271 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨271, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨271, by decide⟩ i)
      (CT755Cell0.leafHi ⟨271, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨271, by decide⟩ i)
      (CT755Cell0.leafHi ⟨271, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 273 (main, cell 0 pos 273): `deltaX > 0` on the leaf box. -/
theorem dxp_273 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨273, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨273, by decide⟩ i)
      (CT755Cell0.leafHi ⟨273, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨273, by decide⟩ i)
      (CT755Cell0.leafHi ⟨273, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 285 (main, cell 0 pos 285): `deltaX > 0` on the leaf box. -/
theorem dxp_285 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨285, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨285, by decide⟩ i)
      (CT755Cell0.leafHi ⟨285, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨285, by decide⟩ i)
      (CT755Cell0.leafHi ⟨285, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 288 (main, cell 0 pos 288): `deltaX > 0` on the leaf box. -/
theorem dxp_288 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨288, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨288, by decide⟩ i)
      (CT755Cell0.leafHi ⟨288, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨288, by decide⟩ i)
      (CT755Cell0.leafHi ⟨288, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 290 (main, cell 0 pos 290): `deltaX > 0` on the leaf box. -/
theorem dxp_290 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨290, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨290, by decide⟩ i)
      (CT755Cell0.leafHi ⟨290, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨290, by decide⟩ i)
      (CT755Cell0.leafHi ⟨290, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 292 (main, cell 0 pos 292): `deltaX > 0` on the leaf box. -/
theorem dxp_292 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨292, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨292, by decide⟩ i)
      (CT755Cell0.leafHi ⟨292, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨292, by decide⟩ i)
      (CT755Cell0.leafHi ⟨292, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 294 (main, cell 0 pos 294): `deltaX > 0` on the leaf box. -/
theorem dxp_294 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨294, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨294, by decide⟩ i)
      (CT755Cell0.leafHi ⟨294, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨294, by decide⟩ i)
      (CT755Cell0.leafHi ⟨294, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 296 (main, cell 0 pos 296): `deltaX > 0` on the leaf box. -/
theorem dxp_296 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨296, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨296, by decide⟩ i)
      (CT755Cell0.leafHi ⟨296, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨296, by decide⟩ i)
      (CT755Cell0.leafHi ⟨296, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 297 (main, cell 0 pos 297): `deltaX > 0` on the leaf box. -/
theorem dxp_297 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨297, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨297, by decide⟩ i)
      (CT755Cell0.leafHi ⟨297, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨297, by decide⟩ i)
      (CT755Cell0.leafHi ⟨297, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 298 (main, cell 0 pos 298): `deltaX > 0` on the leaf box. -/
theorem dxp_298 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨298, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨298, by decide⟩ i)
      (CT755Cell0.leafHi ⟨298, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨298, by decide⟩ i)
      (CT755Cell0.leafHi ⟨298, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 306 (main, cell 0 pos 306): `deltaX > 0` on the leaf box. -/
theorem dxp_306 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨306, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨306, by decide⟩ i)
      (CT755Cell0.leafHi ⟨306, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨306, by decide⟩ i)
      (CT755Cell0.leafHi ⟨306, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 309 (main, cell 0 pos 309): `deltaX > 0` on the leaf box. -/
theorem dxp_309 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨309, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨309, by decide⟩ i)
      (CT755Cell0.leafHi ⟨309, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨309, by decide⟩ i)
      (CT755Cell0.leafHi ⟨309, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 310 (main, cell 0 pos 310): `deltaX > 0` on the leaf box. -/
theorem dxp_310 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨310, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨310, by decide⟩ i)
      (CT755Cell0.leafHi ⟨310, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨310, by decide⟩ i)
      (CT755Cell0.leafHi ⟨310, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 311 (main, cell 0 pos 311): `deltaX > 0` on the leaf box. -/
theorem dxp_311 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨311, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨311, by decide⟩ i)
      (CT755Cell0.leafHi ⟨311, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨311, by decide⟩ i)
      (CT755Cell0.leafHi ⟨311, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 323 (main, cell 0 pos 323): `deltaX > 0` on the leaf box. -/
theorem dxp_323 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨323, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨323, by decide⟩ i)
      (CT755Cell0.leafHi ⟨323, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨323, by decide⟩ i)
      (CT755Cell0.leafHi ⟨323, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 325 (main, cell 0 pos 325): `deltaX > 0` on the leaf box. -/
theorem dxp_325 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨325, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨325, by decide⟩ i)
      (CT755Cell0.leafHi ⟨325, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨325, by decide⟩ i)
      (CT755Cell0.leafHi ⟨325, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 327 (main, cell 0 pos 327): `deltaX > 0` on the leaf box. -/
theorem dxp_327 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨327, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨327, by decide⟩ i)
      (CT755Cell0.leafHi ⟨327, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨327, by decide⟩ i)
      (CT755Cell0.leafHi ⟨327, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 329 (main, cell 0 pos 329): `deltaX > 0` on the leaf box. -/
theorem dxp_329 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨329, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨329, by decide⟩ i)
      (CT755Cell0.leafHi ⟨329, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨329, by decide⟩ i)
      (CT755Cell0.leafHi ⟨329, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 330 (main, cell 0 pos 330): `deltaX > 0` on the leaf box. -/
theorem dxp_330 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨330, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨330, by decide⟩ i)
      (CT755Cell0.leafHi ⟨330, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨330, by decide⟩ i)
      (CT755Cell0.leafHi ⟨330, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 341 (main, cell 0 pos 341): `deltaX > 0` on the leaf box. -/
theorem dxp_341 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨341, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨341, by decide⟩ i)
      (CT755Cell0.leafHi ⟨341, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨341, by decide⟩ i)
      (CT755Cell0.leafHi ⟨341, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 344 (main, cell 0 pos 344): `deltaX > 0` on the leaf box. -/
theorem dxp_344 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨344, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨344, by decide⟩ i)
      (CT755Cell0.leafHi ⟨344, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨344, by decide⟩ i)
      (CT755Cell0.leafHi ⟨344, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 347 (main, cell 0 pos 347): `deltaX > 0` on the leaf box. -/
theorem dxp_347 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨347, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨347, by decide⟩ i)
      (CT755Cell0.leafHi ⟨347, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨347, by decide⟩ i)
      (CT755Cell0.leafHi ⟨347, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 349 (main, cell 0 pos 349): `deltaX > 0` on the leaf box. -/
theorem dxp_349 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨349, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨349, by decide⟩ i)
      (CT755Cell0.leafHi ⟨349, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨349, by decide⟩ i)
      (CT755Cell0.leafHi ⟨349, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 350 (main, cell 0 pos 350): `deltaX > 0` on the leaf box. -/
theorem dxp_350 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨350, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨350, by decide⟩ i)
      (CT755Cell0.leafHi ⟨350, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨350, by decide⟩ i)
      (CT755Cell0.leafHi ⟨350, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 351 (main, cell 0 pos 351): `deltaX > 0` on the leaf box. -/
theorem dxp_351 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨351, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨351, by decide⟩ i)
      (CT755Cell0.leafHi ⟨351, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨351, by decide⟩ i)
      (CT755Cell0.leafHi ⟨351, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 360 (main, cell 0 pos 360): `deltaX > 0` on the leaf box. -/
theorem dxp_360 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨360, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨360, by decide⟩ i)
      (CT755Cell0.leafHi ⟨360, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨360, by decide⟩ i)
      (CT755Cell0.leafHi ⟨360, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 361 (main, cell 0 pos 361): `deltaX > 0` on the leaf box. -/
theorem dxp_361 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨361, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨361, by decide⟩ i)
      (CT755Cell0.leafHi ⟨361, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨361, by decide⟩ i)
      (CT755Cell0.leafHi ⟨361, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 362 (main, cell 0 pos 362): `deltaX > 0` on the leaf box. -/
theorem dxp_362 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨362, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨362, by decide⟩ i)
      (CT755Cell0.leafHi ⟨362, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨362, by decide⟩ i)
      (CT755Cell0.leafHi ⟨362, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 363 (main, cell 0 pos 363): `deltaX > 0` on the leaf box. -/
theorem dxp_363 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨363, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨363, by decide⟩ i)
      (CT755Cell0.leafHi ⟨363, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨363, by decide⟩ i)
      (CT755Cell0.leafHi ⟨363, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 364 (main, cell 0 pos 364): `deltaX > 0` on the leaf box. -/
theorem dxp_364 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨364, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨364, by decide⟩ i)
      (CT755Cell0.leafHi ⟨364, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨364, by decide⟩ i)
      (CT755Cell0.leafHi ⟨364, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 368 (main, cell 0 pos 368): `deltaX > 0` on the leaf box. -/
theorem dxp_368 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨368, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨368, by decide⟩ i)
      (CT755Cell0.leafHi ⟨368, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨368, by decide⟩ i)
      (CT755Cell0.leafHi ⟨368, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 369 (main, cell 0 pos 369): `deltaX > 0` on the leaf box. -/
theorem dxp_369 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨369, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨369, by decide⟩ i)
      (CT755Cell0.leafHi ⟨369, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨369, by decide⟩ i)
      (CT755Cell0.leafHi ⟨369, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 370 (main, cell 0 pos 370): `deltaX > 0` on the leaf box. -/
theorem dxp_370 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨370, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨370, by decide⟩ i)
      (CT755Cell0.leafHi ⟨370, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨370, by decide⟩ i)
      (CT755Cell0.leafHi ⟨370, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 372 (main, cell 0 pos 372): `deltaX > 0` on the leaf box. -/
theorem dxp_372 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨372, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨372, by decide⟩ i)
      (CT755Cell0.leafHi ⟨372, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨372, by decide⟩ i)
      (CT755Cell0.leafHi ⟨372, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 373 (main, cell 0 pos 373): `deltaX > 0` on the leaf box. -/
theorem dxp_373 (x : Fin 6 → ℝ)
    (hx : (CT755Cell0.leafB ⟨373, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell0.leafLo ⟨373, by decide⟩ i)
      (CT755Cell0.leafHi ⟨373, by decide⟩ i))
    (fun i => halfQ (CT755Cell0.leafLo ⟨373, by decide⟩ i)
      (CT755Cell0.leafHi ⟨373, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- The cell leaves as one dispatch. -/
theorem all_leaves (j : Fin 386) : ∀ x : Fin 6 → ℝ,
    (CT755Cell0.leafB j).mem x → SB755.P x := by
  intro x hx
  fin_cases j
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L0.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L1.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L2.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L3.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L4.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L5.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L6.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L7.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L8.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L9.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L10.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L11.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L12.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L13.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L14.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L15.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L16.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L17.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L18.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L19.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L20.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L21.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L22.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L23.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L24.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L25.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L26.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L27.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L28.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L29.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L30.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L31.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L32.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L33.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L34.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨35, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨35, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B0.L35.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨36, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨36, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B0.L36.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨37, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨37, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B0.L37.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨38, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨38, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B0.L38.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L39.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨40, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨40, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B0.L40.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨41, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨41, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B0.L41.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨42, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨42, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B0.L42.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨43, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨43, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B0.L43.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L44.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L45.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨46, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨46, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B0.L46.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L47.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L48.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L49.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L50.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L51.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L52.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L53.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L54.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨55, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨55, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B0.L55.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L56.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L57.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L58.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L59.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L60.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L61.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L62.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L63.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨64, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨64, by decide⟩ i)
        (hx i).1)
      (dxp_64 x hx)
      (P2LmainB0.L64.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L65.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨66, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨66, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B0.L66.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L67.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨68, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨68, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B0.L68.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L69.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨70, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨70, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B0.L70.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L71.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L72.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨73, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨73, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B0.L73.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L74.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨75, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨75, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B0.L75.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L76.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨77, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨77, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B0.L77.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L78.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨79, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨79, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B0.L79.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L80.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨81, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨81, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B0.L81.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L82.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L83.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨84, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨84, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B0.L84.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨85, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨85, by decide⟩ i)
        (hx i).1)
      (dxp_85 x hx)
      (P2LmainB0.L85.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L86.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨87, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨87, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B0.L87.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨88, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨88, by decide⟩ i)
        (hx i).1)
      (dxp_88 x hx)
      (P2LmainB0.L88.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L89.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨90, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨90, by decide⟩ i)
        (hx i).1)
      (dxp_90 x hx)
      (P2LmainB0.L90.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L91.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L92.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L93.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨94, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨94, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B0.L94.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L95.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L96.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L97.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L98.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L99.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨100, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨100, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B0.L100.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L101.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L102.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L103.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L104.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L105.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨106, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨106, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B0.L106.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L107.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨108, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨108, by decide⟩ i)
        (hx i).1)
      (dxp_108 x hx)
      (P2LmainB0.L108.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L109.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L110.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L111.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L112.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L113.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨114, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨114, by decide⟩ i)
        (hx i).1)
      (dxp_114 x hx)
      (P2LmainB0.L114.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L115.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨116, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨116, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B0.L116.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L117.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨118, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨118, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B0.L118.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨119, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨119, by decide⟩ i)
        (hx i).1)
      (dxp_119 x hx)
      (P2LmainB0.L119.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨120, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨120, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B0.L120.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L121.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨122, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨122, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B0.L122.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L123.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨124, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨124, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B0.L124.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨125, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨125, by decide⟩ i)
        (hx i).1)
      (dxp_125 x hx)
      (P2LmainB0.L125.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨126, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨126, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B0.L126.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L127.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨128, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨128, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B0.L128.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L129.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨130, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨130, by decide⟩ i)
        (hx i).1)
      (dxp_130 x hx)
      (P2LmainB0.L130.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L131.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨132, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨132, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B0.L132.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨133, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨133, by decide⟩ i)
        (hx i).1)
      (dxp_133 x hx)
      (P2LmainB0.L133.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L134.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L135.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨136, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨136, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B0.L136.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨137, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨137, by decide⟩ i)
        (hx i).1)
      (dxp_137 x hx)
      (P2LmainB0.L137.target_pos x hx)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨138, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨138, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B0.L138.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L139.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨140, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨140, by decide⟩ i)
        (hx i).1)
      (dxp_140 x hx)
      (P2LmainB0.L140.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L141.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L142.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L143.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L144.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L145.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L146.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L147.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨148, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨148, by decide⟩ i)
        (hx i).1)
      (dxp_148 x hx)
      (P2LmainB0.L148.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨149, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨149, by decide⟩ i)
        (hx i).1)
      (dxp_149 x hx)
      (P2LmainB0.L149.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨150, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨150, by decide⟩ i)
        (hx i).1)
      (dxp_150 x hx)
      (P2LmainB0.L150.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨151, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨151, by decide⟩ i)
        (hx i).1)
      (dxp_151 x hx)
      (P2LmainB0.L151.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨152, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨152, by decide⟩ i)
        (hx i).1)
      (dxp_152 x hx)
      (P2LmainB0.L152.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨153, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨153, by decide⟩ i)
        (hx i).1)
      (dxp_153 x hx)
      (P2LmainB0.L153.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L154.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L155.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨156, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨156, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B0.L156.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨157, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨157, by decide⟩ i)
        (hx i).1)
      (dxp_157 x hx)
      (P2LmainB0.L157.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L158.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨159, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨159, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B0.L159.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨160, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨160, by decide⟩ i)
        (hx i).1)
      (dxp_160 x hx)
      (P2LmainB0.L160.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L161.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨162, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨162, by decide⟩ i)
        (hx i).1)
      (dxp_162 x hx)
      (P2LmainB0.L162.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L163.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨164, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨164, by decide⟩ i)
        (hx i).1)
      (dxp_164 x hx)
      (P2LmainB0.L164.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L165.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨166, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨166, by decide⟩ i)
        (hx i).1)
      (dxp_166 x hx)
      (P2LmainB0.L166.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨167, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨167, by decide⟩ i)
        (hx i).1)
      (dxp_167 x hx)
      (P2LmainB0.L167.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L168.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨169, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨169, by decide⟩ i)
        (hx i).1)
      (dxp_169 x hx)
      (P2LmainB0.L169.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨170, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨170, by decide⟩ i)
        (hx i).1)
      (dxp_170 x hx)
      (P2LmainB1.L170.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨171, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨171, by decide⟩ i)
        (hx i).1)
      (dxp_171 x hx)
      (P2LmainB1.L171.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L172.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L173.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨174, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨174, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B0.L174.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨175, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨175, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B0.L175.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨176, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨176, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B0.L176.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨177, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨177, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B0.L177.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L178.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨179, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨179, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B0.L179.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨180, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨180, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B0.L180.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨181, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨181, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B0.L181.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨182, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨182, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B0.L182.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L183.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L184.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨185, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨185, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B0.L185.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨186, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨186, by decide⟩ i)
        (hx i).1)
      (dxp_186 x hx)
      (P2LmainB1.L186.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L187.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨188, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨188, by decide⟩ i)
        (hx i).1)
      (dxp_188 x hx)
      (P2LmainB1.L188.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨189, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨189, by decide⟩ i)
        (hx i).1)
      (dxp_189 x hx)
      (P2LmainB1.L189.target_pos x hx)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨190, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨190, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B0.L190.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨191, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨191, by decide⟩ i)
        (hx i).1)
      (dxp_191 x hx)
      (P2LmainB1.L191.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨192, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨192, by decide⟩ i)
        (hx i).1)
      (dxp_192 x hx)
      (P2LmainB1.L192.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨193, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨193, by decide⟩ i)
        (hx i).1)
      (dxp_193 x hx)
      (P2LmainB1.L193.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L194.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨195, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨195, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B0.L195.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨196, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨196, by decide⟩ i)
        (hx i).1)
      (dxp_196 x hx)
      (P2LmainB1.L196.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L197.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨198, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨198, by decide⟩ i)
        (hx i).1)
      (dxp_198 x hx)
      (P2LmainB1.L198.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L199.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨200, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨200, by decide⟩ i)
        (hx i).1)
      (dxp_200 x hx)
      (P2LmainB1.L200.target_pos x hx)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨201, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨201, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B0.L201.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨202, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨202, by decide⟩ i)
        (hx i).1)
      (dxp_202 x hx)
      (P2LmainB1.L202.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨203, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨203, by decide⟩ i)
        (hx i).1)
      (dxp_203 x hx)
      (P2LmainB1.L203.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨204, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨204, by decide⟩ i)
        (hx i).1)
      (dxp_204 x hx)
      (P2LmainB1.L204.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L205.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L206.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨207, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨207, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B0.L207.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨208, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨208, by decide⟩ i)
        (hx i).1)
      (dxp_208 x hx)
      (P2LmainB1.L208.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨209, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨209, by decide⟩ i)
        (hx i).1)
      (dxp_209 x hx)
      (P2LmainB1.L209.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨210, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨210, by decide⟩ i)
        (hx i).1)
      (dxp_210 x hx)
      (P2LmainB1.L210.target_pos x hx)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨211, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨211, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B0.L211.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨212, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨212, by decide⟩ i)
        (hx i).1)
      (dxp_212 x hx)
      (P2LmainB1.L212.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨213, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨213, by decide⟩ i)
        (hx i).1)
      (dxp_213 x hx)
      (P2LmainB1.L213.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨214, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨214, by decide⟩ i)
        (hx i).1)
      (dxp_214 x hx)
      (P2LmainB1.L214.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L215.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨216, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨216, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B0.L216.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨217, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨217, by decide⟩ i)
        (hx i).1)
      (dxp_217 x hx)
      (P2LmainB1.L217.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L218.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨219, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨219, by decide⟩ i)
        (hx i).1)
      (dxp_219 x hx)
      (P2LmainB1.L219.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L220.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨221, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨221, by decide⟩ i)
        (hx i).1)
      (dxp_221 x hx)
      (P2LmainB1.L221.target_pos x hx)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨222, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨222, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B0.L222.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨223, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨223, by decide⟩ i)
        (hx i).1)
      (dxp_223 x hx)
      (P2LmainB1.L223.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨224, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨224, by decide⟩ i)
        (hx i).1)
      (dxp_224 x hx)
      (P2LmainB1.L224.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨225, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨225, by decide⟩ i)
        (hx i).1)
      (dxp_225 x hx)
      (P2LmainB2.L225.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L226.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L227.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨228, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨228, by decide⟩ i)
        (hx i).1)
      (dxp_228 x hx)
      (P2LmainB2.L228.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨229, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨229, by decide⟩ i)
        (hx i).1)
      (dxp_229 x hx)
      (P2LmainB2.L229.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨230, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨230, by decide⟩ i)
        (hx i).1)
      (dxp_230 x hx)
      (P2LmainB2.L230.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨231, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨231, by decide⟩ i)
        (hx i).1)
      (dxp_231 x hx)
      (P2LmainB2.L231.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L232.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨233, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨233, by decide⟩ i)
        (hx i).1)
      (dxp_233 x hx)
      (P2LmainB2.L233.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨234, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨234, by decide⟩ i)
        (hx i).1)
      (dxp_234 x hx)
      (P2LmainB2.L234.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨235, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨235, by decide⟩ i)
        (hx i).1)
      (dxp_235 x hx)
      (P2LmainB2.L235.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨236, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨236, by decide⟩ i)
        (hx i).1)
      (dxp_236 x hx)
      (P2LmainB2.L236.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨237, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨237, by decide⟩ i)
        (hx i).1)
      (dxp_237 x hx)
      (P2LmainB2.L237.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L238.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L239.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L240.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L241.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨242, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨242, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B0.L242.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨243, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨243, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B0.L243.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L244.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨245, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨245, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B0.L245.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L246.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨247, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨247, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B0.L247.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨248, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨248, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B0.L248.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L249.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L250.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨251, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨251, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B0.L251.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨252, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨252, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B0.L252.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L253.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L254.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨255, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨255, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B0.L255.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨256, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨256, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B0.L256.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L257.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨258, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨258, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B0.L258.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L259.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨260, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨260, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B0.L260.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨261, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨261, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B0.L261.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L262.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨263, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨263, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B0.L263.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨264, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨264, by decide⟩ i)
        (hx i).1)
      (dxp_264 x hx)
      (P2LmainB2.L264.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L265.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨266, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨266, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B0.L266.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L267.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c135
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨268, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨268, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc135B0.L268.target_pos x hx
        rw [Fcert_eq_c135] at h
        linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨269, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨269, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B0.L269.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L270.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨271, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨271, by decide⟩ i)
        (hx i).1)
      (dxp_271 x hx)
      (P2LmainB2.L271.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L272.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨273, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨273, by decide⟩ i)
        (hx i).1)
      (dxp_273 x hx)
      (P2LmainB2.L273.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L274.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L275.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L276.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨277, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨277, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B0.L277.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨278, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨278, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B0.L278.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨279, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨279, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B0.L279.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨280, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨280, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B0.L280.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L281.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L282.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨283, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨283, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B0.L283.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L284.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨285, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨285, by decide⟩ i)
        (hx i).1)
      (dxp_285 x hx)
      (P2LmainB2.L285.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L286.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L287.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨288, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨288, by decide⟩ i)
        (hx i).1)
      (dxp_288 x hx)
      (P2LmainB2.L288.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L289.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨290, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨290, by decide⟩ i)
        (hx i).1)
      (dxp_290 x hx)
      (P2LmainB2.L290.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L291.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨292, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨292, by decide⟩ i)
        (hx i).1)
      (dxp_292 x hx)
      (P2LmainB2.L292.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L293.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨294, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨294, by decide⟩ i)
        (hx i).1)
      (dxp_294 x hx)
      (P2LmainB2.L294.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L295.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨296, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨296, by decide⟩ i)
        (hx i).1)
      (dxp_296 x hx)
      (P2LmainB2.L296.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨297, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨297, by decide⟩ i)
        (hx i).1)
      (dxp_297 x hx)
      (P2LmainB2.L297.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨298, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨298, by decide⟩ i)
        (hx i).1)
      (dxp_298 x hx)
      (P2LmainB2.L298.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L299.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L300.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨301, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨301, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B0.L301.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L302.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L303.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L304.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L305.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨306, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨306, by decide⟩ i)
        (hx i).1)
      (dxp_306 x hx)
      (P2LmainB2.L306.target_pos x hx)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L307.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨308, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨308, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B0.L308.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨309, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨309, by decide⟩ i)
        (hx i).1)
      (dxp_309 x hx)
      (P2LmainB2.L309.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨310, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨310, by decide⟩ i)
        (hx i).1)
      (dxp_310 x hx)
      (P2LmainB2.L310.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨311, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨311, by decide⟩ i)
        (hx i).1)
      (dxp_311 x hx)
      (P2LmainB2.L311.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L312.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L313.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨314, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨314, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B0.L314.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨315, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨315, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B0.L315.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨316, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨316, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B0.L316.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨317, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨317, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B0.L317.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L318.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨319, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨319, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B0.L319.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L320.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c126
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨321, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨321, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc126B0.L321.target_pos x hx
        rw [Fcert_eq_c126] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L322.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨323, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨323, by decide⟩ i)
        (hx i).1)
      (dxp_323 x hx)
      (P2LmainB3.L323.target_pos x hx)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨324, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨324, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B0.L324.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨325, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨325, by decide⟩ i)
        (hx i).1)
      (dxp_325 x hx)
      (P2LmainB3.L325.target_pos x hx)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨326, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨326, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B0.L326.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨327, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨327, by decide⟩ i)
        (hx i).1)
      (dxp_327 x hx)
      (P2LmainB3.L327.target_pos x hx)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨328, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨328, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B0.L328.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨329, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨329, by decide⟩ i)
        (hx i).1)
      (dxp_329 x hx)
      (P2LmainB3.L329.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨330, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨330, by decide⟩ i)
        (hx i).1)
      (dxp_330 x hx)
      (P2LmainB3.L330.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L331.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L332.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨333, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨333, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B0.L333.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨334, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨334, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B0.L334.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨335, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨335, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B0.L335.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨336, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨336, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B0.L336.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L337.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L338.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨339, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨339, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B0.L339.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L340.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨341, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨341, by decide⟩ i)
        (hx i).1)
      (dxp_341 x hx)
      (P2LmainB3.L341.target_pos x hx)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨342, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨342, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B0.L342.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L343.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨344, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨344, by decide⟩ i)
        (hx i).1)
      (dxp_344 x hx)
      (P2LmainB3.L344.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L345.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨346, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨346, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B0.L346.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨347, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨347, by decide⟩ i)
        (hx i).1)
      (dxp_347 x hx)
      (P2LmainB3.L347.target_pos x hx)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨348, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨348, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B0.L348.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨349, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨349, by decide⟩ i)
        (hx i).1)
      (dxp_349 x hx)
      (P2LmainB3.L349.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨350, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨350, by decide⟩ i)
        (hx i).1)
      (dxp_350 x hx)
      (P2LmainB3.L350.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨351, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨351, by decide⟩ i)
        (hx i).1)
      (dxp_351 x hx)
      (P2LmainB3.L351.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L352.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L353.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨354, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨354, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B0.L354.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨355, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨355, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B0.L355.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨356, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨356, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B0.L356.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨357, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨357, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B0.L357.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L358.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L359.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨360, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨360, by decide⟩ i)
        (hx i).1)
      (dxp_360 x hx)
      (P2LmainB3.L360.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨361, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨361, by decide⟩ i)
        (hx i).1)
      (dxp_361 x hx)
      (P2LmainB3.L361.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨362, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨362, by decide⟩ i)
        (hx i).1)
      (dxp_362 x hx)
      (P2LmainB3.L362.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨363, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨363, by decide⟩ i)
        (hx i).1)
      (dxp_363 x hx)
      (P2LmainB3.L363.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨364, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨364, by decide⟩ i)
        (hx i).1)
      (dxp_364 x hx)
      (P2LmainB3.L364.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L365.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L366.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨367, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨367, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B0.L367.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨368, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨368, by decide⟩ i)
        (hx i).1)
      (dxp_368 x hx)
      (P2LmainB3.L368.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨369, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨369, by decide⟩ i)
        (hx i).1)
      (dxp_369 x hx)
      (P2LmainB3.L369.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨370, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨370, by decide⟩ i)
        (hx i).1)
      (dxp_370 x hx)
      (P2LmainB3.L370.target_pos x hx)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨371, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨371, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B0.L371.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨372, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨372, by decide⟩ i)
        (hx i).1)
      (dxp_372 x hx)
      (P2LmainB3.L372.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨373, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨373, by decide⟩ i)
        (hx i).1)
      (dxp_373 x hx)
      (P2LmainB3.L373.target_pos x hx)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L374.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L375.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L376.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨377, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨377, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B0.L377.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨378, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨378, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B0.L378.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨379, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨379, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B0.L379.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L380.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨381, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨381, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B0.L381.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨382, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨382, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B0.L382.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_c234
      (fun i => le_trans
        (le_of_lt (show (0 : ℝ) < ((CT755Cell0.leafLo ⟨383, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨383, by decide⟩ i))
        (hx i).1)
      (by
        have h := P2Lc234B0.L383.target_pos x hx
        rw [Fcert_eq_c234] at h
        linarith)
  ·
    exact disj_s45 (by
      have h := P2Ls45B0.L384.target_pos x hx
      rw [Fcert_eq_s45] at h
      linarith)
  ·
    exact disj_s56 (by
      have h := P2Ls56B0.L385.target_pos x hx
      rw [Fcert_eq_s56] at h
      linarith)

/-- **Cell cover**: the whole cell box satisfies the cover predicate. -/
theorem cell_cover (x : Fin 6 → ℝ) (hx : (SB755.cellBox 0).mem x) :
    SB755.P x :=
  CT755Cell0.coverTree_covers (fun j => all_leaves j) x hx

end

#print axioms cell_cover

end RT755Cell0
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
