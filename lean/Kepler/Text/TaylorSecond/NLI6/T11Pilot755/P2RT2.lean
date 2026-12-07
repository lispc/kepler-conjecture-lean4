/-
P2RT2 — lane `t11-222-srccompact-w1` (2026-12-07).

Cell 2: 81 leaves (main:9, c234:11, c126:19, c135:20, s45:3, s56:19).
Per-leaf disjunct dispatch + the cell cover through `CT755Cell2.coverTree`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.DeltaXTaylor
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Disj
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc126B0
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc135B0
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc234B0
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Lc234B1
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB5
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB6
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Ls45B0
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Ls56B0

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot755
namespace RT755Cell2

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero toQ_lt toQ_dZero)

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section

/-- Every cell leaf box has a strictly positive lower corner. -/
theorem leafLo_pos (j : Fin 81) (i : Fin 6) :
    (0 : ℚ) < ((CT755Cell2.leafLo j i).toQ) := by
  have h : (dZero.lt (CT755Cell2.leafLo j i)) = true := by
    revert j i
    decide +kernel
  have h2 := (toQ_lt dZero (CT755Cell2.leafLo j i)).mp h
  rwa [toQ_dZero] at h2

/-- `0 < x i` on any cell leaf box. -/
theorem leaf_hpos {j : Fin 81} {x : Fin 6 → ℝ}
    (hx : (CT755Cell2.leafB j).mem x) : ∀ i, 0 < x i :=
  fun i => lt_of_lt_of_le
    (show (0 : ℝ) < ((CT755Cell2.leafLo j i).toQ : ℝ) by
      exact_mod_cast leafLo_pos j i)
    (hx i).1

/-- `0 ≤ x i` on any cell leaf box. -/
theorem leaf_hnonneg {j : Fin 81} {x : Fin 6 → ℝ}
    (hx : (CT755Cell2.leafB j).mem x) : ∀ i, 0 ≤ x i :=
  fun i => le_of_lt (leaf_hpos hx i)

theorem dxp_590 (x : Fin 6 → ℝ) (hx : (CT755Cell2.leafB ⟨35, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell2.leafLo ⟨35, by decide⟩ i) (CT755Cell2.leafHi ⟨35, by decide⟩ i)) (fun i => halfQ (CT755Cell2.leafLo ⟨35, by decide⟩ i) (CT755Cell2.leafHi ⟨35, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_591 (x : Fin 6 → ℝ) (hx : (CT755Cell2.leafB ⟨36, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell2.leafLo ⟨36, by decide⟩ i) (CT755Cell2.leafHi ⟨36, by decide⟩ i)) (fun i => halfQ (CT755Cell2.leafLo ⟨36, by decide⟩ i) (CT755Cell2.leafHi ⟨36, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_593 (x : Fin 6 → ℝ) (hx : (CT755Cell2.leafB ⟨38, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell2.leafLo ⟨38, by decide⟩ i) (CT755Cell2.leafHi ⟨38, by decide⟩ i)) (fun i => halfQ (CT755Cell2.leafLo ⟨38, by decide⟩ i) (CT755Cell2.leafHi ⟨38, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_594 (x : Fin 6 → ℝ) (hx : (CT755Cell2.leafB ⟨39, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell2.leafLo ⟨39, by decide⟩ i) (CT755Cell2.leafHi ⟨39, by decide⟩ i)) (fun i => halfQ (CT755Cell2.leafLo ⟨39, by decide⟩ i) (CT755Cell2.leafHi ⟨39, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_595 (x : Fin 6 → ℝ) (hx : (CT755Cell2.leafB ⟨40, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell2.leafLo ⟨40, by decide⟩ i) (CT755Cell2.leafHi ⟨40, by decide⟩ i)) (fun i => halfQ (CT755Cell2.leafLo ⟨40, by decide⟩ i) (CT755Cell2.leafHi ⟨40, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_599 (x : Fin 6 → ℝ) (hx : (CT755Cell2.leafB ⟨44, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell2.leafLo ⟨44, by decide⟩ i) (CT755Cell2.leafHi ⟨44, by decide⟩ i)) (fun i => halfQ (CT755Cell2.leafLo ⟨44, by decide⟩ i) (CT755Cell2.leafHi ⟨44, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_602 (x : Fin 6 → ℝ) (hx : (CT755Cell2.leafB ⟨47, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell2.leafLo ⟨47, by decide⟩ i) (CT755Cell2.leafHi ⟨47, by decide⟩ i)) (fun i => halfQ (CT755Cell2.leafLo ⟨47, by decide⟩ i) (CT755Cell2.leafHi ⟨47, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_604 (x : Fin 6 → ℝ) (hx : (CT755Cell2.leafB ⟨49, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell2.leafLo ⟨49, by decide⟩ i) (CT755Cell2.leafHi ⟨49, by decide⟩ i)) (fun i => halfQ (CT755Cell2.leafLo ⟨49, by decide⟩ i) (CT755Cell2.leafHi ⟨49, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)
theorem dxp_605 (x : Fin 6 → ℝ) (hx : (CT755Cell2.leafB ⟨50, by decide⟩).mem x) : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor (fun i => midQ (CT755Cell2.leafLo ⟨50, by decide⟩ i) (CT755Cell2.leafHi ⟨50, by decide⟩ i)) (fun i => halfQ (CT755Cell2.leafLo ⟨50, by decide⟩ i) (CT755Cell2.leafHi ⟨50, by decide⟩ i)) x (by decide +kernel) (fun i => abs_center_of_mem (hx i).1 (hx i).2) (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- The cell leaves as one dispatch. -/
theorem all_leaves (j : Fin 81) : ∀ x : Fin 6 → ℝ,
    (CT755Cell2.leafB j).mem x → SB755.P x := by
  intro x hx
  fin_cases j
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B0.L555.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_s56 (by have h := P2Ls56B0.L556.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B0.L557.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_s56 (by have h := P2Ls56B0.L558.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B0.L559.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_s56 (by have h := P2Ls56B0.L560.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_s56 (by have h := P2Ls56B0.L561.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B0.L562.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B0.L563.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_s56 (by have h := P2Ls56B0.L564.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B0.L565.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B0.L566.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_s56 (by have h := P2Ls56B0.L567.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_s56 (by have h := P2Ls56B0.L568.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B0.L569.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B0.L570.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B0.L571.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_s56 (by have h := P2Ls56B0.L572.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_s56 (by have h := P2Ls56B0.L573.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B0.L574.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B0.L575.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_s56 (by have h := P2Ls56B0.L576.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B0.L577.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B0.L578.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_s56 (by have h := P2Ls56B0.L579.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_s56 (by have h := P2Ls56B0.L580.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B0.L581.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B0.L582.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_s56 (by have h := P2Ls56B0.L583.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B0.L584.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B0.L585.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_s56 (by have h := P2Ls56B0.L586.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_s56 (by have h := P2Ls56B0.L587.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B0.L588.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B0.L589.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_590 x hx) (P2LmainB5.L590.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_591 x hx) (P2LmainB5.L591.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B0.L592.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_593 x hx) (P2LmainB5.L593.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_594 x hx) (P2LmainB6.L594.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_595 x hx) (P2LmainB6.L595.target_pos x hx)
  · exact disj_s56 (by have h := P2Ls56B0.L596.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B0.L597.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B0.L598.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_599 x hx) (P2LmainB6.L599.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B0.L600.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B1.L601.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_602 x hx) (P2LmainB6.L602.target_pos x hx)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B0.L603.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_main (leaf_hpos hx) (dxp_604 x hx) (P2LmainB6.L604.target_pos x hx)
  · exact disj_main (leaf_hpos hx) (dxp_605 x hx) (P2LmainB6.L605.target_pos x hx)
  · exact disj_s56 (by have h := P2Ls56B0.L606.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B0.L607.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B0.L608.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B0.L609.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B0.L610.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B0.L611.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B0.L612.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B0.L613.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B0.L614.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B0.L615.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B0.L616.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B0.L617.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B0.L618.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B0.L619.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B1.L620.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B1.L621.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B1.L622.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_s45 (by have h := P2Ls45B0.L623.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_s56 (by have h := P2Ls56B0.L624.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B1.L625.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B1.L626.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B1.L627.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_s45 (by have h := P2Ls45B0.L628.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_s56 (by have h := P2Ls56B0.L629.target_pos x hx; rw [Fcert_eq_s56] at h; linarith)
  · exact disj_c135 (leaf_hnonneg hx) (by have h := P2Lc135B0.L630.target_pos x hx; rw [Fcert_eq_c135] at h; linarith)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B1.L631.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B1.L632.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_c234 (leaf_hnonneg hx) (by have h := P2Lc234B1.L633.target_pos x hx; rw [Fcert_eq_c234] at h; linarith)
  · exact disj_s45 (by have h := P2Ls45B0.L634.target_pos x hx; rw [Fcert_eq_s45] at h; linarith)
  · exact disj_c126 (leaf_hnonneg hx) (by have h := P2Lc126B0.L635.target_pos x hx; rw [Fcert_eq_c126] at h; linarith)

/-- **Cell cover**: the whole cell box satisfies the cover predicate. -/
theorem cell_cover (x : Fin 6 → ℝ) (hx : (SB755.cellBox 2).mem x) :
    SB755.P x :=
  CT755Cell2.coverTree_covers (fun j => all_leaves j) x hx

end

#print axioms cell_cover

end RT755Cell2
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
