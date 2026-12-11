/-
Kepler.Nli.OxCompact.Masters.MasterM1 — Master Theorem M1 (`Q` Quarter Regimes: `Q_L` 24 slices + `Q_H` 114 slices = 138 slices).

Also exports the 4 merged `Q/H` wing-concavity theorems (`d2_QH_L_{lo,hi}`, `d2_QH_H_{lo,hi}`)
reused verbatim by `MasterM2` and `MasterM4` via exact `Q ↔ H` scale invariance!
-/
import Kepler.Nli.OxCompact.Masters.MasterCommon
import Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_L_merged_d2_lo_Tree
import Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_L_merged_d2_hi_Tree
import Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_H_merged_d2_lo_Tree
import Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_H_merged_d2_hi_Tree
import Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree
import Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree

namespace Kepler.Nli.OxCompact.Masters

open OxI Kepler.Nli.Engines.OxCompact
open Kepler.Nli.OxCompact.Masters.Shards.WingCfg
open Kepler.Nli.OxCompact.Masters.Shards.M2DCfg

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

theorem d2_QH_L_lo : ∀ x, (tBox root_QH_L_merged_d2_lo).mem x → 0 < oxD2WingTarget cfg_QH_L_merged_d2_lo x := by
  refine oxD2Wing_pos_of_compact cfg_QH_L_merged_d2_lo root_QH_L_merged_d2_lo Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_L_merged_d2_lo_Tree.batches Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_L_merged_d2_lo_Tree.tree ?_ Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_L_merged_d2_lo_Tree.htree
  intro b hb
  simp only [Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_L_merged_d2_lo_Tree.batches, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_L_merged_d2_lo_S00.ok
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_L_merged_d2_lo_S01.ok
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_L_merged_d2_lo_S02.ok
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_L_merged_d2_lo_S03.ok
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_L_merged_d2_lo_S04.ok
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_L_merged_d2_lo_S05.ok
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_L_merged_d2_lo_S06.ok
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_L_merged_d2_lo_S07.ok
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_L_merged_d2_lo_S08.ok

theorem d2_QH_L_hi : ∀ x, (tBox root_QH_L_merged_d2_hi).mem x → 0 < oxD2WingTarget cfg_QH_L_merged_d2_hi x := by
  refine oxD2Wing_pos_of_compact cfg_QH_L_merged_d2_hi root_QH_L_merged_d2_hi Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_L_merged_d2_hi_Tree.batches Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_L_merged_d2_hi_Tree.tree ?_ Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_L_merged_d2_hi_Tree.htree
  intro b hb
  simp only [Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_L_merged_d2_hi_Tree.batches, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_L_merged_d2_hi_S00.ok
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_L_merged_d2_hi_S01.ok
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_L_merged_d2_hi_S02.ok
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_L_merged_d2_hi_S03.ok
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_L_merged_d2_hi_S04.ok
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_L_merged_d2_hi_S05.ok
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_L_merged_d2_hi_S06.ok
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_L_merged_d2_hi_S07.ok
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_L_merged_d2_hi_S08.ok

theorem d2_QH_H_lo : ∀ x, (tBox root_QH_H_merged_d2_lo).mem x → 0 < oxD2WingTarget cfg_QH_H_merged_d2_lo x := by
  refine oxD2Wing_pos_of_compact cfg_QH_H_merged_d2_lo root_QH_H_merged_d2_lo Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_H_merged_d2_lo_Tree.batches Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_H_merged_d2_lo_Tree.tree ?_ Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_H_merged_d2_lo_Tree.htree
  intro b hb
  simp only [Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_H_merged_d2_lo_Tree.batches, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_H_merged_d2_lo_S00.ok
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_H_merged_d2_lo_S01.ok
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_H_merged_d2_lo_S02.ok
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_H_merged_d2_lo_S03.ok
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_H_merged_d2_lo_S04.ok
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_H_merged_d2_lo_S05.ok
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_H_merged_d2_lo_S06.ok
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_H_merged_d2_lo_S07.ok
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_H_merged_d2_lo_S08.ok
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_H_merged_d2_lo_S09.ok
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_H_merged_d2_lo_S10.ok
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_H_merged_d2_lo_S11.ok
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_H_merged_d2_lo_S12.ok
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_H_merged_d2_lo_S13.ok
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_H_merged_d2_lo_S14.ok
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_H_merged_d2_lo_S15.ok
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_H_merged_d2_lo_S16.ok

theorem d2_QH_H_hi : ∀ x, (tBox root_QH_H_merged_d2_hi).mem x → 0 < oxD2WingTarget cfg_QH_H_merged_d2_hi x := by
  refine oxD2Wing_pos_of_compact cfg_QH_H_merged_d2_hi root_QH_H_merged_d2_hi Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_H_merged_d2_hi_Tree.batches Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_H_merged_d2_hi_Tree.tree ?_ Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_H_merged_d2_hi_Tree.htree
  intro b hb
  simp only [Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_H_merged_d2_hi_Tree.batches, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_H_merged_d2_hi_S00.ok
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_H_merged_d2_hi_S01.ok
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_H_merged_d2_hi_S02.ok
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_H_merged_d2_hi_S03.ok
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_H_merged_d2_hi_S04.ok
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_H_merged_d2_hi_S05.ok
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_H_merged_d2_hi_S06.ok
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_H_merged_d2_hi_S07.ok
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_H_merged_d2_hi_S08.ok
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_H_merged_d2_hi_S09.ok
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_H_merged_d2_hi_S10.ok
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_H_merged_d2_hi_S11.ok
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_H_merged_d2_hi_S12.ok
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_H_merged_d2_hi_S13.ok
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_H_merged_d2_hi_S14.ok
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_H_merged_d2_hi_S15.ok
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_H_merged_d2_hi_S16.ok
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_H_merged_d2_hi_S17.ok

private theorem m2d_Q_L_lo : ∀ (k : Fin 7) (y1 y4 : ℝ),
    (qrToQ (root2_Q_L.lo 0) : ℝ) ≤ y1 → y1 ≤ (qrToQ (root2_Q_L.hi 0) : ℝ) →
    (qrToQ (root2_Q_L.lo 1) : ℝ) ≤ y4 → y4 ≤ (qrToQ (root2_Q_L.hi 1) : ℝ) →
    let w := cornerWingsQR k
    evalPoly2D (pLo_Q_L k) y1 y4 <
      oxGenFCfg (cornerOxCfg ⟨false, true, true, cdLo_Q_L, w.1, w.2.1, w.2.2.1, w.2.2.2, pLo_Q_L k⟩) (cornerVec6 k y1 y4) := by
  intro k y1 y4 h1l h1h h4l h4h
  fin_cases k
  · refine oxCorner2D_gt_poly cfgLo_Q_L_0 root2_Q_L Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.batches_lo_0 Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.tree_lo_0 Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.hroot_lo_0 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.htree_lo_0 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.batches_lo_0, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_S00.ok_lo_0_0
    · exact Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_S01.ok_lo_0_1
    · exact Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_S02.ok_lo_0_2
    · exact Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_S03.ok_lo_0_3
    · exact Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_S04.ok_lo_0_4
    · exact Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_S05.ok_lo_0_5
    · exact Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_S06.ok_lo_0_6
  · refine oxCorner2D_gt_poly cfgLo_Q_L_1 root2_Q_L Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.batches_lo_1 Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.tree_lo_1 Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.hroot_lo_1 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.htree_lo_1 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.batches_lo_1, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_S08.ok_lo_1_0
  · refine oxCorner2D_gt_poly cfgLo_Q_L_2 root2_Q_L Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.batches_lo_2 Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.tree_lo_2 Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.hroot_lo_2 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.htree_lo_2 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.batches_lo_2, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_S09.ok_lo_2_0
  · refine oxCorner2D_gt_poly cfgLo_Q_L_3 root2_Q_L Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.batches_lo_3 Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.tree_lo_3 Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.hroot_lo_3 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.htree_lo_3 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.batches_lo_3, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_S09.ok_lo_3_0
  · refine oxCorner2D_gt_poly cfgLo_Q_L_4 root2_Q_L Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.batches_lo_4 Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.tree_lo_4 Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.hroot_lo_4 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.htree_lo_4 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.batches_lo_4, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_S09.ok_lo_4_0
  · refine oxCorner2D_gt_poly cfgLo_Q_L_5 root2_Q_L Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.batches_lo_5 Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.tree_lo_5 Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.hroot_lo_5 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.htree_lo_5 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.batches_lo_5, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_S10.ok_lo_5_0
  · refine oxCorner2D_gt_poly cfgLo_Q_L_6 root2_Q_L Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.batches_lo_6 Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.tree_lo_6 Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.hroot_lo_6 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.htree_lo_6 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.batches_lo_6, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_S10.ok_lo_6_0

private theorem m2d_Q_L_hi : ∀ (k : Fin 7) (y1 y4 : ℝ),
    (qrToQ (root2_Q_L.lo 0) : ℝ) ≤ y1 → y1 ≤ (qrToQ (root2_Q_L.hi 0) : ℝ) →
    (qrToQ (root2_Q_L.lo 1) : ℝ) ≤ y4 → y4 ≤ (qrToQ (root2_Q_L.hi 1) : ℝ) →
    let w := cornerWingsQR k
    evalPoly2D (pHi_Q_L k) y1 y4 <
      oxGenFCfg (cornerOxCfg ⟨false, true, true, cdHi_Q_L, w.1, w.2.1, w.2.2.1, w.2.2.2, pHi_Q_L k⟩) (cornerVec6 k y1 y4) := by
  intro k y1 y4 h1l h1h h4l h4h
  fin_cases k
  · refine oxCorner2D_gt_poly cfgHi_Q_L_0 root2_Q_L Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.batches_hi_0 Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.tree_hi_0 Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.hroot_hi_0 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.htree_hi_0 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.batches_hi_0, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_S07.ok_hi_0_0
  · refine oxCorner2D_gt_poly cfgHi_Q_L_1 root2_Q_L Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.batches_hi_1 Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.tree_hi_1 Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.hroot_hi_1 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.htree_hi_1 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.batches_hi_1, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_S08.ok_hi_1_0
  · refine oxCorner2D_gt_poly cfgHi_Q_L_2 root2_Q_L Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.batches_hi_2 Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.tree_hi_2 Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.hroot_hi_2 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.htree_hi_2 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.batches_hi_2, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_S09.ok_hi_2_0
  · refine oxCorner2D_gt_poly cfgHi_Q_L_3 root2_Q_L Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.batches_hi_3 Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.tree_hi_3 Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.hroot_hi_3 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.htree_hi_3 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.batches_hi_3, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_S09.ok_hi_3_0
  · refine oxCorner2D_gt_poly cfgHi_Q_L_4 root2_Q_L Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.batches_hi_4 Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.tree_hi_4 Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.hroot_hi_4 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.htree_hi_4 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.batches_hi_4, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_S09.ok_hi_4_0
  · refine oxCorner2D_gt_poly cfgHi_Q_L_5 root2_Q_L Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.batches_hi_5 Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.tree_hi_5 Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.hroot_hi_5 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.htree_hi_5 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.batches_hi_5, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_S10.ok_hi_5_0
  · refine oxCorner2D_gt_poly cfgHi_Q_L_6 root2_Q_L Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.batches_hi_6 Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.tree_hi_6 Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.hroot_hi_6 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.htree_hi_6 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.batches_hi_6, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_S10.ok_hi_6_0

private theorem m2d_Q_H_lo : ∀ (k : Fin 7) (y1 y4 : ℝ),
    (qrToQ (root2_Q_H.lo 0) : ℝ) ≤ y1 → y1 ≤ (qrToQ (root2_Q_H.hi 0) : ℝ) →
    (qrToQ (root2_Q_H.lo 1) : ℝ) ≤ y4 → y4 ≤ (qrToQ (root2_Q_H.hi 1) : ℝ) →
    let w := cornerWingsQR k
    evalPoly2D (pLo_Q_H k) y1 y4 <
      oxGenFCfg (cornerOxCfg ⟨false, false, true, cdLo_Q_H, w.1, w.2.1, w.2.2.1, w.2.2.2, pLo_Q_H k⟩) (cornerVec6 k y1 y4) := by
  intro k y1 y4 h1l h1h h4l h4h
  fin_cases k
  · refine oxCorner2D_gt_poly cfgLo_Q_H_0 root2_Q_H Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.batches_lo_0 Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.tree_lo_0 Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.hroot_lo_0 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.htree_lo_0 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.batches_lo_0, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_S00.ok_lo_0_0
    · exact Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_S01.ok_lo_0_1
    · exact Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_S02.ok_lo_0_2
    · exact Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_S03.ok_lo_0_3
    · exact Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_S04.ok_lo_0_4
    · exact Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_S05.ok_lo_0_5
    · exact Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_S06.ok_lo_0_6
    · exact Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_S07.ok_lo_0_7
    · exact Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_S08.ok_lo_0_8
    · exact Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_S09.ok_lo_0_9
    · exact Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_S10.ok_lo_0_10
    · exact Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_S11.ok_lo_0_11
    · exact Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_S12.ok_lo_0_12
    · exact Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_S13.ok_lo_0_13
    · exact Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_S14.ok_lo_0_14
    · exact Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_S15.ok_lo_0_15
  · refine oxCorner2D_gt_poly cfgLo_Q_H_1 root2_Q_H Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.batches_lo_1 Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.tree_lo_1 Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.hroot_lo_1 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.htree_lo_1 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.batches_lo_1, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_S20.ok_lo_1_0
  · refine oxCorner2D_gt_poly cfgLo_Q_H_2 root2_Q_H Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.batches_lo_2 Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.tree_lo_2 Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.hroot_lo_2 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.htree_lo_2 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.batches_lo_2, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_S22.ok_lo_2_0
    · exact Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_S23.ok_lo_2_1
    · exact Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_S24.ok_lo_2_2
  · refine oxCorner2D_gt_poly cfgLo_Q_H_3 root2_Q_H Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.batches_lo_3 Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.tree_lo_3 Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.hroot_lo_3 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.htree_lo_3 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.batches_lo_3, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_S27.ok_lo_3_0
  · refine oxCorner2D_gt_poly cfgLo_Q_H_4 root2_Q_H Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.batches_lo_4 Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.tree_lo_4 Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.hroot_lo_4 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.htree_lo_4 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.batches_lo_4, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_S27.ok_lo_4_0
  · refine oxCorner2D_gt_poly cfgLo_Q_H_5 root2_Q_H Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.batches_lo_5 Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.tree_lo_5 Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.hroot_lo_5 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.htree_lo_5 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.batches_lo_5, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_S28.ok_lo_5_0
  · refine oxCorner2D_gt_poly cfgLo_Q_H_6 root2_Q_H Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.batches_lo_6 Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.tree_lo_6 Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.hroot_lo_6 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.htree_lo_6 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.batches_lo_6, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_S28.ok_lo_6_0

private theorem m2d_Q_H_hi : ∀ (k : Fin 7) (y1 y4 : ℝ),
    (qrToQ (root2_Q_H.lo 0) : ℝ) ≤ y1 → y1 ≤ (qrToQ (root2_Q_H.hi 0) : ℝ) →
    (qrToQ (root2_Q_H.lo 1) : ℝ) ≤ y4 → y4 ≤ (qrToQ (root2_Q_H.hi 1) : ℝ) →
    let w := cornerWingsQR k
    evalPoly2D (pHi_Q_H k) y1 y4 <
      oxGenFCfg (cornerOxCfg ⟨false, false, true, cdHi_Q_H, w.1, w.2.1, w.2.2.1, w.2.2.2, pHi_Q_H k⟩) (cornerVec6 k y1 y4) := by
  intro k y1 y4 h1l h1h h4l h4h
  fin_cases k
  · refine oxCorner2D_gt_poly cfgHi_Q_H_0 root2_Q_H Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.batches_hi_0 Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.tree_hi_0 Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.hroot_hi_0 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.htree_hi_0 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.batches_hi_0, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_S16.ok_hi_0_0
    · exact Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_S17.ok_hi_0_1
    · exact Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_S18.ok_hi_0_2
    · exact Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_S19.ok_hi_0_3
    · exact Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_S20.ok_hi_0_4
  · refine oxCorner2D_gt_poly cfgHi_Q_H_1 root2_Q_H Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.batches_hi_1 Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.tree_hi_1 Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.hroot_hi_1 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.htree_hi_1 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.batches_hi_1, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_S21.ok_hi_1_0
  · refine oxCorner2D_gt_poly cfgHi_Q_H_2 root2_Q_H Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.batches_hi_2 Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.tree_hi_2 Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.hroot_hi_2 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.htree_hi_2 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.batches_hi_2, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_S25.ok_hi_2_0
    · exact Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_S26.ok_hi_2_1
  · refine oxCorner2D_gt_poly cfgHi_Q_H_3 root2_Q_H Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.batches_hi_3 Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.tree_hi_3 Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.hroot_hi_3 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.htree_hi_3 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.batches_hi_3, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_S27.ok_hi_3_0
  · refine oxCorner2D_gt_poly cfgHi_Q_H_4 root2_Q_H Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.batches_hi_4 Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.tree_hi_4 Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.hroot_hi_4 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.htree_hi_4 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.batches_hi_4, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_S28.ok_hi_4_0
  · refine oxCorner2D_gt_poly cfgHi_Q_H_5 root2_Q_H Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.batches_hi_5 Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.tree_hi_5 Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.hroot_hi_5 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.htree_hi_5 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.batches_hi_5, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_S28.ok_hi_5_0
  · refine oxCorner2D_gt_poly cfgHi_Q_H_6 root2_Q_H Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.batches_hi_6 Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.tree_hi_6 Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.hroot_hi_6 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.htree_hi_6 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.batches_hi_6, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_S28.ok_hi_6_0

/-- **Master Theorem M1a (`Q_L`)**: covers all 24 quarter slices with `y1 ∈ [2.4635, 2.52]`. -/
theorem master_Q_L {cB cA cBb cC a1 b1 a4 b4 : QR}
    (hbern : checkSlice7Corners cdLo_Q_L cdHi_Q_L pLo_Q_L pHi_Q_L false cB cA cBb cC a1 b1 a4 b4 = true)
    (hsub1 : (qrToQ (root2_Q_L.lo 0) : ℝ) ≤ (qrToQ a1 : ℝ) ∧ (qrToQ b1 : ℝ) ≤ (qrToQ (root2_Q_L.hi 0) : ℝ))
    (hsub4 : (qrToQ (root2_Q_L.lo 1) : ℝ) ≤ (qrToQ a4 : ℝ) ∧ (qrToQ b4 : ℝ) ≤ (qrToQ (root2_Q_L.hi 1) : ℝ))
    {x : Fin 6 → ℝ}
    (hx0 : (qrToQ a1 : ℝ) ≤ x 0 ∧ x 0 ≤ (qrToQ b1 : ℝ))
    (hx1 : (qrToQ wLoQR : ℝ) ≤ x 1 ∧ x 1 ≤ (qrToQ wHiQR : ℝ))
    (hx2 : (qrToQ wLoQR : ℝ) ≤ x 2 ∧ x 2 ≤ (qrToQ wHiQR : ℝ))
    (hx3 : (qrToQ a4 : ℝ) ≤ x 3 ∧ x 3 ≤ (qrToQ b4 : ℝ))
    (hx4 : (qrToQ wLoQR : ℝ) ≤ x 4 ∧ x 4 ≤ (qrToQ wHiQR : ℝ))
    (hx5 : (qrToQ wLoQR : ℝ) ≤ x 5 ∧ x 5 ≤ (qrToQ wHiQR : ℝ)) :
    0 < oxGenFCfg ⟨false, false, vec6 true true true true true true, cB, cA, cBb, cC⟩ x :=
  master_d2_regime_close false true true root_QH_L_merged_d2_lo root2_Q_L
    cdLo_Q_L cdHi_Q_L pLo_Q_L pHi_Q_L cfg_QH_L_merged_d2_lo cfg_QH_L_merged_d2_hi
    (by rw [← checkDerivRootCoreB_eq]; exact Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_L_merged_d2_lo_Tree.hrootB)
    ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl
    (by dsimp [cfg_QH_L_merged_d2_lo, cdLo_Q_L]; simp only [qrToQ_eq_div]; norm_num)
    (by dsimp [cfg_QH_L_merged_d2_hi, cdHi_Q_L]; simp only [qrToQ_eq_div]; norm_num)
    ⟨rfl, rfl,
      by dsimp [root_QH_L_merged_d2_lo, root2_Q_L, vec6, vec2]; simp only [qrToQ_eq_div]; norm_num,
      by dsimp [root_QH_L_merged_d2_lo, root2_Q_L, vec6, vec2]; simp only [qrToQ_eq_div]; norm_num⟩
    d2_QH_L_lo d2_QH_L_hi m2d_Q_L_lo m2d_Q_L_hi
    hbern hsub1 hsub4 hx0 hx1 hx2 hx3 hx4 hx5

/-- **Master Theorem M1b (`Q_H`)**: covers all 114 quarter slices with `y1 ∈ [2.52, 2.6508]`. -/
theorem master_Q_H {cB cA cBb cC a1 b1 a4 b4 : QR}
    (hbern : checkSlice7Corners cdLo_Q_H cdHi_Q_H pLo_Q_H pHi_Q_H false cB cA cBb cC a1 b1 a4 b4 = true)
    (hsub1 : (qrToQ (root2_Q_H.lo 0) : ℝ) ≤ (qrToQ a1 : ℝ) ∧ (qrToQ b1 : ℝ) ≤ (qrToQ (root2_Q_H.hi 0) : ℝ))
    (hsub4 : (qrToQ (root2_Q_H.lo 1) : ℝ) ≤ (qrToQ a4 : ℝ) ∧ (qrToQ b4 : ℝ) ≤ (qrToQ (root2_Q_H.hi 1) : ℝ))
    {x : Fin 6 → ℝ}
    (hx0 : (qrToQ a1 : ℝ) ≤ x 0 ∧ x 0 ≤ (qrToQ b1 : ℝ))
    (hx1 : (qrToQ wLoQR : ℝ) ≤ x 1 ∧ x 1 ≤ (qrToQ wHiQR : ℝ))
    (hx2 : (qrToQ wLoQR : ℝ) ≤ x 2 ∧ x 2 ≤ (qrToQ wHiQR : ℝ))
    (hx3 : (qrToQ a4 : ℝ) ≤ x 3 ∧ x 3 ≤ (qrToQ b4 : ℝ))
    (hx4 : (qrToQ wLoQR : ℝ) ≤ x 4 ∧ x 4 ≤ (qrToQ wHiQR : ℝ))
    (hx5 : (qrToQ wLoQR : ℝ) ≤ x 5 ∧ x 5 ≤ (qrToQ wHiQR : ℝ)) :
    0 < oxGenFCfg ⟨false, false, vec6 false true true true true true, cB, cA, cBb, cC⟩ x :=
  master_d2_regime_close false false true root_QH_H_merged_d2_lo root2_Q_H
    cdLo_Q_H cdHi_Q_H pLo_Q_H pHi_Q_H cfg_QH_H_merged_d2_lo cfg_QH_H_merged_d2_hi
    (by rw [← checkDerivRootCoreB_eq]; exact Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_H_merged_d2_lo_Tree.hrootB)
    ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl
    (by dsimp [cfg_QH_H_merged_d2_lo, cdLo_Q_H]; simp only [qrToQ_eq_div]; norm_num)
    (by dsimp [cfg_QH_H_merged_d2_hi, cdHi_Q_H]; simp only [qrToQ_eq_div]; norm_num)
    ⟨rfl, rfl,
      by dsimp [root_QH_H_merged_d2_lo, root2_Q_H, vec6, vec2]; simp only [qrToQ_eq_div]; norm_num,
      by dsimp [root_QH_H_merged_d2_lo, root2_Q_H, vec6, vec2]; simp only [qrToQ_eq_div]; norm_num⟩
    d2_QH_H_lo d2_QH_H_hi m2d_Q_H_lo m2d_Q_H_hi
    hbern hsub1 hsub4 hx0 hx1 hx2 hx3 hx4 hx5

end Kepler.Nli.OxCompact.Masters
