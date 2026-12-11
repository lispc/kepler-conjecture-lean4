/-
Kepler.Nli.OxCompact.Masters.MasterM3 — Master Theorem M3 (`H_y4 ≥ 2·h0, B < 0`: `H_LH_neg` 1 slice + `H_HH_neg` 17 slices = 18 slices).
-/
import Kepler.Nli.OxCompact.Masters.MasterCommon
import Kepler.Nli.OxCompact.Masters.Shards.Wing_H_LH_neg_d2_lo_Tree
import Kepler.Nli.OxCompact.Masters.Shards.Wing_H_LH_neg_d2_hi_Tree
import Kepler.Nli.OxCompact.Masters.Shards.Wing_H_HH_neg_d2_lo_Tree
import Kepler.Nli.OxCompact.Masters.Shards.Wing_H_HH_neg_d2_hi_Tree
import Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_Tree
import Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_Tree

namespace Kepler.Nli.OxCompact.Masters

open OxI Kepler.Nli.Engines.OxCompact
open Kepler.Nli.OxCompact.Masters.Shards.WingCfg
open Kepler.Nli.OxCompact.Masters.Shards.M2DCfg

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

theorem d2_H_LH_neg_lo : ∀ x, (tBox root_H_LH_neg_d2_lo).mem x → 0 < oxD2WingTarget cfg_H_LH_neg_d2_lo x := by
  refine oxD2Wing_pos_of_compact cfg_H_LH_neg_d2_lo root_H_LH_neg_d2_lo Kepler.Nli.OxCompact.Masters.Shards.Wing_H_LH_neg_d2_lo_Tree.batches Kepler.Nli.OxCompact.Masters.Shards.Wing_H_LH_neg_d2_lo_Tree.tree ?_ Kepler.Nli.OxCompact.Masters.Shards.Wing_H_LH_neg_d2_lo_Tree.htree
  intro b hb
  simp only [Kepler.Nli.OxCompact.Masters.Shards.Wing_H_LH_neg_d2_lo_Tree.batches, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_H_LH_neg_d2_lo_S00.ok
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_H_LH_neg_d2_lo_S01.ok
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_H_LH_neg_d2_lo_S02.ok
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_H_LH_neg_d2_lo_S03.ok

theorem d2_H_LH_neg_hi : ∀ x, (tBox root_H_LH_neg_d2_hi).mem x → 0 < oxD2WingTarget cfg_H_LH_neg_d2_hi x := by
  refine oxD2Wing_pos_of_compact cfg_H_LH_neg_d2_hi root_H_LH_neg_d2_hi Kepler.Nli.OxCompact.Masters.Shards.Wing_H_LH_neg_d2_hi_Tree.batches Kepler.Nli.OxCompact.Masters.Shards.Wing_H_LH_neg_d2_hi_Tree.tree ?_ Kepler.Nli.OxCompact.Masters.Shards.Wing_H_LH_neg_d2_hi_Tree.htree
  intro b hb
  simp only [Kepler.Nli.OxCompact.Masters.Shards.Wing_H_LH_neg_d2_hi_Tree.batches, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_H_LH_neg_d2_hi_S00.ok
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_H_LH_neg_d2_hi_S01.ok
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_H_LH_neg_d2_hi_S02.ok
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_H_LH_neg_d2_hi_S03.ok

theorem d2_H_HH_neg_lo : ∀ x, (tBox root_H_HH_neg_d2_lo).mem x → 0 < oxD2WingTarget cfg_H_HH_neg_d2_lo x := by
  refine oxD2Wing_pos_of_compact cfg_H_HH_neg_d2_lo root_H_HH_neg_d2_lo Kepler.Nli.OxCompact.Masters.Shards.Wing_H_HH_neg_d2_lo_Tree.batches Kepler.Nli.OxCompact.Masters.Shards.Wing_H_HH_neg_d2_lo_Tree.tree ?_ Kepler.Nli.OxCompact.Masters.Shards.Wing_H_HH_neg_d2_lo_Tree.htree
  intro b hb
  simp only [Kepler.Nli.OxCompact.Masters.Shards.Wing_H_HH_neg_d2_lo_Tree.batches, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_H_HH_neg_d2_lo_S00.ok
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_H_HH_neg_d2_lo_S01.ok
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_H_HH_neg_d2_lo_S02.ok
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_H_HH_neg_d2_lo_S03.ok
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_H_HH_neg_d2_lo_S04.ok
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_H_HH_neg_d2_lo_S05.ok
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_H_HH_neg_d2_lo_S06.ok

theorem d2_H_HH_neg_hi : ∀ x, (tBox root_H_HH_neg_d2_hi).mem x → 0 < oxD2WingTarget cfg_H_HH_neg_d2_hi x := by
  refine oxD2Wing_pos_of_compact cfg_H_HH_neg_d2_hi root_H_HH_neg_d2_hi Kepler.Nli.OxCompact.Masters.Shards.Wing_H_HH_neg_d2_hi_Tree.batches Kepler.Nli.OxCompact.Masters.Shards.Wing_H_HH_neg_d2_hi_Tree.tree ?_ Kepler.Nli.OxCompact.Masters.Shards.Wing_H_HH_neg_d2_hi_Tree.htree
  intro b hb
  simp only [Kepler.Nli.OxCompact.Masters.Shards.Wing_H_HH_neg_d2_hi_Tree.batches, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_H_HH_neg_d2_hi_S00.ok
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_H_HH_neg_d2_hi_S01.ok
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_H_HH_neg_d2_hi_S02.ok
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_H_HH_neg_d2_hi_S03.ok
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_H_HH_neg_d2_hi_S04.ok
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_H_HH_neg_d2_hi_S05.ok
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_H_HH_neg_d2_hi_S06.ok
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_H_HH_neg_d2_hi_S07.ok
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_H_HH_neg_d2_hi_S08.ok

private theorem m2d_H_LH_neg_lo : ∀ (k : Fin 7) (y1 y4 : ℝ),
    (qrToQ (root2_H_LH_neg.lo 0) : ℝ) ≤ y1 → y1 ≤ (qrToQ (root2_H_LH_neg.hi 0) : ℝ) →
    (qrToQ (root2_H_LH_neg.lo 1) : ℝ) ≤ y4 → y4 ≤ (qrToQ (root2_H_LH_neg.hi 1) : ℝ) →
    let w := cornerWingsQR k
    evalPoly2D (pLo_H_LH_neg k) y1 y4 <
      oxGenFCfg (cornerOxCfg ⟨true, true, false, cdLo_H_LH_neg, w.1, w.2.1, w.2.2.1, w.2.2.2, pLo_H_LH_neg k⟩) (cornerVec6 k y1 y4) := by
  intro k y1 y4 h1l h1h h4l h4h
  fin_cases k
  · refine oxCorner2D_gt_poly cfgLo_H_LH_neg_0 root2_H_LH_neg Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_Tree.batches_lo_0 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_Tree.tree_lo_0 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_Tree.hroot_lo_0 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_Tree.htree_lo_0 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_Tree.batches_lo_0, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_S00.ok_lo_0_0
    · exact Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_S01.ok_lo_0_1
  · refine oxCorner2D_gt_poly cfgLo_H_LH_neg_1 root2_H_LH_neg Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_Tree.batches_lo_1 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_Tree.tree_lo_1 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_Tree.hroot_lo_1 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_Tree.htree_lo_1 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_Tree.batches_lo_1, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_S01.ok_lo_1_0
  · refine oxCorner2D_gt_poly cfgLo_H_LH_neg_2 root2_H_LH_neg Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_Tree.batches_lo_2 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_Tree.tree_lo_2 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_Tree.hroot_lo_2 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_Tree.htree_lo_2 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_Tree.batches_lo_2, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_S01.ok_lo_2_0
  · refine oxCorner2D_gt_poly cfgLo_H_LH_neg_3 root2_H_LH_neg Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_Tree.batches_lo_3 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_Tree.tree_lo_3 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_Tree.hroot_lo_3 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_Tree.htree_lo_3 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_Tree.batches_lo_3, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_S01.ok_lo_3_0
  · refine oxCorner2D_gt_poly cfgLo_H_LH_neg_4 root2_H_LH_neg Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_Tree.batches_lo_4 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_Tree.tree_lo_4 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_Tree.hroot_lo_4 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_Tree.htree_lo_4 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_Tree.batches_lo_4, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_S01.ok_lo_4_0
  · refine oxCorner2D_gt_poly cfgLo_H_LH_neg_5 root2_H_LH_neg Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_Tree.batches_lo_5 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_Tree.tree_lo_5 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_Tree.hroot_lo_5 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_Tree.htree_lo_5 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_Tree.batches_lo_5, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_S01.ok_lo_5_0
  · refine oxCorner2D_gt_poly cfgLo_H_LH_neg_6 root2_H_LH_neg Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_Tree.batches_lo_6 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_Tree.tree_lo_6 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_Tree.hroot_lo_6 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_Tree.htree_lo_6 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_Tree.batches_lo_6, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_S01.ok_lo_6_0

private theorem m2d_H_LH_neg_hi : ∀ (k : Fin 7) (y1 y4 : ℝ),
    (qrToQ (root2_H_LH_neg.lo 0) : ℝ) ≤ y1 → y1 ≤ (qrToQ (root2_H_LH_neg.hi 0) : ℝ) →
    (qrToQ (root2_H_LH_neg.lo 1) : ℝ) ≤ y4 → y4 ≤ (qrToQ (root2_H_LH_neg.hi 1) : ℝ) →
    let w := cornerWingsQR k
    evalPoly2D (pHi_H_LH_neg k) y1 y4 <
      oxGenFCfg (cornerOxCfg ⟨true, true, false, cdHi_H_LH_neg, w.1, w.2.1, w.2.2.1, w.2.2.2, pHi_H_LH_neg k⟩) (cornerVec6 k y1 y4) := by
  intro k y1 y4 h1l h1h h4l h4h
  fin_cases k
  · refine oxCorner2D_gt_poly cfgHi_H_LH_neg_0 root2_H_LH_neg Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_Tree.batches_hi_0 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_Tree.tree_hi_0 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_Tree.hroot_hi_0 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_Tree.htree_hi_0 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_Tree.batches_hi_0, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_S01.ok_hi_0_0
  · refine oxCorner2D_gt_poly cfgHi_H_LH_neg_1 root2_H_LH_neg Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_Tree.batches_hi_1 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_Tree.tree_hi_1 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_Tree.hroot_hi_1 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_Tree.htree_hi_1 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_Tree.batches_hi_1, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_S01.ok_hi_1_0
  · refine oxCorner2D_gt_poly cfgHi_H_LH_neg_2 root2_H_LH_neg Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_Tree.batches_hi_2 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_Tree.tree_hi_2 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_Tree.hroot_hi_2 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_Tree.htree_hi_2 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_Tree.batches_hi_2, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_S01.ok_hi_2_0
  · refine oxCorner2D_gt_poly cfgHi_H_LH_neg_3 root2_H_LH_neg Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_Tree.batches_hi_3 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_Tree.tree_hi_3 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_Tree.hroot_hi_3 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_Tree.htree_hi_3 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_Tree.batches_hi_3, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_S01.ok_hi_3_0
  · refine oxCorner2D_gt_poly cfgHi_H_LH_neg_4 root2_H_LH_neg Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_Tree.batches_hi_4 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_Tree.tree_hi_4 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_Tree.hroot_hi_4 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_Tree.htree_hi_4 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_Tree.batches_hi_4, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_S01.ok_hi_4_0
  · refine oxCorner2D_gt_poly cfgHi_H_LH_neg_5 root2_H_LH_neg Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_Tree.batches_hi_5 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_Tree.tree_hi_5 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_Tree.hroot_hi_5 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_Tree.htree_hi_5 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_Tree.batches_hi_5, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_S01.ok_hi_5_0
  · refine oxCorner2D_gt_poly cfgHi_H_LH_neg_6 root2_H_LH_neg Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_Tree.batches_hi_6 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_Tree.tree_hi_6 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_Tree.hroot_hi_6 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_Tree.htree_hi_6 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_Tree.batches_hi_6, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.M2D_H_LH_neg_S01.ok_hi_6_0

private theorem m2d_H_HH_neg_lo : ∀ (k : Fin 7) (y1 y4 : ℝ),
    (qrToQ (root2_H_HH_neg.lo 0) : ℝ) ≤ y1 → y1 ≤ (qrToQ (root2_H_HH_neg.hi 0) : ℝ) →
    (qrToQ (root2_H_HH_neg.lo 1) : ℝ) ≤ y4 → y4 ≤ (qrToQ (root2_H_HH_neg.hi 1) : ℝ) →
    let w := cornerWingsQR k
    evalPoly2D (pLo_H_HH_neg k) y1 y4 <
      oxGenFCfg (cornerOxCfg ⟨true, false, false, cdLo_H_HH_neg, w.1, w.2.1, w.2.2.1, w.2.2.2, pLo_H_HH_neg k⟩) (cornerVec6 k y1 y4) := by
  intro k y1 y4 h1l h1h h4l h4h
  fin_cases k
  · refine oxCorner2D_gt_poly cfgLo_H_HH_neg_0 root2_H_HH_neg Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_Tree.batches_lo_0 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_Tree.tree_lo_0 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_Tree.hroot_lo_0 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_Tree.htree_lo_0 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_Tree.batches_lo_0, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_S00.ok_lo_0_0
    · exact Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_S01.ok_lo_0_1
    · exact Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_S02.ok_lo_0_2
    · exact Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_S03.ok_lo_0_3
  · refine oxCorner2D_gt_poly cfgLo_H_HH_neg_1 root2_H_HH_neg Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_Tree.batches_lo_1 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_Tree.tree_lo_1 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_Tree.hroot_lo_1 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_Tree.htree_lo_1 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_Tree.batches_lo_1, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_S14.ok_lo_1_0
  · refine oxCorner2D_gt_poly cfgLo_H_HH_neg_2 root2_H_HH_neg Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_Tree.batches_lo_2 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_Tree.tree_lo_2 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_Tree.hroot_lo_2 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_Tree.htree_lo_2 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_Tree.batches_lo_2, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_S15.ok_lo_2_0
  · refine oxCorner2D_gt_poly cfgLo_H_HH_neg_3 root2_H_HH_neg Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_Tree.batches_lo_3 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_Tree.tree_lo_3 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_Tree.hroot_lo_3 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_Tree.htree_lo_3 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_Tree.batches_lo_3, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_S15.ok_lo_3_0
  · refine oxCorner2D_gt_poly cfgLo_H_HH_neg_4 root2_H_HH_neg Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_Tree.batches_lo_4 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_Tree.tree_lo_4 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_Tree.hroot_lo_4 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_Tree.htree_lo_4 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_Tree.batches_lo_4, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_S16.ok_lo_4_0
  · refine oxCorner2D_gt_poly cfgLo_H_HH_neg_5 root2_H_HH_neg Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_Tree.batches_lo_5 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_Tree.tree_lo_5 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_Tree.hroot_lo_5 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_Tree.htree_lo_5 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_Tree.batches_lo_5, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_S16.ok_lo_5_0
  · refine oxCorner2D_gt_poly cfgLo_H_HH_neg_6 root2_H_HH_neg Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_Tree.batches_lo_6 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_Tree.tree_lo_6 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_Tree.hroot_lo_6 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_Tree.htree_lo_6 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_Tree.batches_lo_6, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_S16.ok_lo_6_0

private theorem m2d_H_HH_neg_hi : ∀ (k : Fin 7) (y1 y4 : ℝ),
    (qrToQ (root2_H_HH_neg.lo 0) : ℝ) ≤ y1 → y1 ≤ (qrToQ (root2_H_HH_neg.hi 0) : ℝ) →
    (qrToQ (root2_H_HH_neg.lo 1) : ℝ) ≤ y4 → y4 ≤ (qrToQ (root2_H_HH_neg.hi 1) : ℝ) →
    let w := cornerWingsQR k
    evalPoly2D (pHi_H_HH_neg k) y1 y4 <
      oxGenFCfg (cornerOxCfg ⟨true, false, false, cdHi_H_HH_neg, w.1, w.2.1, w.2.2.1, w.2.2.2, pHi_H_HH_neg k⟩) (cornerVec6 k y1 y4) := by
  intro k y1 y4 h1l h1h h4l h4h
  fin_cases k
  · refine oxCorner2D_gt_poly cfgHi_H_HH_neg_0 root2_H_HH_neg Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_Tree.batches_hi_0 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_Tree.tree_hi_0 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_Tree.hroot_hi_0 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_Tree.htree_hi_0 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_Tree.batches_hi_0, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_S04.ok_hi_0_0
    · exact Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_S05.ok_hi_0_1
    · exact Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_S06.ok_hi_0_2
    · exact Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_S07.ok_hi_0_3
    · exact Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_S08.ok_hi_0_4
    · exact Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_S09.ok_hi_0_5
    · exact Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_S10.ok_hi_0_6
    · exact Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_S11.ok_hi_0_7
    · exact Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_S12.ok_hi_0_8
    · exact Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_S13.ok_hi_0_9
    · exact Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_S14.ok_hi_0_10
  · refine oxCorner2D_gt_poly cfgHi_H_HH_neg_1 root2_H_HH_neg Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_Tree.batches_hi_1 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_Tree.tree_hi_1 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_Tree.hroot_hi_1 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_Tree.htree_hi_1 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_Tree.batches_hi_1, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_S15.ok_hi_1_0
  · refine oxCorner2D_gt_poly cfgHi_H_HH_neg_2 root2_H_HH_neg Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_Tree.batches_hi_2 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_Tree.tree_hi_2 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_Tree.hroot_hi_2 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_Tree.htree_hi_2 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_Tree.batches_hi_2, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_S15.ok_hi_2_0
  · refine oxCorner2D_gt_poly cfgHi_H_HH_neg_3 root2_H_HH_neg Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_Tree.batches_hi_3 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_Tree.tree_hi_3 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_Tree.hroot_hi_3 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_Tree.htree_hi_3 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_Tree.batches_hi_3, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_S16.ok_hi_3_0
  · refine oxCorner2D_gt_poly cfgHi_H_HH_neg_4 root2_H_HH_neg Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_Tree.batches_hi_4 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_Tree.tree_hi_4 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_Tree.hroot_hi_4 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_Tree.htree_hi_4 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_Tree.batches_hi_4, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_S16.ok_hi_4_0
  · refine oxCorner2D_gt_poly cfgHi_H_HH_neg_5 root2_H_HH_neg Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_Tree.batches_hi_5 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_Tree.tree_hi_5 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_Tree.hroot_hi_5 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_Tree.htree_hi_5 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_Tree.batches_hi_5, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_S16.ok_hi_5_0
  · refine oxCorner2D_gt_poly cfgHi_H_HH_neg_6 root2_H_HH_neg Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_Tree.batches_hi_6 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_Tree.tree_hi_6 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_Tree.hroot_hi_6 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_Tree.htree_hi_6 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_Tree.batches_hi_6, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.M2D_H_HH_neg_S16.ok_hi_6_0

/-- **Master Theorem M3a (`H_LH_neg`)**: covers `nliOx3q1h_n1_i3` (`y1 ≤ 2·h0 ≤ y4`, `B < 0`). -/
theorem master_H_LH_neg {cB cA cBb cC a1 b1 a4 b4 : QR}
    (hbern : checkSlice7Corners cdLo_H_LH_neg cdHi_H_LH_neg pLo_H_LH_neg pHi_H_LH_neg true cB cA cBb cC a1 b1 a4 b4 = true)
    (hsub1 : (qrToQ (root2_H_LH_neg.lo 0) : ℝ) ≤ (qrToQ a1 : ℝ) ∧ (qrToQ b1 : ℝ) ≤ (qrToQ (root2_H_LH_neg.hi 0) : ℝ))
    (hsub4 : (qrToQ (root2_H_LH_neg.lo 1) : ℝ) ≤ (qrToQ a4 : ℝ) ∧ (qrToQ b4 : ℝ) ≤ (qrToQ (root2_H_LH_neg.hi 1) : ℝ))
    {x : Fin 6 → ℝ}
    (hx0 : (qrToQ a1 : ℝ) ≤ x 0 ∧ x 0 ≤ (qrToQ b1 : ℝ))
    (hx1 : (qrToQ wLoQR : ℝ) ≤ x 1 ∧ x 1 ≤ (qrToQ wHiQR : ℝ))
    (hx2 : (qrToQ wLoQR : ℝ) ≤ x 2 ∧ x 2 ≤ (qrToQ wHiQR : ℝ))
    (hx3 : (qrToQ a4 : ℝ) ≤ x 3 ∧ x 3 ≤ (qrToQ b4 : ℝ))
    (hx4 : (qrToQ wLoQR : ℝ) ≤ x 4 ∧ x 4 ≤ (qrToQ wHiQR : ℝ))
    (hx5 : (qrToQ wLoQR : ℝ) ≤ x 5 ∧ x 5 ≤ (qrToQ wHiQR : ℝ)) :
    0 < oxGenFCfg ⟨true, true, vec6 true true true false true true, cB, cA, cBb, cC⟩ x :=
  master_d2_regime_close true true false root_H_LH_neg_d2_lo root2_H_LH_neg
    cdLo_H_LH_neg cdHi_H_LH_neg pLo_H_LH_neg pHi_H_LH_neg cfg_H_LH_neg_d2_lo cfg_H_LH_neg_d2_hi
    (by rw [← checkDerivRootCoreB_eq]; exact Kepler.Nli.OxCompact.Masters.Shards.Wing_H_LH_neg_d2_lo_Tree.hrootB)
    ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl
    (by dsimp [cfg_H_LH_neg_d2_lo, cdLo_H_LH_neg]; simp only [qrToQ_eq_div]; norm_num)
    (by dsimp [cfg_H_LH_neg_d2_hi, cdHi_H_LH_neg]; simp only [qrToQ_eq_div]; norm_num)
    ⟨rfl, rfl,
      by dsimp [root_H_LH_neg_d2_lo, root2_H_LH_neg, vec6, vec2]; simp only [qrToQ_eq_div]; norm_num,
      by dsimp [root_H_LH_neg_d2_lo, root2_H_LH_neg, vec6, vec2]; simp only [qrToQ_eq_div]; norm_num⟩
    d2_H_LH_neg_lo d2_H_LH_neg_hi m2d_H_LH_neg_lo m2d_H_LH_neg_hi
    hbern hsub1 hsub4 hx0 hx1 hx2 hx3 hx4 hx5

/-- **Master Theorem M3b (`H_HH_neg`)**: covers all 17 half-quarter slices with `y1, y4 ≥ 2·h0`, `B < 0`. -/
theorem master_H_HH_neg {cB cA cBb cC a1 b1 a4 b4 : QR}
    (hbern : checkSlice7Corners cdLo_H_HH_neg cdHi_H_HH_neg pLo_H_HH_neg pHi_H_HH_neg true cB cA cBb cC a1 b1 a4 b4 = true)
    (hsub1 : (qrToQ (root2_H_HH_neg.lo 0) : ℝ) ≤ (qrToQ a1 : ℝ) ∧ (qrToQ b1 : ℝ) ≤ (qrToQ (root2_H_HH_neg.hi 0) : ℝ))
    (hsub4 : (qrToQ (root2_H_HH_neg.lo 1) : ℝ) ≤ (qrToQ a4 : ℝ) ∧ (qrToQ b4 : ℝ) ≤ (qrToQ (root2_H_HH_neg.hi 1) : ℝ))
    {x : Fin 6 → ℝ}
    (hx0 : (qrToQ a1 : ℝ) ≤ x 0 ∧ x 0 ≤ (qrToQ b1 : ℝ))
    (hx1 : (qrToQ wLoQR : ℝ) ≤ x 1 ∧ x 1 ≤ (qrToQ wHiQR : ℝ))
    (hx2 : (qrToQ wLoQR : ℝ) ≤ x 2 ∧ x 2 ≤ (qrToQ wHiQR : ℝ))
    (hx3 : (qrToQ a4 : ℝ) ≤ x 3 ∧ x 3 ≤ (qrToQ b4 : ℝ))
    (hx4 : (qrToQ wLoQR : ℝ) ≤ x 4 ∧ x 4 ≤ (qrToQ wHiQR : ℝ))
    (hx5 : (qrToQ wLoQR : ℝ) ≤ x 5 ∧ x 5 ≤ (qrToQ wHiQR : ℝ)) :
    0 < oxGenFCfg ⟨true, true, vec6 false true true false true true, cB, cA, cBb, cC⟩ x :=
  master_d2_regime_close true false false root_H_HH_neg_d2_lo root2_H_HH_neg
    cdLo_H_HH_neg cdHi_H_HH_neg pLo_H_HH_neg pHi_H_HH_neg cfg_H_HH_neg_d2_lo cfg_H_HH_neg_d2_hi
    (by rw [← checkDerivRootCoreB_eq]; exact Kepler.Nli.OxCompact.Masters.Shards.Wing_H_HH_neg_d2_lo_Tree.hrootB)
    ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl
    (by dsimp [cfg_H_HH_neg_d2_lo, cdLo_H_HH_neg]; simp only [qrToQ_eq_div]; norm_num)
    (by dsimp [cfg_H_HH_neg_d2_hi, cdHi_H_HH_neg]; simp only [qrToQ_eq_div]; norm_num)
    ⟨rfl, rfl,
      by dsimp [root_H_HH_neg_d2_lo, root2_H_HH_neg, vec6, vec2]; simp only [qrToQ_eq_div]; norm_num,
      by dsimp [root_H_HH_neg_d2_lo, root2_H_HH_neg, vec6, vec2]; simp only [qrToQ_eq_div]; norm_num⟩
    d2_H_HH_neg_lo d2_H_HH_neg_hi m2d_H_HH_neg_lo m2d_H_HH_neg_hi
    hbern hsub1 hsub4 hx0 hx1 hx2 hx3 hx4 hx5

end Kepler.Nli.OxCompact.Masters
