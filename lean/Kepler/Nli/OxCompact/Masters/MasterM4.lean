/-
Kepler.Nli.OxCompact.Masters.MasterM4 — Master Theorem M4 (`H_pos` 1D: `H_pos_252_L` 3 + `H_pos_252_H` 7 + `H_pos_258_H` 1 = 11 slices).

Uses `y4`-pin (`∂F/∂y4 > 0`, 17 + 21 leaves) followed by exact wing collapse
(pure `d2` on `252_L`, 2-piece `d1 + d2` at `y2 = 2.15` on `252_H` and `258_H`)
and 1D corner master polynomials!
-/
import Kepler.Nli.OxCompact.Masters.MasterM2
import Kepler.Nli.OxCompact.Masters.Shards.Wing_H_pos_y4pin_L_Tree
import Kepler.Nli.OxCompact.Masters.Shards.Wing_H_pos_y4pin_H_Tree
import Kepler.Nli.OxCompact.Masters.Shards.Wing_H_pos_252_L_d2_Tree
import Kepler.Nli.OxCompact.Masters.Shards.Wing_H_pos_252_H_d1_Tree
import Kepler.Nli.OxCompact.Masters.Shards.Wing_H_pos_252_H_d2_Tree
import Kepler.Nli.OxCompact.Masters.Shards.Wing_H_pos_258_H_d1_Tree
import Kepler.Nli.OxCompact.Masters.Shards.Wing_H_pos_258_H_d2_Tree
import Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_Tree
import Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_Tree
import Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_258_H_Tree

namespace Kepler.Nli.OxCompact.Masters

open OxI Kepler.Nli.Engines.OxCompact
open Kepler.Nli.OxCompact.Masters.Shards.WingCfg
open Kepler.Nli.OxCompact.Masters.Shards.M2DCfg

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

private theorem dXPartY4_pos_252_H_d1 : DerivD2Cond .d2 root_H_pos_252_H_d1 := by
  intro _ x hx
  have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3; have h4 := hx 4; have h5 := hx 5
  simp only [tBox, root_H_pos_252_H_d1, vec6, qrToQ_eq_div] at h0 h1 h2 h3 h4 h5
  exact dXPartY4_pos (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith)

private theorem dXPartY4_pos_258_H_d1 : DerivD2Cond .d2 root_H_pos_258_H_d1 := by
  intro _ x hx
  have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3; have h4 := hx 4; have h5 := hx 5
  simp only [tBox, root_H_pos_258_H_d1, vec6, qrToQ_eq_div] at h0 h1 h2 h3 h4 h5
  exact dXPartY4_pos (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith)

theorem d4_H_pos_L : ∀ x, (tBox root_H_pos_y4pin_L).mem x → 0 < oxDerivTarget .d4Full cfg_H_pos_y4pin_L x := by
  refine oxDeriv_pos_of_plainTree .d4Full cfg_H_pos_y4pin_L root_H_pos_y4pin_L Kepler.Nli.OxCompact.Masters.Shards.Wing_H_pos_y4pin_L_Tree.hrootB (fun h => by cases h) Kepler.Nli.OxCompact.Masters.Shards.Wing_H_pos_y4pin_L_Tree.batches Kepler.Nli.OxCompact.Masters.Shards.Wing_H_pos_y4pin_L_Tree.tree ?_ Kepler.Nli.OxCompact.Masters.Shards.Wing_H_pos_y4pin_L_Tree.htree
  intro b hb
  simp only [Kepler.Nli.OxCompact.Masters.Shards.Wing_H_pos_y4pin_L_Tree.batches, List.mem_cons, List.not_mem_nil, or_false] at hb
  subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.Wing_H_pos_y4pin_L_S00.ok

theorem d4_H_pos_H : ∀ x, (tBox root_H_pos_y4pin_H).mem x → 0 < oxDerivTarget .d4Full cfg_H_pos_y4pin_H x := by
  refine oxDeriv_pos_of_plainTree .d4Full cfg_H_pos_y4pin_H root_H_pos_y4pin_H Kepler.Nli.OxCompact.Masters.Shards.Wing_H_pos_y4pin_H_Tree.hrootB (fun h => by cases h) Kepler.Nli.OxCompact.Masters.Shards.Wing_H_pos_y4pin_H_Tree.batches Kepler.Nli.OxCompact.Masters.Shards.Wing_H_pos_y4pin_H_Tree.tree ?_ Kepler.Nli.OxCompact.Masters.Shards.Wing_H_pos_y4pin_H_Tree.htree
  intro b hb
  simp only [Kepler.Nli.OxCompact.Masters.Shards.Wing_H_pos_y4pin_H_Tree.batches, List.mem_cons, List.not_mem_nil, or_false] at hb
  subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.Wing_H_pos_y4pin_H_S00.ok

theorem d2_H_pos_252_L : ∀ x, (tBox root_H_pos_252_L_d2).mem x → 0 < oxD2WingTarget cfg_H_pos_252_L_d2 x := by
  refine oxD2Wing_pos_of_compact cfg_H_pos_252_L_d2 root_H_pos_252_L_d2 Kepler.Nli.OxCompact.Masters.Shards.Wing_H_pos_252_L_d2_Tree.batches Kepler.Nli.OxCompact.Masters.Shards.Wing_H_pos_252_L_d2_Tree.tree ?_ Kepler.Nli.OxCompact.Masters.Shards.Wing_H_pos_252_L_d2_Tree.htree
  intro b hb
  simp only [Kepler.Nli.OxCompact.Masters.Shards.Wing_H_pos_252_L_d2_Tree.batches, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_H_pos_252_L_d2_S00.ok
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_H_pos_252_L_d2_S01.ok

theorem d1_H_pos_252_H : ∀ x, (tBox root_H_pos_252_H_d1).mem x → 0 < oxDerivTarget .d2 cfg_H_pos_252_H_d1 x := by
  refine oxDeriv_pos_of_plainTree .d2 cfg_H_pos_252_H_d1 root_H_pos_252_H_d1 Kepler.Nli.OxCompact.Masters.Shards.Wing_H_pos_252_H_d1_Tree.hrootB (dXPartY4_pos_252_H_d1) Kepler.Nli.OxCompact.Masters.Shards.Wing_H_pos_252_H_d1_Tree.batches Kepler.Nli.OxCompact.Masters.Shards.Wing_H_pos_252_H_d1_Tree.tree ?_ Kepler.Nli.OxCompact.Masters.Shards.Wing_H_pos_252_H_d1_Tree.htree
  intro b hb
  simp only [Kepler.Nli.OxCompact.Masters.Shards.Wing_H_pos_252_H_d1_Tree.batches, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_H_pos_252_H_d1_S00.ok
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_H_pos_252_H_d1_S01.ok
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_H_pos_252_H_d1_S02.ok
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_H_pos_252_H_d1_S03.ok

theorem d2_H_pos_252_H : ∀ x, (tBox root_H_pos_252_H_d2).mem x → 0 < oxD2WingTarget cfg_H_pos_252_H_d2 x := by
  refine oxD2Wing_pos_of_compact cfg_H_pos_252_H_d2 root_H_pos_252_H_d2 Kepler.Nli.OxCompact.Masters.Shards.Wing_H_pos_252_H_d2_Tree.batches Kepler.Nli.OxCompact.Masters.Shards.Wing_H_pos_252_H_d2_Tree.tree ?_ Kepler.Nli.OxCompact.Masters.Shards.Wing_H_pos_252_H_d2_Tree.htree
  intro b hb
  simp only [Kepler.Nli.OxCompact.Masters.Shards.Wing_H_pos_252_H_d2_Tree.batches, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_H_pos_252_H_d2_S00.ok
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_H_pos_252_H_d2_S01.ok

theorem d1_H_pos_258_H : ∀ x, (tBox root_H_pos_258_H_d1).mem x → 0 < oxDerivTarget .d2 cfg_H_pos_258_H_d1 x := by
  refine oxDeriv_pos_of_plainTree .d2 cfg_H_pos_258_H_d1 root_H_pos_258_H_d1 Kepler.Nli.OxCompact.Masters.Shards.Wing_H_pos_258_H_d1_Tree.hrootB (dXPartY4_pos_258_H_d1) Kepler.Nli.OxCompact.Masters.Shards.Wing_H_pos_258_H_d1_Tree.batches Kepler.Nli.OxCompact.Masters.Shards.Wing_H_pos_258_H_d1_Tree.tree ?_ Kepler.Nli.OxCompact.Masters.Shards.Wing_H_pos_258_H_d1_Tree.htree
  intro b hb
  simp only [Kepler.Nli.OxCompact.Masters.Shards.Wing_H_pos_258_H_d1_Tree.batches, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_H_pos_258_H_d1_S00.ok
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_H_pos_258_H_d1_S01.ok
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_H_pos_258_H_d1_S02.ok

theorem d2_H_pos_258_H : ∀ x, (tBox root_H_pos_258_H_d2).mem x → 0 < oxD2WingTarget cfg_H_pos_258_H_d2 x := by
  refine oxD2Wing_pos_of_compact cfg_H_pos_258_H_d2 root_H_pos_258_H_d2 Kepler.Nli.OxCompact.Masters.Shards.Wing_H_pos_258_H_d2_Tree.batches Kepler.Nli.OxCompact.Masters.Shards.Wing_H_pos_258_H_d2_Tree.tree ?_ Kepler.Nli.OxCompact.Masters.Shards.Wing_H_pos_258_H_d2_Tree.htree
  intro b hb
  simp only [Kepler.Nli.OxCompact.Masters.Shards.Wing_H_pos_258_H_d2_Tree.batches, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_H_pos_258_H_d2_S00.ok
  · exact Kepler.Nli.OxCompact.Masters.Shards.Wing_H_pos_258_H_d2_S01.ok

private theorem m2d_H_pos_252_L_lo : ∀ (k : Fin 7) (y1 y4 : ℝ),
    (qrToQ (root2_H_pos_252_L.lo 0) : ℝ) ≤ y1 → y1 ≤ (qrToQ (root2_H_pos_252_L.hi 0) : ℝ) →
    (qrToQ (root2_H_pos_252_L.lo 1) : ℝ) ≤ y4 → y4 ≤ (qrToQ (root2_H_pos_252_L.hi 1) : ℝ) →
    let w := cornerWingsQR k
    evalPoly2D (pLo_H_pos_252_L k) y1 y4 <
      oxGenFCfg (cornerOxCfg ⟨true, true, true, cdLo_H_pos_252_L, w.1, w.2.1, w.2.2.1, w.2.2.2, pLo_H_pos_252_L k⟩) (cornerVec6 k y1 y4) := by
  intro k y1 y4 h1l h1h h4l h4h
  fin_cases k
  · refine oxCorner2D_gt_poly cfgLo_H_pos_252_L_0 root2_H_pos_252_L Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_Tree.batches_lo_0 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_Tree.tree_lo_0 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_Tree.hroot_lo_0 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_Tree.htree_lo_0 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_Tree.batches_lo_0, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_S00.ok_lo_0_0
  · refine oxCorner2D_gt_poly cfgLo_H_pos_252_L_1 root2_H_pos_252_L Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_Tree.batches_lo_1 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_Tree.tree_lo_1 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_Tree.hroot_lo_1 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_Tree.htree_lo_1 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_Tree.batches_lo_1, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_S00.ok_lo_1_0
  · refine oxCorner2D_gt_poly cfgLo_H_pos_252_L_2 root2_H_pos_252_L Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_Tree.batches_lo_2 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_Tree.tree_lo_2 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_Tree.hroot_lo_2 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_Tree.htree_lo_2 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_Tree.batches_lo_2, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_S00.ok_lo_2_0
  · refine oxCorner2D_gt_poly cfgLo_H_pos_252_L_3 root2_H_pos_252_L Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_Tree.batches_lo_3 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_Tree.tree_lo_3 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_Tree.hroot_lo_3 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_Tree.htree_lo_3 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_Tree.batches_lo_3, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_S00.ok_lo_3_0
  · refine oxCorner2D_gt_poly cfgLo_H_pos_252_L_4 root2_H_pos_252_L Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_Tree.batches_lo_4 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_Tree.tree_lo_4 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_Tree.hroot_lo_4 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_Tree.htree_lo_4 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_Tree.batches_lo_4, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_S00.ok_lo_4_0
  · refine oxCorner2D_gt_poly cfgLo_H_pos_252_L_5 root2_H_pos_252_L Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_Tree.batches_lo_5 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_Tree.tree_lo_5 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_Tree.hroot_lo_5 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_Tree.htree_lo_5 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_Tree.batches_lo_5, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_S00.ok_lo_5_0
  · refine oxCorner2D_gt_poly cfgLo_H_pos_252_L_6 root2_H_pos_252_L Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_Tree.batches_lo_6 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_Tree.tree_lo_6 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_Tree.hroot_lo_6 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_Tree.htree_lo_6 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_Tree.batches_lo_6, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_S00.ok_lo_6_0

private theorem m2d_H_pos_252_L_hi : ∀ (k : Fin 7) (y1 y4 : ℝ),
    (qrToQ (root2_H_pos_252_L.lo 0) : ℝ) ≤ y1 → y1 ≤ (qrToQ (root2_H_pos_252_L.hi 0) : ℝ) →
    (qrToQ (root2_H_pos_252_L.lo 1) : ℝ) ≤ y4 → y4 ≤ (qrToQ (root2_H_pos_252_L.hi 1) : ℝ) →
    let w := cornerWingsQR k
    evalPoly2D (pHi_H_pos_252_L k) y1 y4 <
      oxGenFCfg (cornerOxCfg ⟨true, true, true, cdHi_H_pos_252_L, w.1, w.2.1, w.2.2.1, w.2.2.2, pHi_H_pos_252_L k⟩) (cornerVec6 k y1 y4) := by
  intro k y1 y4 h1l h1h h4l h4h
  fin_cases k
  · refine oxCorner2D_gt_poly cfgHi_H_pos_252_L_0 root2_H_pos_252_L Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_Tree.batches_hi_0 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_Tree.tree_hi_0 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_Tree.hroot_hi_0 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_Tree.htree_hi_0 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_Tree.batches_hi_0, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_S00.ok_hi_0_0
  · refine oxCorner2D_gt_poly cfgHi_H_pos_252_L_1 root2_H_pos_252_L Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_Tree.batches_hi_1 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_Tree.tree_hi_1 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_Tree.hroot_hi_1 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_Tree.htree_hi_1 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_Tree.batches_hi_1, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_S00.ok_hi_1_0
  · refine oxCorner2D_gt_poly cfgHi_H_pos_252_L_2 root2_H_pos_252_L Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_Tree.batches_hi_2 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_Tree.tree_hi_2 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_Tree.hroot_hi_2 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_Tree.htree_hi_2 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_Tree.batches_hi_2, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_S00.ok_hi_2_0
  · refine oxCorner2D_gt_poly cfgHi_H_pos_252_L_3 root2_H_pos_252_L Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_Tree.batches_hi_3 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_Tree.tree_hi_3 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_Tree.hroot_hi_3 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_Tree.htree_hi_3 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_Tree.batches_hi_3, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_S00.ok_hi_3_0
  · refine oxCorner2D_gt_poly cfgHi_H_pos_252_L_4 root2_H_pos_252_L Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_Tree.batches_hi_4 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_Tree.tree_hi_4 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_Tree.hroot_hi_4 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_Tree.htree_hi_4 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_Tree.batches_hi_4, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_S00.ok_hi_4_0
  · refine oxCorner2D_gt_poly cfgHi_H_pos_252_L_5 root2_H_pos_252_L Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_Tree.batches_hi_5 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_Tree.tree_hi_5 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_Tree.hroot_hi_5 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_Tree.htree_hi_5 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_Tree.batches_hi_5, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_S00.ok_hi_5_0
  · refine oxCorner2D_gt_poly cfgHi_H_pos_252_L_6 root2_H_pos_252_L Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_Tree.batches_hi_6 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_Tree.tree_hi_6 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_Tree.hroot_hi_6 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_Tree.htree_hi_6 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_Tree.batches_hi_6, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_L_S00.ok_hi_6_0

private theorem m2d_H_pos_252_H_lo : ∀ (k : Fin 7) (y1 y4 : ℝ),
    (qrToQ (root2_H_pos_252_H.lo 0) : ℝ) ≤ y1 → y1 ≤ (qrToQ (root2_H_pos_252_H.hi 0) : ℝ) →
    (qrToQ (root2_H_pos_252_H.lo 1) : ℝ) ≤ y4 → y4 ≤ (qrToQ (root2_H_pos_252_H.hi 1) : ℝ) →
    let w := cornerWingsQR k
    evalPoly2D (pLo_H_pos_252_H k) y1 y4 <
      oxGenFCfg (cornerOxCfg ⟨true, false, true, cdLo_H_pos_252_H, w.1, w.2.1, w.2.2.1, w.2.2.2, pLo_H_pos_252_H k⟩) (cornerVec6 k y1 y4) := by
  intro k y1 y4 h1l h1h h4l h4h
  fin_cases k
  · refine oxCorner2D_gt_poly cfgLo_H_pos_252_H_0 root2_H_pos_252_H Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_Tree.batches_lo_0 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_Tree.tree_lo_0 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_Tree.hroot_lo_0 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_Tree.htree_lo_0 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_Tree.batches_lo_0, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_S00.ok_lo_0_0
  · refine oxCorner2D_gt_poly cfgLo_H_pos_252_H_1 root2_H_pos_252_H Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_Tree.batches_lo_1 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_Tree.tree_lo_1 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_Tree.hroot_lo_1 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_Tree.htree_lo_1 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_Tree.batches_lo_1, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_S00.ok_lo_1_0
  · refine oxCorner2D_gt_poly cfgLo_H_pos_252_H_2 root2_H_pos_252_H Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_Tree.batches_lo_2 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_Tree.tree_lo_2 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_Tree.hroot_lo_2 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_Tree.htree_lo_2 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_Tree.batches_lo_2, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_S00.ok_lo_2_0
  · refine oxCorner2D_gt_poly cfgLo_H_pos_252_H_3 root2_H_pos_252_H Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_Tree.batches_lo_3 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_Tree.tree_lo_3 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_Tree.hroot_lo_3 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_Tree.htree_lo_3 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_Tree.batches_lo_3, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_S00.ok_lo_3_0
  · refine oxCorner2D_gt_poly cfgLo_H_pos_252_H_4 root2_H_pos_252_H Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_Tree.batches_lo_4 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_Tree.tree_lo_4 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_Tree.hroot_lo_4 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_Tree.htree_lo_4 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_Tree.batches_lo_4, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_S00.ok_lo_4_0
  · refine oxCorner2D_gt_poly cfgLo_H_pos_252_H_5 root2_H_pos_252_H Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_Tree.batches_lo_5 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_Tree.tree_lo_5 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_Tree.hroot_lo_5 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_Tree.htree_lo_5 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_Tree.batches_lo_5, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_S00.ok_lo_5_0
  · refine oxCorner2D_gt_poly cfgLo_H_pos_252_H_6 root2_H_pos_252_H Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_Tree.batches_lo_6 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_Tree.tree_lo_6 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_Tree.hroot_lo_6 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_Tree.htree_lo_6 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_Tree.batches_lo_6, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_S00.ok_lo_6_0

private theorem m2d_H_pos_252_H_hi : ∀ (k : Fin 7) (y1 y4 : ℝ),
    (qrToQ (root2_H_pos_252_H.lo 0) : ℝ) ≤ y1 → y1 ≤ (qrToQ (root2_H_pos_252_H.hi 0) : ℝ) →
    (qrToQ (root2_H_pos_252_H.lo 1) : ℝ) ≤ y4 → y4 ≤ (qrToQ (root2_H_pos_252_H.hi 1) : ℝ) →
    let w := cornerWingsQR k
    evalPoly2D (pHi_H_pos_252_H k) y1 y4 <
      oxGenFCfg (cornerOxCfg ⟨true, false, true, cdHi_H_pos_252_H, w.1, w.2.1, w.2.2.1, w.2.2.2, pHi_H_pos_252_H k⟩) (cornerVec6 k y1 y4) := by
  intro k y1 y4 h1l h1h h4l h4h
  fin_cases k
  · refine oxCorner2D_gt_poly cfgHi_H_pos_252_H_0 root2_H_pos_252_H Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_Tree.batches_hi_0 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_Tree.tree_hi_0 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_Tree.hroot_hi_0 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_Tree.htree_hi_0 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_Tree.batches_hi_0, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_S00.ok_hi_0_0
  · refine oxCorner2D_gt_poly cfgHi_H_pos_252_H_1 root2_H_pos_252_H Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_Tree.batches_hi_1 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_Tree.tree_hi_1 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_Tree.hroot_hi_1 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_Tree.htree_hi_1 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_Tree.batches_hi_1, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_S00.ok_hi_1_0
  · refine oxCorner2D_gt_poly cfgHi_H_pos_252_H_2 root2_H_pos_252_H Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_Tree.batches_hi_2 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_Tree.tree_hi_2 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_Tree.hroot_hi_2 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_Tree.htree_hi_2 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_Tree.batches_hi_2, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_S00.ok_hi_2_0
  · refine oxCorner2D_gt_poly cfgHi_H_pos_252_H_3 root2_H_pos_252_H Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_Tree.batches_hi_3 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_Tree.tree_hi_3 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_Tree.hroot_hi_3 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_Tree.htree_hi_3 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_Tree.batches_hi_3, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_S00.ok_hi_3_0
  · refine oxCorner2D_gt_poly cfgHi_H_pos_252_H_4 root2_H_pos_252_H Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_Tree.batches_hi_4 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_Tree.tree_hi_4 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_Tree.hroot_hi_4 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_Tree.htree_hi_4 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_Tree.batches_hi_4, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_S00.ok_hi_4_0
  · refine oxCorner2D_gt_poly cfgHi_H_pos_252_H_5 root2_H_pos_252_H Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_Tree.batches_hi_5 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_Tree.tree_hi_5 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_Tree.hroot_hi_5 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_Tree.htree_hi_5 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_Tree.batches_hi_5, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_S00.ok_hi_5_0
  · refine oxCorner2D_gt_poly cfgHi_H_pos_252_H_6 root2_H_pos_252_H Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_Tree.batches_hi_6 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_Tree.tree_hi_6 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_Tree.hroot_hi_6 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_Tree.htree_hi_6 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_Tree.batches_hi_6, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_252_H_S00.ok_hi_6_0

private theorem m2d_H_pos_258_H_lo : ∀ (k : Fin 7) (y1 y4 : ℝ),
    (qrToQ (root2_H_pos_258_H.lo 0) : ℝ) ≤ y1 → y1 ≤ (qrToQ (root2_H_pos_258_H.hi 0) : ℝ) →
    (qrToQ (root2_H_pos_258_H.lo 1) : ℝ) ≤ y4 → y4 ≤ (qrToQ (root2_H_pos_258_H.hi 1) : ℝ) →
    let w := cornerWingsQR k
    evalPoly2D (pLo_H_pos_258_H k) y1 y4 <
      oxGenFCfg (cornerOxCfg ⟨true, false, false, cdLo_H_pos_258_H, w.1, w.2.1, w.2.2.1, w.2.2.2, pLo_H_pos_258_H k⟩) (cornerVec6 k y1 y4) := by
  intro k y1 y4 h1l h1h h4l h4h
  fin_cases k
  · refine oxCorner2D_gt_poly cfgLo_H_pos_258_H_0 root2_H_pos_258_H Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_258_H_Tree.batches_lo_0 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_258_H_Tree.tree_lo_0 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_258_H_Tree.hroot_lo_0 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_258_H_Tree.htree_lo_0 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_258_H_Tree.batches_lo_0, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_258_H_S00.ok_lo_0_0
  · refine oxCorner2D_gt_poly cfgLo_H_pos_258_H_1 root2_H_pos_258_H Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_258_H_Tree.batches_lo_1 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_258_H_Tree.tree_lo_1 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_258_H_Tree.hroot_lo_1 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_258_H_Tree.htree_lo_1 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_258_H_Tree.batches_lo_1, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_258_H_S00.ok_lo_1_0
  · refine oxCorner2D_gt_poly cfgLo_H_pos_258_H_2 root2_H_pos_258_H Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_258_H_Tree.batches_lo_2 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_258_H_Tree.tree_lo_2 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_258_H_Tree.hroot_lo_2 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_258_H_Tree.htree_lo_2 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_258_H_Tree.batches_lo_2, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_258_H_S00.ok_lo_2_0
  · refine oxCorner2D_gt_poly cfgLo_H_pos_258_H_3 root2_H_pos_258_H Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_258_H_Tree.batches_lo_3 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_258_H_Tree.tree_lo_3 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_258_H_Tree.hroot_lo_3 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_258_H_Tree.htree_lo_3 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_258_H_Tree.batches_lo_3, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_258_H_S00.ok_lo_3_0
  · refine oxCorner2D_gt_poly cfgLo_H_pos_258_H_4 root2_H_pos_258_H Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_258_H_Tree.batches_lo_4 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_258_H_Tree.tree_lo_4 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_258_H_Tree.hroot_lo_4 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_258_H_Tree.htree_lo_4 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_258_H_Tree.batches_lo_4, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_258_H_S00.ok_lo_4_0
  · refine oxCorner2D_gt_poly cfgLo_H_pos_258_H_5 root2_H_pos_258_H Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_258_H_Tree.batches_lo_5 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_258_H_Tree.tree_lo_5 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_258_H_Tree.hroot_lo_5 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_258_H_Tree.htree_lo_5 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_258_H_Tree.batches_lo_5, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_258_H_S00.ok_lo_5_0
  · refine oxCorner2D_gt_poly cfgLo_H_pos_258_H_6 root2_H_pos_258_H Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_258_H_Tree.batches_lo_6 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_258_H_Tree.tree_lo_6 Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_258_H_Tree.hroot_lo_6 ?_ Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_258_H_Tree.htree_lo_6 y1 y4 h1l h1h h4l h4h
    intro b hb; simp only [Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_258_H_Tree.batches_lo_6, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact Kepler.Nli.OxCompact.Masters.Shards.M2D_H_pos_258_H_S00.ok_lo_6_0

noncomputable def root_H_pos_252_H_face : CBox6 :=
  ⟨vec6 ⟨(63 : Int), 24⟩ wLoQR wLoQR ⟨(63 : Int), 24⟩ wLoQR wLoQR,
   vec6 ⟨(6627 : Int), 2499⟩ wHiQR wHiQR ⟨(63 : Int), 24⟩ wHiQR wHiQR⟩

theorem hrootB_H_pos_252_H_face : checkDerivRootCoreB cfg_H_pos_252_H_d2 root_H_pos_252_H_face = true := by
  decide +kernel

noncomputable def root_H_pos_258_H_face : CBox6 :=
  ⟨vec6 ⟨(12927 : Int), 4999⟩ wLoQR wLoQR ⟨(12927 : Int), 4999⟩ wLoQR wLoQR,
   vec6 ⟨(6627 : Int), 2499⟩ wHiQR wHiQR ⟨(12927 : Int), 4999⟩ wHiQR wHiQR⟩

theorem hrootB_H_pos_258_H_face : checkDerivRootCoreB cfg_H_pos_258_H_d2 root_H_pos_258_H_face = true := by
  decide +kernel

/-- **Master Theorem M4a (`H_pos_252_L`)**: covers `nliOx3q1h_n1_i{0,1,2}` (`y4`-pin + pure `d2` wing collapse). -/
theorem master_H_pos_252_L {cB cA cBb cC a1 b1 : QR}
    (hbern : checkSlice7Corners cdLo_H_pos_252_L cdHi_H_pos_252_L pLo_H_pos_252_L pHi_H_pos_252_L
      true cB cA cBb cC a1 b1 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ = true)
    (hsub1 : (qrToQ (root2_H_pos_252_L.lo 0) : ℝ) ≤ (qrToQ a1 : ℝ) ∧ (qrToQ b1 : ℝ) ≤ (qrToQ (root2_H_pos_252_L.hi 0) : ℝ))
    {x : Fin 6 → ℝ}
    (hx0 : (qrToQ a1 : ℝ) ≤ x 0 ∧ x 0 ≤ (qrToQ b1 : ℝ))
    (hx1 : (qrToQ wLoQR : ℝ) ≤ x 1 ∧ x 1 ≤ (qrToQ wHiQR : ℝ))
    (hx2 : (qrToQ wLoQR : ℝ) ≤ x 2 ∧ x 2 ≤ (qrToQ wHiQR : ℝ))
    (hx3 : (qrToQ (⟨(63 : Int), 24⟩ : QR) : ℝ) ≤ x 3 ∧ x 3 ≤ (qrToQ (⟨(6627 : Int), 2499⟩ : QR) : ℝ))
    (hx4 : (qrToQ wLoQR : ℝ) ≤ x 4 ∧ x 4 ≤ (qrToQ wHiQR : ℝ))
    (hx5 : (qrToQ wLoQR : ℝ) ≤ x 5 ∧ x 5 ≤ (qrToQ wHiQR : ℝ)) :
    0 < oxGenFCfg ⟨true, true, vec6 true true true false true true, cB, cA, cBb, cC⟩ x := by
  set cfgHi : OxDebtCfg := ⟨true, true, vec6 true true true false true true, cB, cA, cBb, cC⟩
  have hB_bounds := checkSlice7Corners_sound hbern
  have hx_pin : (tBox root_H_pos_y4pin_L).mem x := by
    intro i; match i with
    | 0 => dsimp [tBox, root_H_pos_y4pin_L, vec6]; exact ⟨le_trans hsub1.1 hx0.1, le_trans hx0.2 hsub1.2⟩
    | 1 => exact hx1
    | 2 => exact hx2
    | 3 => exact hx3
    | 4 => exact hx4
    | 5 => exact hx5
  have hroot_pin : DerivRootCond cfgHi root_H_pos_y4pin_L :=
    derivRootCond_of_checkDerivRootB cfgHi root_H_pos_y4pin_L (by
      rw [checkDerivRootB_congr_lmMask (cfg1 := cfgHi) (cfg2 := cfg_H_pos_y4pin_L) rfl, ← checkDerivRootCoreB_eq]
      exact Kepler.Nli.OxCompact.Masters.Shards.Wing_H_pos_y4pin_L_Tree.hrootB)
  have hd4_slice : ∀ y, (tBox root_H_pos_y4pin_L).mem y → 0 < oxDerivTarget .d4Full cfgHi y := by
    intro y hy
    refine oxDerivTarget_d4Full_mono_B (cfg0 := cfg_H_pos_y4pin_L) rfl rfl rfl ?_ (hroot_pin.coord_pos y hy 0) (hroot_pin.coord_pos y hy 3) (d4_H_pos_L y hy)
    have h0 : (qrToQ cfg_H_pos_y4pin_L.cB : ℝ) ≤ (qrToQ cdLo_H_pos_252_L : ℝ) := by
      dsimp [cfg_H_pos_y4pin_L, cdLo_H_pos_252_L]; simp only [qrToQ_eq_div]; norm_num
    linarith [hB_bounds.1]
  refine oxDebt_pin_y4_sub cfgHi root_H_pos_y4pin_L hroot_pin rfl hd4_slice
    a1 b1 ⟨(63 : Int), 24⟩ hsub1.1 hsub1.2 le_rfl
    (by dsimp [root_H_pos_y4pin_L, vec6]; simp only [qrToQ_eq_div]; norm_num) ?_ hx_pin hx0 hx3.1
  intro y hy hy0l hy0h hy3eq
  refine master_d2_regime_close true true true root_H_pos_252_L_d2 root2_H_pos_252_L
    cdLo_H_pos_252_L cdHi_H_pos_252_L pLo_H_pos_252_L pHi_H_pos_252_L cfgH_LL_d2_lo cfg_H_pos_252_L_d2
    (by rw [checkDerivRootB_congr_lmMask (cfg1 := cfgH_LL_d2_lo) (cfg2 := cfg_H_pos_252_L_d2) rfl, ← checkDerivRootCoreB_eq]
        exact Kepler.Nli.OxCompact.Masters.Shards.Wing_H_pos_252_L_d2_Tree.hrootB)
    ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl
    (by dsimp [cfgH_LL_d2_lo, cdLo_H_pos_252_L]; simp only [qrToQ_eq_div]; norm_num)
    (by dsimp [cfg_H_pos_252_L_d2, cdHi_H_pos_252_L]; simp only [qrToQ_eq_div]; norm_num)
    ⟨rfl, rfl, le_rfl, le_rfl⟩
    (fun z hz => d2_H_LL_lo z (fun i => by
      match i with
      | 0 => exact hz 0
      | 1 => exact hz 1
      | 2 => exact hz 2
      | 3 => have h3 := hz 3; simp only [tBox, root_H_pos_252_L_d2, root_QH_L_merged_d2_lo, vec6, qrToQ_eq_div] at h3 ⊢; constructor <;> linarith
      | 4 => exact hz 4
      | 5 => exact hz 5))
    d2_H_pos_252_L m2d_H_pos_252_L_lo m2d_H_pos_252_L_hi
    hbern hsub1 ⟨le_rfl, le_rfl⟩ ⟨hy0l, hy0h⟩ (hy 1) (hy 2) ⟨le_of_eq hy3eq.symm, le_of_eq hy3eq⟩ (hy 4) (hy 5)

/-- **Master Theorem M4b (`H_pos_252_H`)**: covers `nliOx3q1h_n1_i{8..13,15}` (`y4`-pin + 2-piece `d1+d2` wing collapse). -/
theorem master_H_pos_252_H {cB cA cBb cC a1 b1 : QR}
    (hbern : checkSlice7Corners cdLo_H_pos_252_H cdHi_H_pos_252_H pLo_H_pos_252_H pHi_H_pos_252_H
      true cB cA cBb cC a1 b1 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ = true)
    (hBb : (qrToQ cfg_H_pos_252_H_d1.cBb : ℝ) ≤ (qrToQ cBb : ℝ))
    (hsub1 : (qrToQ (root2_H_pos_252_H.lo 0) : ℝ) ≤ (qrToQ a1 : ℝ) ∧ (qrToQ b1 : ℝ) ≤ (qrToQ (root2_H_pos_252_H.hi 0) : ℝ))
    {x : Fin 6 → ℝ}
    (hx0 : (qrToQ a1 : ℝ) ≤ x 0 ∧ x 0 ≤ (qrToQ b1 : ℝ))
    (hx1 : (qrToQ wLoQR : ℝ) ≤ x 1 ∧ x 1 ≤ (qrToQ wHiQR : ℝ))
    (hx2 : (qrToQ wLoQR : ℝ) ≤ x 2 ∧ x 2 ≤ (qrToQ wHiQR : ℝ))
    (hx3 : (qrToQ (⟨(63 : Int), 24⟩ : QR) : ℝ) ≤ x 3 ∧ x 3 ≤ (qrToQ (⟨(6627 : Int), 2499⟩ : QR) : ℝ))
    (hx4 : (qrToQ wLoQR : ℝ) ≤ x 4 ∧ x 4 ≤ (qrToQ wHiQR : ℝ))
    (hx5 : (qrToQ wLoQR : ℝ) ≤ x 5 ∧ x 5 ≤ (qrToQ wHiQR : ℝ)) :
    0 < oxGenFCfg ⟨true, true, vec6 false true true false true true, cB, cA, cBb, cC⟩ x := by
  set cfgHi : OxDebtCfg := ⟨true, true, vec6 false true true false true true, cB, cA, cBb, cC⟩
  have hB_bounds := checkSlice7Corners_sound hbern
  have hx_pin : (tBox root_H_pos_y4pin_H).mem x := by
    intro i; match i with
    | 0 => dsimp [tBox, root_H_pos_y4pin_H, vec6]; exact ⟨le_trans hsub1.1 hx0.1, le_trans hx0.2 hsub1.2⟩
    | 1 => exact hx1
    | 2 => exact hx2
    | 3 => exact hx3
    | 4 => exact hx4
    | 5 => exact hx5
  have hroot_pin : DerivRootCond cfgHi root_H_pos_y4pin_H :=
    derivRootCond_of_checkDerivRootB cfgHi root_H_pos_y4pin_H (by
      rw [checkDerivRootB_congr_lmMask (cfg1 := cfgHi) (cfg2 := cfg_H_pos_y4pin_H) rfl, ← checkDerivRootCoreB_eq]
      exact Kepler.Nli.OxCompact.Masters.Shards.Wing_H_pos_y4pin_H_Tree.hrootB)
  have hd4_slice : ∀ y, (tBox root_H_pos_y4pin_H).mem y → 0 < oxDerivTarget .d4Full cfgHi y := fun y hy =>
    oxDerivTarget_d4Full_mono_B (cfg0 := cfg_H_pos_y4pin_H) rfl rfl rfl hB_bounds.1
      (hroot_pin.coord_pos y hy 0) (hroot_pin.coord_pos y hy 3) (d4_H_pos_H y hy)
  refine oxDebt_pin_y4_sub cfgHi root_H_pos_y4pin_H hroot_pin rfl hd4_slice
    a1 b1 ⟨(63 : Int), 24⟩ hsub1.1 hsub1.2 le_rfl
    (by dsimp [root_H_pos_y4pin_H, vec6]; simp only [qrToQ_eq_div]; norm_num) ?_ hx_pin hx0 hx3.1
  intro y hy hy0l hy0h hy3eq
  set cfgF : OxDebtCfg := ⟨true, true, vec6 false true true true true true, cB, cA, cBb, cC⟩
  have hrootF_B : checkDerivRootB cfgF root_H_pos_252_H_face = true := by
    rw [checkDerivRootB_congr_lmMask (cfg1 := cfgF) (cfg2 := cfg_H_pos_252_H_d2) rfl, ← checkDerivRootCoreB_eq]
    exact hrootB_H_pos_252_H_face
  have hy_face : (tBox root_H_pos_252_H_face).mem y := by
    intro i; match i with
    | 0 => exact hy 0
    | 1 => exact hy 1
    | 2 => exact hy 2
    | 3 => dsimp [tBox, root_H_pos_252_H_face, vec6]; rw [hy3eq]; exact ⟨le_rfl, le_rfl⟩
    | 4 => exact hy 4
    | 5 => exact hy 5
  have hd1_face : ∀ z, (tBox root_H_pos_252_H_face).mem z →
      (qrToQ wLoQR : ℝ) < z 1 → z 1 < (qrToQ (⟨(43 : Int), 19⟩ : QR) : ℝ) → 0 ≤ oxDerivTarget .d2 cfgF z := by
    intro z hz _ hlt
    have hz_d1 : (tBox root_H_pos_252_H_d1).mem z := by
      intro i; match i with
      | 0 => exact hz 0
      | 1 => exact ⟨(hz 1).1, le_of_lt hlt⟩
      | 2 => exact hz 2
      | 3 => exact hz 3
      | 4 => exact hz 4
      | 5 => exact hz 5
    have h0 := hz 0; have h1 := hz 1; have h2 := hz 2; have h3 := hz 3; have h4 := hz 4; have h5 := hz 5
    simp only [tBox, root_H_pos_252_H_face, vec6, wLoQR, wHiQR, qrToQ_eq_div] at h0 h1 h2 h3 h4 h5
    refine le_of_lt (oxDerivTarget_d2_mono_B_Bb (cfg0 := cfg_H_pos_252_H_d1) rfl rfl hB_bounds.2.1 hBb (by linarith) (by linarith) ?_ ?_ (d1_H_pos_252_H z hz_d1))
    · exact upsX_pos_of_bounds (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    · exact dXPartY2_pos (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have hd2_face : ∀ z, (tBox root_H_pos_252_H_face).mem z →
      (qrToQ (⟨(43 : Int), 19⟩ : QR) : ℝ) ≤ z 1 → 0 ≤ oxD2WingTarget cfgF z := by
    intro z hz hge
    have hz_d2 : (tBox root_H_pos_252_H_d2).mem z := by
      intro i; match i with
      | 0 => exact hz 0
      | 1 => exact ⟨hge, (hz 1).2⟩
      | 2 => exact hz 2
      | 3 => exact hz 3
      | 4 => exact hz 4
      | 5 => exact hz 5
    have hz_qh : (tBox root_QH_H_merged_d2_lo).mem z := by
      intro i; match i with
      | 0 => exact hz 0
      | 1 => exact hz 1
      | 2 => exact hz 2
      | 3 => have h3 := hz 3; simp only [tBox, root_H_pos_252_H_face, root_QH_H_merged_d2_lo, vec6, qrToQ_eq_div] at h3 ⊢; constructor <;> linarith
      | 4 => exact hz 4
      | 5 => exact hz 5
    refine le_of_lt (oxD2WingTarget_pos_of_endpoints (cfgLo := cfgH_HL_d2_lo) (cfgHi := cfg_H_pos_252_H_d2) rfl rfl rfl rfl ?_ hB_bounds.2.1 (d2_H_HL_lo z hz_qh) (d2_H_pos_252_H z hz_d2))
    have h0 : (qrToQ cfgH_HL_d2_lo.cB : ℝ) ≤ (qrToQ cdLo_H_pos_252_H : ℝ) := by
      dsimp [cfgH_HL_d2_lo, cdLo_H_pos_252_H]; simp only [qrToQ_eq_div]; norm_num
    linarith [hB_bounds.1]
  have hcorners : ∀ k : Fin 7, 0 < oxGenFCfg cfgF (cornerVec6 k (y 0) (y 3)) := by
    rw [hy3eq]
    exact oxGenFCfg_corner_pos_of_bern true true false true
      cdLo_H_pos_252_H cdHi_H_pos_252_H pLo_H_pos_252_H pHi_H_pos_252_H
      cB cA cBb cC a1 b1 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩
      hbern (y 0) _ hy0l hy0h le_rfl le_rfl
      (fun k => m2d_H_pos_252_H_lo k (y 0) _ (le_trans hsub1.1 hy0l) (le_trans hy0h hsub1.2) le_rfl le_rfl)
      (fun k => m2d_H_pos_252_H_hi k (y 0) _ (le_trans hsub1.1 hy0l) (le_trans hy0h hsub1.2) le_rfl le_rfl)
  exact ox_wing_collapse_7corners_pt cfgF root_H_pos_252_H_face hrootF_B rfl
    ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩
    (qrToQ (⟨(43 : Int), 19⟩ : QR) : ℝ)
    (by dsimp [wLoQR]; simp only [qrToQ_eq_div]; norm_num)
    (by dsimp [wHiQR]; simp only [qrToQ_eq_div]; norm_num)
    hd1_face hd2_face hy_face hcorners

/-- **Master Theorem M4c (`H_pos_258_H`)**: covers `nliOx3q1h_n1_i14` (`y4`-pin to `2.5854` + 2-piece `d1+d2` wing collapse). -/
theorem master_H_pos_258_H {cA cC : QR}
    (hbern : checkSlice7Corners cdLo_H_pos_258_H cdHi_H_pos_258_H pLo_H_pos_258_H pHi_H_pos_258_H
      true ⟨(63583 : Int), 499999⟩ cA ⟨(947 : Int), 249999⟩ cC
      ⟨(12927 : Int), 4999⟩ ⟨(6627 : Int), 2499⟩ ⟨(12927 : Int), 4999⟩ ⟨(12927 : Int), 4999⟩ = true)
    {x : Fin 6 → ℝ}
    (hx0 : (qrToQ (⟨(12927 : Int), 4999⟩ : QR) : ℝ) ≤ x 0 ∧ x 0 ≤ (qrToQ (⟨(6627 : Int), 2499⟩ : QR) : ℝ))
    (hx1 : (qrToQ wLoQR : ℝ) ≤ x 1 ∧ x 1 ≤ (qrToQ wHiQR : ℝ))
    (hx2 : (qrToQ wLoQR : ℝ) ≤ x 2 ∧ x 2 ≤ (qrToQ wHiQR : ℝ))
    (hx3 : (qrToQ (⟨(12927 : Int), 4999⟩ : QR) : ℝ) ≤ x 3 ∧ x 3 ≤ (qrToQ (⟨(6627 : Int), 2499⟩ : QR) : ℝ))
    (hx4 : (qrToQ wLoQR : ℝ) ≤ x 4 ∧ x 4 ≤ (qrToQ wHiQR : ℝ))
    (hx5 : (qrToQ wLoQR : ℝ) ≤ x 5 ∧ x 5 ≤ (qrToQ wHiQR : ℝ)) :
    0 < oxGenFCfg ⟨true, true, vec6 false true true false true true, ⟨(63583 : Int), 499999⟩, cA, ⟨(947 : Int), 249999⟩, cC⟩ x := by
  set cfgS : OxDebtCfg := ⟨true, true, vec6 false true true false true true, ⟨(63583 : Int), 499999⟩, cA, ⟨(947 : Int), 249999⟩, cC⟩
  have h252_le_258 : (qrToQ (⟨(63 : Int), 24⟩ : QR) : ℝ) ≤ (qrToQ (⟨(12927 : Int), 4999⟩ : QR) : ℝ) := by
    simp only [qrToQ_eq_div]; norm_num
  have hx_pin : (tBox root_H_pos_y4pin_H).mem x := by
    intro i; match i with
    | 0 => dsimp [tBox, root_H_pos_y4pin_H, vec6]; exact ⟨le_trans h252_le_258 hx0.1, hx0.2⟩
    | 1 => exact hx1
    | 2 => exact hx2
    | 3 => dsimp [tBox, root_H_pos_y4pin_H, vec6]; exact ⟨le_trans h252_le_258 hx3.1, hx3.2⟩
    | 4 => exact hx4
    | 5 => exact hx5
  have hroot_pin : DerivRootCond cfgS root_H_pos_y4pin_H :=
    derivRootCond_of_checkDerivRootB cfgS root_H_pos_y4pin_H (by
      rw [checkDerivRootB_congr_lmMask (cfg1 := cfgS) (cfg2 := cfg_H_pos_y4pin_H) rfl, ← checkDerivRootCoreB_eq]
      exact Kepler.Nli.OxCompact.Masters.Shards.Wing_H_pos_y4pin_H_Tree.hrootB)
  have hd4_slice : ∀ y, (tBox root_H_pos_y4pin_H).mem y → 0 < oxDerivTarget .d4Full cfgS y := fun y hy =>
    oxDerivTarget_d4Full_mono_B (cfg0 := cfg_H_pos_y4pin_H) rfl rfl rfl
      (by dsimp [cfg_H_pos_y4pin_H, cfgS]; simp only [qrToQ_eq_div]; norm_num)
      (hroot_pin.coord_pos y hy 0) (hroot_pin.coord_pos y hy 3) (d4_H_pos_H y hy)
  refine oxDebt_pin_y4_sub cfgS root_H_pos_y4pin_H hroot_pin rfl hd4_slice
    ⟨(12927 : Int), 4999⟩ ⟨(6627 : Int), 2499⟩ ⟨(12927 : Int), 4999⟩ h252_le_258 le_rfl h252_le_258
    (by dsimp [root_H_pos_y4pin_H, vec6]; simp only [qrToQ_eq_div]; norm_num) ?_ hx_pin hx0 hx3.1
  intro y hy hy0l hy0h hy3eq
  have hrootF_B : checkDerivRootB cfgS root_H_pos_258_H_face = true := by
    rw [checkDerivRootB_congr_lmMask (cfg1 := cfgS) (cfg2 := cfg_H_pos_258_H_d2) rfl, ← checkDerivRootCoreB_eq]
    exact hrootB_H_pos_258_H_face
  have hy_face : (tBox root_H_pos_258_H_face).mem y := by
    intro i; match i with
    | 0 => exact ⟨hy0l, hy0h⟩
    | 1 => exact hy 1
    | 2 => exact hy 2
    | 3 => dsimp [tBox, root_H_pos_258_H_face, vec6]; rw [hy3eq]; exact ⟨le_rfl, le_rfl⟩
    | 4 => exact hy 4
    | 5 => exact hy 5
  have hd1_face : ∀ z, (tBox root_H_pos_258_H_face).mem z →
      (qrToQ wLoQR : ℝ) < z 1 → z 1 < (qrToQ (⟨(43 : Int), 19⟩ : QR) : ℝ) → 0 ≤ oxDerivTarget .d2 cfgS z := by
    intro z hz _ hlt
    have hz_d1 : (tBox root_H_pos_258_H_d1).mem z := by
      intro i; match i with
      | 0 => exact hz 0
      | 1 => exact ⟨(hz 1).1, le_of_lt hlt⟩
      | 2 => exact hz 2
      | 3 => exact hz 3
      | 4 => exact hz 4
      | 5 => exact hz 5
    exact le_of_lt (by simpa [oxDerivTarget, oxDerivAlg2, oxDerivCoef, cfgS, cfg_H_pos_258_H_d1] using d1_H_pos_258_H z hz_d1)
  have hd2_face : ∀ z, (tBox root_H_pos_258_H_face).mem z →
      (qrToQ (⟨(43 : Int), 19⟩ : QR) : ℝ) ≤ z 1 → 0 ≤ oxD2WingTarget cfgS z := by
    intro z hz hge
    have hz_d2 : (tBox root_H_pos_258_H_d2).mem z := by
      intro i; match i with
      | 0 => exact hz 0
      | 1 => exact ⟨hge, (hz 1).2⟩
      | 2 => exact hz 2
      | 3 => exact hz 3
      | 4 => exact hz 4
      | 5 => exact hz 5
    rw [oxD2WingTarget_congr (cfg1 := cfgS) (cfg2 := cfg_H_pos_258_H_d2) rfl rfl rfl]
    exact le_of_lt (d2_H_pos_258_H z hz_d2)
  have hcorners : ∀ k : Fin 7, 0 < oxGenFCfg cfgS (cornerVec6 k (y 0) (y 3)) := by
    rw [hy3eq]
    exact oxGenFCfg_corner_pos_of_bern true true false false
      cdLo_H_pos_258_H cdHi_H_pos_258_H pLo_H_pos_258_H pHi_H_pos_258_H
      ⟨(63583 : Int), 499999⟩ cA ⟨(947 : Int), 249999⟩ cC
      ⟨(12927 : Int), 4999⟩ ⟨(6627 : Int), 2499⟩ ⟨(12927 : Int), 4999⟩ ⟨(12927 : Int), 4999⟩
      hbern (y 0) _ hy0l hy0h le_rfl le_rfl
      (fun k => m2d_H_pos_258_H_lo k (y 0) _ hy0l hy0h le_rfl le_rfl)
      (fun k => m2d_H_pos_258_H_lo k (y 0) _ hy0l hy0h le_rfl le_rfl)
  exact ox_wing_collapse_7corners_pt cfgS root_H_pos_258_H_face hrootF_B rfl
    ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩
    (qrToQ (⟨(43 : Int), 19⟩ : QR) : ℝ)
    (by dsimp [wLoQR]; simp only [qrToQ_eq_div]; norm_num)
    (by dsimp [wHiQR]; simp only [qrToQ_eq_div]; norm_num)
    hd1_face hd2_face hy_face hcorners

end Kepler.Nli.OxCompact.Masters
