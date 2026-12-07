/-
P2Lc135B5 — lane `t11-222-srccompact-w1` (2026-12-07).

Branch `c135` leaf batch 5: 100 leaves (global indices 1782–2059), cells [10, 11].
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Templates
import Kepler.Text.TaylorCert.PackedToNLI6LeafKitK
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT10
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT11

namespace Kepler.Text.TaylorSecond.NLI6.T11Pilot755
namespace P2Lc135B5

open Kepler.Text
open Kepler.Text.TaylorCert.Packed
open Kepler.Text.TaylorCert.Packed.T755
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero toQ_le toQ_sub)
open Kepler.Text.TaylorSecond.NLI6.T11Pilot
  (PShape6 nodeShape preC mkCtx piLit const1Lit sol0Lit)

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section

namespace L1782
def p : Pc135 where
  lo := CT755Cell10.leafLo ⟨40, by decide⟩
  hi := CT755Cell10.leafHi ⟨40, by decide⟩
  cq := ![⟨(152324311 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(17025411401 : Int), 1279999999⟩, ⟨(145098877 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 1279999999⟩, ⟨(3660001 : Int), 12799999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨40, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1782
namespace L1783
def p : Pc135 where
  lo := CT755Cell10.leafLo ⟨41, by decide⟩
  hi := CT755Cell10.leafHi ⟨41, by decide⟩
  cq := ![⟨(139452933 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(152418879 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨41, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1783
namespace L1785
def p : Pc135 where
  lo := CT755Cell10.leafLo ⟨43, by decide⟩
  hi := CT755Cell10.leafHi ⟨43, by decide⟩
  cq := ![⟨(152324311 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(17025411401 : Int), 1279999999⟩, ⟨(152418879 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 1279999999⟩, ⟨(3660001 : Int), 12799999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨43, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1785
namespace L1788
def p : Pc135 where
  lo := CT755Cell10.leafLo ⟨46, by decide⟩
  hi := CT755Cell10.leafHi ⟨46, by decide⟩
  cq := ![⟨(152324311 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(17025411401 : Int), 1279999999⟩, ⟨(152418879 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 1279999999⟩, ⟨(3660001 : Int), 12799999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨46, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1788
namespace L1789
def p : Pc135 where
  lo := CT755Cell10.leafLo ⟨47, by decide⟩
  hi := CT755Cell10.leafHi ⟨47, by decide⟩
  cq := ![⟨(72944311 : Int), 12499999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(74379439 : Int), 6399999⟩]
  wq := ![⟨(6435689 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 6399999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨47, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1789
namespace L1790
def p : Pc135 where
  lo := CT755Cell10.leafLo ⟨48, by decide⟩
  hi := CT755Cell10.leafHi ⟨48, by decide⟩
  cq := ![⟨(139452933 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(145098877 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨48, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1790
namespace L1792
def p : Pc135 where
  lo := CT755Cell10.leafLo ⟨50, by decide⟩
  hi := CT755Cell10.leafHi ⟨50, by decide⟩
  cq := ![⟨(139452933 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(152418879 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨50, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1792
namespace L1797
def p : Pc135 where
  lo := CT755Cell10.leafLo ⟨55, by decide⟩
  hi := CT755Cell10.leafHi ⟨55, by decide⟩
  cq := ![⟨(139452933 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(16215398029 : Int), 1279999999⟩, ⟨(145098877 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 1279999999⟩, ⟨(3660001 : Int), 12799999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨55, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1797
namespace L1804
def p : Pc135 where
  lo := CT755Cell10.leafLo ⟨62, by decide⟩
  hi := CT755Cell10.leafHi ⟨62, by decide⟩
  cq := ![⟨(139452933 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(16215398029 : Int), 1279999999⟩, ⟨(152418879 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 1279999999⟩, ⟨(3660001 : Int), 12799999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨62, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1804
namespace L1810
def p : Pc135 where
  lo := CT755Cell10.leafLo ⟨68, by decide⟩
  hi := CT755Cell10.leafHi ⟨68, by decide⟩
  cq := ![⟨(139452933 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(145098877 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨68, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1810
namespace L1812
def p : Pc135 where
  lo := CT755Cell10.leafLo ⟨70, by decide⟩
  hi := CT755Cell10.leafHi ⟨70, by decide⟩
  cq := ![⟨(152324311 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(16215398029 : Int), 1279999999⟩, ⟨(145098877 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 1279999999⟩, ⟨(3660001 : Int), 12799999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨70, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1812
namespace L1814
def p : Pc135 where
  lo := CT755Cell10.leafLo ⟨72, by decide⟩
  hi := CT755Cell10.leafHi ⟨72, by decide⟩
  cq := ![⟨(139452933 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(152418879 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨72, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1814
namespace L1817
def p : Pc135 where
  lo := CT755Cell10.leafLo ⟨75, by decide⟩
  hi := CT755Cell10.leafHi ⟨75, by decide⟩
  cq := ![⟨(152324311 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(16215398029 : Int), 1279999999⟩, ⟨(152418879 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 1279999999⟩, ⟨(3660001 : Int), 12799999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨75, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1817
namespace L1824
def p : Pc135 where
  lo := CT755Cell10.leafLo ⟨82, by decide⟩
  hi := CT755Cell10.leafHi ⟨82, by decide⟩
  cq := ![⟨(139452933 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(16215398029 : Int), 1279999999⟩, ⟨(152418879 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 1279999999⟩, ⟨(3660001 : Int), 12799999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨82, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1824
namespace L1827
def p : Pc135 where
  lo := CT755Cell10.leafLo ⟨85, by decide⟩
  hi := CT755Cell10.leafHi ⟨85, by decide⟩
  cq := ![⟨(139452933 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(145098877 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨85, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1827
namespace L1830
def p : Pc135 where
  lo := CT755Cell10.leafLo ⟨88, by decide⟩
  hi := CT755Cell10.leafHi ⟨88, by decide⟩
  cq := ![⟨(152324311 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(17025411401 : Int), 1279999999⟩, ⟨(145098877 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 1279999999⟩, ⟨(3660001 : Int), 12799999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨88, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1830
namespace L1832
def p : Pc135 where
  lo := CT755Cell10.leafLo ⟨90, by decide⟩
  hi := CT755Cell10.leafHi ⟨90, by decide⟩
  cq := ![⟨(139452933 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(152418879 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨90, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1832
namespace L1835
def p : Pc135 where
  lo := CT755Cell10.leafLo ⟨93, by decide⟩
  hi := CT755Cell10.leafHi ⟨93, by decide⟩
  cq := ![⟨(152324311 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(17025411401 : Int), 1279999999⟩, ⟨(152418879 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 1279999999⟩, ⟨(3660001 : Int), 12799999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨93, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1835
namespace L1837
def p : Pc135 where
  lo := CT755Cell10.leafLo ⟨95, by decide⟩
  hi := CT755Cell10.leafHi ⟨95, by decide⟩
  cq := ![⟨(72944311 : Int), 12499999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(74379439 : Int), 6399999⟩]
  wq := ![⟨(6435689 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 6399999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨95, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1837
namespace L1838
def p : Pc135 where
  lo := CT755Cell10.leafLo ⟨96, by decide⟩
  hi := CT755Cell10.leafHi ⟨96, by decide⟩
  cq := ![⟨(139452933 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(145098877 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨96, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1838
namespace L1840
def p : Pc135 where
  lo := CT755Cell10.leafLo ⟨98, by decide⟩
  hi := CT755Cell10.leafHi ⟨98, by decide⟩
  cq := ![⟨(139452933 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(152418879 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨98, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1840
namespace L1859
def p : Pc135 where
  lo := CT755Cell10.leafLo ⟨117, by decide⟩
  hi := CT755Cell10.leafHi ⟨117, by decide⟩
  cq := ![⟨(139452933 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(17025411401 : Int), 1279999999⟩, ⟨(152418879 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 1279999999⟩, ⟨(3660001 : Int), 12799999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨117, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1859
namespace L1889
def p : Pc135 where
  lo := CT755Cell10.leafLo ⟨147, by decide⟩
  hi := CT755Cell10.leafHi ⟨147, by decide⟩
  cq := ![⟨(139452933 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(17025411401 : Int), 1279999999⟩, ⟨(145098877 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 1279999999⟩, ⟨(3660001 : Int), 12799999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨147, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1889
namespace L1894
def p : Pc135 where
  lo := CT755Cell10.leafLo ⟨152, by decide⟩
  hi := CT755Cell10.leafHi ⟨152, by decide⟩
  cq := ![⟨(139452933 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(17025411401 : Int), 1279999999⟩, ⟨(152418879 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 1279999999⟩, ⟨(3660001 : Int), 12799999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨152, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1894
namespace L1897
def p : Pc135 where
  lo := CT755Cell10.leafLo ⟨155, by decide⟩
  hi := CT755Cell10.leafHi ⟨155, by decide⟩
  cq := ![⟨(139452933 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(17025411401 : Int), 1279999999⟩, ⟨(152418879 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 1279999999⟩, ⟨(3660001 : Int), 12799999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨155, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1897
namespace L1910
def p : Pc135 where
  lo := CT755Cell11.leafLo ⟨0, by decide⟩
  hi := CT755Cell11.leafHi ⟨0, by decide⟩
  cq := ![⟨(108768461 : Int), 24999999⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(4104475343 : Int), 319999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 319999999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨0, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1910
namespace L1911
def p : Pc135 where
  lo := CT755Cell11.leafLo ⟨1, by decide⟩
  hi := CT755Cell11.leafHi ⟨1, by decide⟩
  cq := ![⟨(126305383 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨1, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1911
namespace L1912
def p : Pc135 where
  lo := CT755Cell11.leafLo ⟨2, by decide⟩
  hi := CT755Cell11.leafHi ⟨2, by decide⟩
  cq := ![⟨(48768461 : Int), 9999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨2, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1912
namespace L1913
def p : Pc135 where
  lo := CT755Cell11.leafLo ⟨3, by decide⟩
  hi := CT755Cell11.leafHi ⟨3, by decide⟩
  cq := ![⟨(261379227 : Int), 49999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨3, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1913
namespace L1914
def p : Pc135 where
  lo := CT755Cell11.leafLo ⟨4, by decide⟩
  hi := CT755Cell11.leafHi ⟨4, by decide⟩
  cq := ![⟨(48768461 : Int), 9999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨4, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1914
namespace L1915
def p : Pc135 where
  lo := CT755Cell11.leafLo ⟨5, by decide⟩
  hi := CT755Cell11.leafHi ⟨5, by decide⟩
  cq := ![⟨(261379227 : Int), 49999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨5, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1915
namespace L1916
def p : Pc135 where
  lo := CT755Cell11.leafLo ⟨6, by decide⟩
  hi := CT755Cell11.leafHi ⟨6, by decide⟩
  cq := ![⟨(48768461 : Int), 9999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨6, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1916
namespace L1917
def p : Pc135 where
  lo := CT755Cell11.leafLo ⟨7, by decide⟩
  hi := CT755Cell11.leafHi ⟨7, by decide⟩
  cq := ![⟨(261379227 : Int), 49999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨7, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1917
namespace L1918
def p : Pc135 where
  lo := CT755Cell11.leafLo ⟨8, by decide⟩
  hi := CT755Cell11.leafHi ⟨8, by decide⟩
  cq := ![⟨(48768461 : Int), 9999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨8, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1918
namespace L1919
def p : Pc135 where
  lo := CT755Cell11.leafLo ⟨9, by decide⟩
  hi := CT755Cell11.leafHi ⟨9, by decide⟩
  cq := ![⟨(261379227 : Int), 49999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨9, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1919
namespace L1920
def p : Pc135 where
  lo := CT755Cell11.leafLo ⟨10, by decide⟩
  hi := CT755Cell11.leafHi ⟨10, by decide⟩
  cq := ![⟨(126305383 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨10, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1920
namespace L1924
def p : Pc135 where
  lo := CT755Cell11.leafLo ⟨14, by decide⟩
  hi := CT755Cell11.leafHi ⟨14, by decide⟩
  cq := ![⟨(48768461 : Int), 9999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨14, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1924
namespace L1925
def p : Pc135 where
  lo := CT755Cell11.leafLo ⟨15, by decide⟩
  hi := CT755Cell11.leafHi ⟨15, by decide⟩
  cq := ![⟨(261379227 : Int), 49999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨15, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1925
namespace L1926
def p : Pc135 where
  lo := CT755Cell11.leafLo ⟨16, by decide⟩
  hi := CT755Cell11.leafHi ⟨16, by decide⟩
  cq := ![⟨(126305383 : Int), 24999999⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨16, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1926
namespace L1927
def p : Pc135 where
  lo := CT755Cell11.leafLo ⟨17, by decide⟩
  hi := CT755Cell11.leafHi ⟨17, by decide⟩
  cq := ![⟨(108768461 : Int), 24999999⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(4104475343 : Int), 319999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 319999999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨17, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1927
namespace L1928
def p : Pc135 where
  lo := CT755Cell11.leafLo ⟨18, by decide⟩
  hi := CT755Cell11.leafHi ⟨18, by decide⟩
  cq := ![⟨(126305383 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨18, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1928
namespace L1930
def p : Pc135 where
  lo := CT755Cell11.leafLo ⟨20, by decide⟩
  hi := CT755Cell11.leafHi ⟨20, by decide⟩
  cq := ![⟨(261379227 : Int), 49999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨20, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1930
namespace L1933
def p : Pc135 where
  lo := CT755Cell11.leafLo ⟨23, by decide⟩
  hi := CT755Cell11.leafHi ⟨23, by decide⟩
  cq := ![⟨(261379227 : Int), 49999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨23, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1933
namespace L1935
def p : Pc135 where
  lo := CT755Cell11.leafLo ⟨25, by decide⟩
  hi := CT755Cell11.leafHi ⟨25, by decide⟩
  cq := ![⟨(126305383 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨25, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1935
namespace L1936
def p : Pc135 where
  lo := CT755Cell11.leafLo ⟨26, by decide⟩
  hi := CT755Cell11.leafHi ⟨26, by decide⟩
  cq := ![⟨(48768461 : Int), 9999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨26, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1936
namespace L1937
def p : Pc135 where
  lo := CT755Cell11.leafLo ⟨27, by decide⟩
  hi := CT755Cell11.leafHi ⟨27, by decide⟩
  cq := ![⟨(261379227 : Int), 49999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨27, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1937
namespace L1938
def p : Pc135 where
  lo := CT755Cell11.leafLo ⟨28, by decide⟩
  hi := CT755Cell11.leafHi ⟨28, by decide⟩
  cq := ![⟨(48768461 : Int), 9999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨28, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1938
namespace L1939
def p : Pc135 where
  lo := CT755Cell11.leafLo ⟨29, by decide⟩
  hi := CT755Cell11.leafHi ⟨29, by decide⟩
  cq := ![⟨(261379227 : Int), 49999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨29, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1939
namespace L1940
def p : Pc135 where
  lo := CT755Cell11.leafLo ⟨30, by decide⟩
  hi := CT755Cell11.leafHi ⟨30, by decide⟩
  cq := ![⟨(48768461 : Int), 9999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨30, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1940
namespace L1941
def p : Pc135 where
  lo := CT755Cell11.leafLo ⟨31, by decide⟩
  hi := CT755Cell11.leafHi ⟨31, by decide⟩
  cq := ![⟨(261379227 : Int), 49999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨31, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1941
namespace L1942
def p : Pc135 where
  lo := CT755Cell11.leafLo ⟨32, by decide⟩
  hi := CT755Cell11.leafHi ⟨32, by decide⟩
  cq := ![⟨(48768461 : Int), 9999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨32, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1942
namespace L1943
def p : Pc135 where
  lo := CT755Cell11.leafLo ⟨33, by decide⟩
  hi := CT755Cell11.leafHi ⟨33, by decide⟩
  cq := ![⟨(261379227 : Int), 49999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨33, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1943
namespace L1944
def p : Pc135 where
  lo := CT755Cell11.leafLo ⟨34, by decide⟩
  hi := CT755Cell11.leafHi ⟨34, by decide⟩
  cq := ![⟨(126305383 : Int), 24999999⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨34, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1944
namespace L1945
def p : Pc135 where
  lo := CT755Cell11.leafLo ⟨35, by decide⟩
  hi := CT755Cell11.leafHi ⟨35, by decide⟩
  cq := ![⟨(108768461 : Int), 24999999⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(4104475343 : Int), 319999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 319999999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨35, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1945
namespace L1946
def p : Pc135 where
  lo := CT755Cell11.leafLo ⟨36, by decide⟩
  hi := CT755Cell11.leafHi ⟨36, by decide⟩
  cq := ![⟨(126305383 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨36, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1946
namespace L1947
def p : Pc135 where
  lo := CT755Cell11.leafLo ⟨37, by decide⟩
  hi := CT755Cell11.leafHi ⟨37, by decide⟩
  cq := ![⟨(48768461 : Int), 9999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨37, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1947
namespace L1948
def p : Pc135 where
  lo := CT755Cell11.leafLo ⟨38, by decide⟩
  hi := CT755Cell11.leafHi ⟨38, by decide⟩
  cq := ![⟨(261379227 : Int), 49999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨38, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1948
namespace L1949
def p : Pc135 where
  lo := CT755Cell11.leafLo ⟨39, by decide⟩
  hi := CT755Cell11.leafHi ⟨39, by decide⟩
  cq := ![⟨(48768461 : Int), 9999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨39, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1949
namespace L1950
def p : Pc135 where
  lo := CT755Cell11.leafLo ⟨40, by decide⟩
  hi := CT755Cell11.leafHi ⟨40, by decide⟩
  cq := ![⟨(261379227 : Int), 49999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨40, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1950
namespace L1951
def p : Pc135 where
  lo := CT755Cell11.leafLo ⟨41, by decide⟩
  hi := CT755Cell11.leafHi ⟨41, by decide⟩
  cq := ![⟨(48768461 : Int), 9999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨41, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1951
namespace L1952
def p : Pc135 where
  lo := CT755Cell11.leafLo ⟨42, by decide⟩
  hi := CT755Cell11.leafHi ⟨42, by decide⟩
  cq := ![⟨(261379227 : Int), 49999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨42, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1952
namespace L1953
def p : Pc135 where
  lo := CT755Cell11.leafLo ⟨43, by decide⟩
  hi := CT755Cell11.leafHi ⟨43, by decide⟩
  cq := ![⟨(48768461 : Int), 9999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨43, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1953
namespace L1954
def p : Pc135 where
  lo := CT755Cell11.leafLo ⟨44, by decide⟩
  hi := CT755Cell11.leafHi ⟨44, by decide⟩
  cq := ![⟨(261379227 : Int), 49999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨44, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1954
namespace L1955
def p : Pc135 where
  lo := CT755Cell11.leafLo ⟨45, by decide⟩
  hi := CT755Cell11.leafHi ⟨45, by decide⟩
  cq := ![⟨(126305383 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨45, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1955
namespace L1956
def p : Pc135 where
  lo := CT755Cell11.leafLo ⟨46, by decide⟩
  hi := CT755Cell11.leafHi ⟨46, by decide⟩
  cq := ![⟨(48768461 : Int), 9999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨46, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1956
namespace L1957
def p : Pc135 where
  lo := CT755Cell11.leafLo ⟨47, by decide⟩
  hi := CT755Cell11.leafHi ⟨47, by decide⟩
  cq := ![⟨(261379227 : Int), 49999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨47, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1957
namespace L1958
def p : Pc135 where
  lo := CT755Cell11.leafLo ⟨48, by decide⟩
  hi := CT755Cell11.leafHi ⟨48, by decide⟩
  cq := ![⟨(48768461 : Int), 9999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨48, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1958
namespace L1959
def p : Pc135 where
  lo := CT755Cell11.leafLo ⟨49, by decide⟩
  hi := CT755Cell11.leafHi ⟨49, by decide⟩
  cq := ![⟨(261379227 : Int), 49999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨49, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1959
namespace L1960
def p : Pc135 where
  lo := CT755Cell11.leafLo ⟨50, by decide⟩
  hi := CT755Cell11.leafHi ⟨50, by decide⟩
  cq := ![⟨(48768461 : Int), 9999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨50, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1960
namespace L1961
def p : Pc135 where
  lo := CT755Cell11.leafLo ⟨51, by decide⟩
  hi := CT755Cell11.leafHi ⟨51, by decide⟩
  cq := ![⟨(261379227 : Int), 49999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨51, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1961
namespace L1962
def p : Pc135 where
  lo := CT755Cell11.leafLo ⟨52, by decide⟩
  hi := CT755Cell11.leafHi ⟨52, by decide⟩
  cq := ![⟨(48768461 : Int), 9999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨52, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1962
namespace L1963
def p : Pc135 where
  lo := CT755Cell11.leafLo ⟨53, by decide⟩
  hi := CT755Cell11.leafHi ⟨53, by decide⟩
  cq := ![⟨(261379227 : Int), 49999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨53, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1963
namespace L1964
def p : Pc135 where
  lo := CT755Cell11.leafLo ⟨54, by decide⟩
  hi := CT755Cell11.leafHi ⟨54, by decide⟩
  cq := ![⟨(126305383 : Int), 24999999⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨54, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1964
namespace L1965
def p : Pc135 where
  lo := CT755Cell11.leafLo ⟨55, by decide⟩
  hi := CT755Cell11.leafHi ⟨55, by decide⟩
  cq := ![⟨(108768461 : Int), 24999999⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(4104475343 : Int), 319999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 319999999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨55, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1965
namespace L1966
def p : Pc135 where
  lo := CT755Cell11.leafLo ⟨56, by decide⟩
  hi := CT755Cell11.leafHi ⟨56, by decide⟩
  cq := ![⟨(126305383 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨56, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1966
namespace L1968
def p : Pc135 where
  lo := CT755Cell11.leafLo ⟨58, by decide⟩
  hi := CT755Cell11.leafHi ⟨58, by decide⟩
  cq := ![⟨(261379227 : Int), 49999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨58, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1968
namespace L1971
def p : Pc135 where
  lo := CT755Cell11.leafLo ⟨61, by decide⟩
  hi := CT755Cell11.leafHi ⟨61, by decide⟩
  cq := ![⟨(261379227 : Int), 49999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨61, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1971
namespace L1973
def p : Pc135 where
  lo := CT755Cell11.leafLo ⟨63, by decide⟩
  hi := CT755Cell11.leafHi ⟨63, by decide⟩
  cq := ![⟨(126305383 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨63, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1973
namespace L1974
def p : Pc135 where
  lo := CT755Cell11.leafLo ⟨64, by decide⟩
  hi := CT755Cell11.leafHi ⟨64, by decide⟩
  cq := ![⟨(48768461 : Int), 9999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨64, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1974
namespace L1975
def p : Pc135 where
  lo := CT755Cell11.leafLo ⟨65, by decide⟩
  hi := CT755Cell11.leafHi ⟨65, by decide⟩
  cq := ![⟨(261379227 : Int), 49999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨65, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1975
namespace L1976
def p : Pc135 where
  lo := CT755Cell11.leafLo ⟨66, by decide⟩
  hi := CT755Cell11.leafHi ⟨66, by decide⟩
  cq := ![⟨(48768461 : Int), 9999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨66, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1976
namespace L1977
def p : Pc135 where
  lo := CT755Cell11.leafLo ⟨67, by decide⟩
  hi := CT755Cell11.leafHi ⟨67, by decide⟩
  cq := ![⟨(261379227 : Int), 49999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨67, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1977
namespace L1978
def p : Pc135 where
  lo := CT755Cell11.leafLo ⟨68, by decide⟩
  hi := CT755Cell11.leafHi ⟨68, by decide⟩
  cq := ![⟨(48768461 : Int), 9999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨68, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1978
namespace L1979
def p : Pc135 where
  lo := CT755Cell11.leafLo ⟨69, by decide⟩
  hi := CT755Cell11.leafHi ⟨69, by decide⟩
  cq := ![⟨(261379227 : Int), 49999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨69, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1979
namespace L1980
def p : Pc135 where
  lo := CT755Cell11.leafLo ⟨70, by decide⟩
  hi := CT755Cell11.leafHi ⟨70, by decide⟩
  cq := ![⟨(48768461 : Int), 9999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨70, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1980
namespace L1981
def p : Pc135 where
  lo := CT755Cell11.leafLo ⟨71, by decide⟩
  hi := CT755Cell11.leafHi ⟨71, by decide⟩
  cq := ![⟨(261379227 : Int), 49999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨71, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1981
namespace L1982
def p : Pc135 where
  lo := CT755Cell11.leafLo ⟨72, by decide⟩
  hi := CT755Cell11.leafHi ⟨72, by decide⟩
  cq := ![⟨(126305383 : Int), 24999999⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨72, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1982
namespace L1983
def p : Pc135 where
  lo := CT755Cell11.leafLo ⟨73, by decide⟩
  hi := CT755Cell11.leafHi ⟨73, by decide⟩
  cq := ![⟨(108768461 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨73, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1983
namespace L1990
def p : Pc135 where
  lo := CT755Cell11.leafLo ⟨80, by decide⟩
  hi := CT755Cell11.leafHi ⟨80, by decide⟩
  cq := ![⟨(108768461 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨80, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1990
namespace L1995
def p : Pc135 where
  lo := CT755Cell11.leafLo ⟨85, by decide⟩
  hi := CT755Cell11.leafHi ⟨85, by decide⟩
  cq := ![⟨(108768461 : Int), 24999999⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨85, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1995
namespace L2004
def p : Pc135 where
  lo := CT755Cell11.leafLo ⟨94, by decide⟩
  hi := CT755Cell11.leafHi ⟨94, by decide⟩
  cq := ![⟨(126305383 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨94, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L2004
namespace L2007
def p : Pc135 where
  lo := CT755Cell11.leafLo ⟨97, by decide⟩
  hi := CT755Cell11.leafHi ⟨97, by decide⟩
  cq := ![⟨(126305383 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨97, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L2007
namespace L2010
def p : Pc135 where
  lo := CT755Cell11.leafLo ⟨100, by decide⟩
  hi := CT755Cell11.leafHi ⟨100, by decide⟩
  cq := ![⟨(108768461 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨100, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L2010
namespace L2015
def p : Pc135 where
  lo := CT755Cell11.leafLo ⟨105, by decide⟩
  hi := CT755Cell11.leafHi ⟨105, by decide⟩
  cq := ![⟨(108768461 : Int), 24999999⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨105, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L2015
namespace L2029
def p : Pc135 where
  lo := CT755Cell11.leafLo ⟨119, by decide⟩
  hi := CT755Cell11.leafHi ⟨119, by decide⟩
  cq := ![⟨(126305383 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨119, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L2029
namespace L2034
def p : Pc135 where
  lo := CT755Cell11.leafLo ⟨124, by decide⟩
  hi := CT755Cell11.leafHi ⟨124, by decide⟩
  cq := ![⟨(126305383 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨124, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L2034
namespace L2036
def p : Pc135 where
  lo := CT755Cell11.leafLo ⟨126, by decide⟩
  hi := CT755Cell11.leafHi ⟨126, by decide⟩
  cq := ![⟨(108768461 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨126, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L2036
namespace L2043
def p : Pc135 where
  lo := CT755Cell11.leafLo ⟨133, by decide⟩
  hi := CT755Cell11.leafHi ⟨133, by decide⟩
  cq := ![⟨(108768461 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨133, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L2043
namespace L2048
def p : Pc135 where
  lo := CT755Cell11.leafLo ⟨138, by decide⟩
  hi := CT755Cell11.leafHi ⟨138, by decide⟩
  cq := ![⟨(108768461 : Int), 24999999⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨138, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L2048
namespace L2059
def p : Pc135 where
  lo := CT755Cell11.leafLo ⟨149, by decide⟩
  hi := CT755Cell11.leafHi ⟨149, by decide⟩
  cq := ![⟨(126305383 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨149, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L2059
end

end P2Lc135B5
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
