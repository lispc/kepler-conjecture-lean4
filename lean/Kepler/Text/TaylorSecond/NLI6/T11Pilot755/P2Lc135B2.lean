/-
P2Lc135B2 — lane `t11-222-srccompact-w1` (2026-12-07).

Branch `c135` leaf batch 2: 100 leaves (global indices 890–1301), cells [3, 4, 5, 6].
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Templates
import Kepler.Text.TaylorCert.PackedToNLI6LeafKitK
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT3
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT4
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT5
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT6

namespace Kepler.Text.TaylorSecond.NLI6.T11Pilot755
namespace P2Lc135B2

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

namespace L890
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨254, by decide⟩
  hi := CT755Cell3.leafHi ⟨254, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(3651287 : Int), 319999⟩, ⟨(294962853 : Int), 19999999⟩, ⟨(4152657 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 63999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 63999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨254, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L890
namespace L897
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨261, by decide⟩
  hi := CT755Cell3.leafHi ⟨261, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(3651287 : Int), 319999⟩, ⟨(294962853 : Int), 19999999⟩, ⟨(4654027 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 63999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 63999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨261, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L897
namespace L902
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨266, by decide⟩
  hi := CT755Cell3.leafHi ⟨266, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(3651287 : Int), 319999⟩, ⟨(294962853 : Int), 19999999⟩, ⟨(4654027 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 63999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 63999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨266, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L902
namespace L905
def p : Pc135 where
  lo := CT755Cell4.leafLo ⟨2, by decide⟩
  hi := CT755Cell4.leafHi ⟨2, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(16617095673 : Int), 1279999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(428821761 : Int), 1279999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨2, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L905
namespace L908
def p : Pc135 where
  lo := CT755Cell4.leafLo ⟨5, by decide⟩
  hi := CT755Cell4.leafHi ⟨5, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(16617095673 : Int), 1279999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(428821761 : Int), 1279999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨5, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L908
namespace L923
def p : Pc135 where
  lo := CT755Cell4.leafLo ⟨20, by decide⟩
  hi := CT755Cell4.leafHi ⟨20, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(512263493 : Int), 39999999⟩, ⟨(16617095673 : Int), 1279999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 39999999⟩, ⟨(428821761 : Int), 1279999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨20, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L923
namespace L929
def p : Pc135 where
  lo := CT755Cell4.leafLo ⟨26, by decide⟩
  hi := CT755Cell4.leafHi ⟨26, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(512263493 : Int), 39999999⟩, ⟨(16617095673 : Int), 1279999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 39999999⟩, ⟨(428821761 : Int), 1279999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨26, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L929
namespace L942
def p : Pc135 where
  lo := CT755Cell4.leafLo ⟨39, by decide⟩
  hi := CT755Cell4.leafHi ⟨39, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(16617095673 : Int), 1279999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(428821761 : Int), 1279999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨39, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L942
namespace L944
def p : Pc135 where
  lo := CT755Cell4.leafLo ⟨41, by decide⟩
  hi := CT755Cell4.leafHi ⟨41, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(16617095673 : Int), 1279999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(428821761 : Int), 1279999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨41, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L944
namespace L951
def p : Pc135 where
  lo := CT755Cell4.leafLo ⟨48, by decide⟩
  hi := CT755Cell4.leafHi ⟨48, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(16617095673 : Int), 1279999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(428821761 : Int), 1279999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨48, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L951
namespace L953
def p : Pc135 where
  lo := CT755Cell4.leafLo ⟨50, by decide⟩
  hi := CT755Cell4.leafHi ⟨50, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(16617095673 : Int), 1279999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(428821761 : Int), 1279999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨50, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L953
namespace L956
def p : Pc135 where
  lo := CT755Cell4.leafLo ⟨53, by decide⟩
  hi := CT755Cell4.leafHi ⟨53, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(512263493 : Int), 39999999⟩, ⟨(16617095673 : Int), 1279999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 39999999⟩, ⟨(428821761 : Int), 1279999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨53, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L956
namespace L976
def p : Pc135 where
  lo := CT755Cell4.leafLo ⟨73, by decide⟩
  hi := CT755Cell4.leafHi ⟨73, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(16617095673 : Int), 1279999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(428821761 : Int), 1279999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨73, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L976
namespace L979
def p : Pc135 where
  lo := CT755Cell4.leafLo ⟨76, by decide⟩
  hi := CT755Cell4.leafHi ⟨76, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(16617095673 : Int), 1279999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(428821761 : Int), 1279999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨76, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L979
namespace L994
def p : Pc135 where
  lo := CT755Cell4.leafLo ⟨91, by decide⟩
  hi := CT755Cell4.leafHi ⟨91, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(512263493 : Int), 39999999⟩, ⟨(16617095673 : Int), 1279999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 39999999⟩, ⟨(428821761 : Int), 1279999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨91, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L994
namespace L1002
def p : Pc135 where
  lo := CT755Cell4.leafLo ⟨99, by decide⟩
  hi := CT755Cell4.leafHi ⟨99, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(512263493 : Int), 39999999⟩, ⟨(16617095673 : Int), 1279999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 39999999⟩, ⟨(428821761 : Int), 1279999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨99, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1002
namespace L1019
def p : Pc135 where
  lo := CT755Cell4.leafLo ⟨116, by decide⟩
  hi := CT755Cell4.leafHi ⟨116, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(16617095673 : Int), 1279999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(428821761 : Int), 1279999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨116, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1019
namespace L1021
def p : Pc135 where
  lo := CT755Cell4.leafLo ⟨118, by decide⟩
  hi := CT755Cell4.leafHi ⟨118, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(512263493 : Int), 39999999⟩, ⟨(16617095673 : Int), 1279999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 39999999⟩, ⟨(428821761 : Int), 1279999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨118, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1021
namespace L1022
def p : Pc135 where
  lo := CT755Cell4.leafLo ⟨119, by decide⟩
  hi := CT755Cell4.leafHi ⟨119, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(16617095673 : Int), 1279999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(428821761 : Int), 1279999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨119, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1022
namespace L1025
def p : Pc135 where
  lo := CT755Cell4.leafLo ⟨122, by decide⟩
  hi := CT755Cell4.leafHi ⟨122, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(512263493 : Int), 39999999⟩, ⟨(16617095673 : Int), 1279999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 39999999⟩, ⟨(428821761 : Int), 1279999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨122, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1025
namespace L1030
def p : Pc135 where
  lo := CT755Cell4.leafLo ⟨127, by decide⟩
  hi := CT755Cell4.leafHi ⟨127, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(16617095673 : Int), 1279999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(428821761 : Int), 1279999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨127, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1030
namespace L1032
def p : Pc135 where
  lo := CT755Cell4.leafLo ⟨129, by decide⟩
  hi := CT755Cell4.leafHi ⟨129, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(512263493 : Int), 39999999⟩, ⟨(16617095673 : Int), 1279999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 39999999⟩, ⟨(428821761 : Int), 1279999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨129, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1032
namespace L1033
def p : Pc135 where
  lo := CT755Cell4.leafLo ⟨130, by decide⟩
  hi := CT755Cell4.leafHi ⟨130, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(16617095673 : Int), 1279999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(428821761 : Int), 1279999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨130, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1033
namespace L1036
def p : Pc135 where
  lo := CT755Cell4.leafLo ⟨133, by decide⟩
  hi := CT755Cell4.leafHi ⟨133, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(512263493 : Int), 39999999⟩, ⟨(16617095673 : Int), 1279999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 39999999⟩, ⟨(428821761 : Int), 1279999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨133, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1036
namespace L1055
def p : Pc135 where
  lo := CT755Cell5.leafLo ⟨1, by decide⟩
  hi := CT755Cell5.leafHi ⟨1, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(3974520239 : Int), 319999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(72548239 : Int), 319999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨1, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1055
namespace L1056
def p : Pc135 where
  lo := CT755Cell5.leafLo ⟨2, by decide⟩
  hi := CT755Cell5.leafHi ⟨2, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(3974520239 : Int), 319999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(72548239 : Int), 319999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨2, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1056
namespace L1057
def p : Pc135 where
  lo := CT755Cell5.leafLo ⟨3, by decide⟩
  hi := CT755Cell5.leafHi ⟨3, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(3974520239 : Int), 319999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(72548239 : Int), 319999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨3, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1057
namespace L1058
def p : Pc135 where
  lo := CT755Cell5.leafLo ⟨4, by decide⟩
  hi := CT755Cell5.leafHi ⟨4, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(3974520239 : Int), 319999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(72548239 : Int), 319999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨4, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1058
namespace L1060
def p : Pc135 where
  lo := CT755Cell5.leafLo ⟨6, by decide⟩
  hi := CT755Cell5.leafHi ⟨6, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(3974520239 : Int), 319999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(72548239 : Int), 319999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨6, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1060
namespace L1067
def p : Pc135 where
  lo := CT755Cell5.leafLo ⟨13, by decide⟩
  hi := CT755Cell5.leafHi ⟨13, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(3974520239 : Int), 319999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(72548239 : Int), 319999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨13, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1067
namespace L1074
def p : Pc135 where
  lo := CT755Cell5.leafLo ⟨20, by decide⟩
  hi := CT755Cell5.leafHi ⟨20, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(3974520239 : Int), 319999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(72548239 : Int), 319999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨20, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1074
namespace L1076
def p : Pc135 where
  lo := CT755Cell5.leafLo ⟨22, by decide⟩
  hi := CT755Cell5.leafHi ⟨22, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(512263493 : Int), 39999999⟩, ⟨(3974520239 : Int), 319999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 39999999⟩, ⟨(72548239 : Int), 319999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨22, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1076
namespace L1081
def p : Pc135 where
  lo := CT755Cell5.leafLo ⟨27, by decide⟩
  hi := CT755Cell5.leafHi ⟨27, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(512263493 : Int), 39999999⟩, ⟨(3974520239 : Int), 319999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 39999999⟩, ⟨(72548239 : Int), 319999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨27, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1081
namespace L1085
def p : Pc135 where
  lo := CT755Cell5.leafLo ⟨31, by decide⟩
  hi := CT755Cell5.leafHi ⟨31, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(512263493 : Int), 39999999⟩, ⟨(3974520239 : Int), 319999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 39999999⟩, ⟨(72548239 : Int), 319999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨31, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1085
namespace L1088
def p : Pc135 where
  lo := CT755Cell5.leafLo ⟨34, by decide⟩
  hi := CT755Cell5.leafHi ⟨34, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(3974520239 : Int), 319999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(72548239 : Int), 319999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨34, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1088
namespace L1090
def p : Pc135 where
  lo := CT755Cell5.leafLo ⟨36, by decide⟩
  hi := CT755Cell5.leafHi ⟨36, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(512263493 : Int), 39999999⟩, ⟨(3974520239 : Int), 319999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 39999999⟩, ⟨(72548239 : Int), 319999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨36, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1090
namespace L1095
def p : Pc135 where
  lo := CT755Cell5.leafLo ⟨41, by decide⟩
  hi := CT755Cell5.leafHi ⟨41, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(512263493 : Int), 39999999⟩, ⟨(3974520239 : Int), 319999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 39999999⟩, ⟨(72548239 : Int), 319999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨41, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1095
namespace L1102
def p : Pc135 where
  lo := CT755Cell5.leafLo ⟨48, by decide⟩
  hi := CT755Cell5.leafHi ⟨48, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(512263493 : Int), 39999999⟩, ⟨(3974520239 : Int), 319999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 39999999⟩, ⟨(72548239 : Int), 319999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨48, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1102
namespace L1116
def p : Pc135 where
  lo := CT755Cell5.leafLo ⟨62, by decide⟩
  hi := CT755Cell5.leafHi ⟨62, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(3974520239 : Int), 319999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(72548239 : Int), 319999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨62, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1116
namespace L1118
def p : Pc135 where
  lo := CT755Cell5.leafLo ⟨64, by decide⟩
  hi := CT755Cell5.leafHi ⟨64, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(3974520239 : Int), 319999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(72548239 : Int), 319999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨64, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1118
namespace L1124
def p : Pc135 where
  lo := CT755Cell5.leafLo ⟨70, by decide⟩
  hi := CT755Cell5.leafHi ⟨70, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(3974520239 : Int), 319999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(72548239 : Int), 319999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨70, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1124
namespace L1126
def p : Pc135 where
  lo := CT755Cell5.leafLo ⟨72, by decide⟩
  hi := CT755Cell5.leafHi ⟨72, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(3974520239 : Int), 319999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(72548239 : Int), 319999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨72, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1126
namespace L1141
def p : Pc135 where
  lo := CT755Cell5.leafLo ⟨87, by decide⟩
  hi := CT755Cell5.leafHi ⟨87, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(3974520239 : Int), 319999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(72548239 : Int), 319999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨87, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1141
namespace L1142
def p : Pc135 where
  lo := CT755Cell5.leafLo ⟨88, by decide⟩
  hi := CT755Cell5.leafHi ⟨88, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(3974520239 : Int), 319999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(72548239 : Int), 319999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨88, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1142
namespace L1143
def p : Pc135 where
  lo := CT755Cell5.leafLo ⟨89, by decide⟩
  hi := CT755Cell5.leafHi ⟨89, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(3974520239 : Int), 319999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(72548239 : Int), 319999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨89, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1143
namespace L1144
def p : Pc135 where
  lo := CT755Cell5.leafLo ⟨90, by decide⟩
  hi := CT755Cell5.leafHi ⟨90, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(3974520239 : Int), 319999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(72548239 : Int), 319999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨90, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1144
namespace L1146
def p : Pc135 where
  lo := CT755Cell5.leafLo ⟨92, by decide⟩
  hi := CT755Cell5.leafHi ⟨92, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(3974520239 : Int), 319999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(72548239 : Int), 319999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨92, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1146
namespace L1153
def p : Pc135 where
  lo := CT755Cell5.leafLo ⟨99, by decide⟩
  hi := CT755Cell5.leafHi ⟨99, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(3974520239 : Int), 319999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(72548239 : Int), 319999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨99, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1153
namespace L1156
def p : Pc135 where
  lo := CT755Cell5.leafLo ⟨102, by decide⟩
  hi := CT755Cell5.leafHi ⟨102, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(512263493 : Int), 39999999⟩, ⟨(3974520239 : Int), 319999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 39999999⟩, ⟨(72548239 : Int), 319999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨102, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1156
namespace L1161
def p : Pc135 where
  lo := CT755Cell5.leafLo ⟨107, by decide⟩
  hi := CT755Cell5.leafHi ⟨107, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(3974520239 : Int), 319999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(72548239 : Int), 319999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨107, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1161
namespace L1165
def p : Pc135 where
  lo := CT755Cell5.leafLo ⟨111, by decide⟩
  hi := CT755Cell5.leafHi ⟨111, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(512263493 : Int), 39999999⟩, ⟨(3974520239 : Int), 319999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 39999999⟩, ⟨(72548239 : Int), 319999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨111, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1165
namespace L1170
def p : Pc135 where
  lo := CT755Cell5.leafLo ⟨116, by decide⟩
  hi := CT755Cell5.leafHi ⟨116, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(512263493 : Int), 39999999⟩, ⟨(3974520239 : Int), 319999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 39999999⟩, ⟨(72548239 : Int), 319999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨116, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1170
namespace L1180
def p : Pc135 where
  lo := CT755Cell5.leafLo ⟨126, by decide⟩
  hi := CT755Cell5.leafHi ⟨126, by decide⟩
  cq := ![⟨(59097 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(495918831 : Int), 39999999⟩, ⟨(3974520239 : Int), 319999999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(8172331 : Int), 39999999⟩, ⟨(72548239 : Int), 319999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨126, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1180
namespace L1182
def p : Pc135 where
  lo := CT755Cell5.leafLo ⟨128, by decide⟩
  hi := CT755Cell5.leafHi ⟨128, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(512263493 : Int), 39999999⟩, ⟨(3974520239 : Int), 319999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 39999999⟩, ⟨(72548239 : Int), 319999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨128, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1182
namespace L1185
def p : Pc135 where
  lo := CT755Cell5.leafLo ⟨131, by decide⟩
  hi := CT755Cell5.leafHi ⟨131, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(3974520239 : Int), 319999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(72548239 : Int), 319999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨131, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1185
namespace L1190
def p : Pc135 where
  lo := CT755Cell5.leafLo ⟨136, by decide⟩
  hi := CT755Cell5.leafHi ⟨136, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(512263493 : Int), 39999999⟩, ⟨(3974520239 : Int), 319999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 39999999⟩, ⟨(72548239 : Int), 319999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨136, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1190
namespace L1198
def p : Pc135 where
  lo := CT755Cell5.leafLo ⟨144, by decide⟩
  hi := CT755Cell5.leafHi ⟨144, by decide⟩
  cq := ![⟨(59097 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(495918831 : Int), 39999999⟩, ⟨(3974520239 : Int), 319999999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(8172331 : Int), 39999999⟩, ⟨(72548239 : Int), 319999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨144, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1198
namespace L1201
def p : Pc135 where
  lo := CT755Cell5.leafLo ⟨147, by decide⟩
  hi := CT755Cell5.leafHi ⟨147, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(512263493 : Int), 39999999⟩, ⟨(3974520239 : Int), 319999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 39999999⟩, ⟨(72548239 : Int), 319999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨147, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1201
namespace L1222
def p : Pc135 where
  lo := CT755Cell5.leafLo ⟨168, by decide⟩
  hi := CT755Cell5.leafHi ⟨168, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(3974520239 : Int), 319999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(72548239 : Int), 319999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨168, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1222
namespace L1224
def p : Pc135 where
  lo := CT755Cell5.leafLo ⟨170, by decide⟩
  hi := CT755Cell5.leafHi ⟨170, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(3974520239 : Int), 319999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(72548239 : Int), 319999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨170, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1224
namespace L1230
def p : Pc135 where
  lo := CT755Cell5.leafLo ⟨176, by decide⟩
  hi := CT755Cell5.leafHi ⟨176, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(3974520239 : Int), 319999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(72548239 : Int), 319999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨176, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1230
namespace L1232
def p : Pc135 where
  lo := CT755Cell5.leafLo ⟨178, by decide⟩
  hi := CT755Cell5.leafHi ⟨178, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(512263493 : Int), 39999999⟩, ⟨(3974520239 : Int), 319999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 39999999⟩, ⟨(72548239 : Int), 319999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨178, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1232
namespace L1233
def p : Pc135 where
  lo := CT755Cell5.leafLo ⟨179, by decide⟩
  hi := CT755Cell5.leafHi ⟨179, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(3974520239 : Int), 319999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(72548239 : Int), 319999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨179, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1233
namespace L1236
def p : Pc135 where
  lo := CT755Cell5.leafLo ⟨182, by decide⟩
  hi := CT755Cell5.leafHi ⟨182, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(512263493 : Int), 39999999⟩, ⟨(3974520239 : Int), 319999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 39999999⟩, ⟨(72548239 : Int), 319999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨182, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1236
namespace L1250
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨0, by decide⟩
  hi := CT755Cell6.leafHi ⟨0, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(3149917 : Int), 319999⟩, ⟨(4605845343 : Int), 319999999⟩, ⟨(3149917 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 63999⟩, ⟨(298866657 : Int), 319999999⟩, ⟨(50137 : Int), 63999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨0, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1250
namespace L1251
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨1, by decide⟩
  hi := CT755Cell6.leafHi ⟨1, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(3149917 : Int), 319999⟩, ⟨(4605845343 : Int), 319999999⟩, ⟨(3149917 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 63999⟩, ⟨(298866657 : Int), 319999999⟩, ⟨(50137 : Int), 63999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨1, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1251
namespace L1252
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨2, by decide⟩
  hi := CT755Cell6.leafHi ⟨2, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(3149917 : Int), 319999⟩, ⟨(4605845343 : Int), 319999999⟩, ⟨(3149917 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 63999⟩, ⟨(298866657 : Int), 319999999⟩, ⟨(50137 : Int), 63999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨2, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1252
namespace L1253
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨3, by decide⟩
  hi := CT755Cell6.leafHi ⟨3, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(3149917 : Int), 319999⟩, ⟨(4605845343 : Int), 319999999⟩, ⟨(3149917 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 63999⟩, ⟨(298866657 : Int), 319999999⟩, ⟨(50137 : Int), 63999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨3, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1253
namespace L1254
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨4, by decide⟩
  hi := CT755Cell6.leafHi ⟨4, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(3149917 : Int), 319999⟩, ⟨(4605845343 : Int), 319999999⟩, ⟨(3149917 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 63999⟩, ⟨(298866657 : Int), 319999999⟩, ⟨(50137 : Int), 63999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨4, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1254
namespace L1255
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨5, by decide⟩
  hi := CT755Cell6.leafHi ⟨5, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8912824029 : Int), 639999999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨5, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1255
namespace L1256
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨6, by decide⟩
  hi := CT755Cell6.leafHi ⟨6, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8912824029 : Int), 639999999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨6, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1256
namespace L1258
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨8, by decide⟩
  hi := CT755Cell6.leafHi ⟨8, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8912824029 : Int), 639999999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨8, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1258
namespace L1260
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨10, by decide⟩
  hi := CT755Cell6.leafHi ⟨10, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8912824029 : Int), 639999999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨10, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1260
namespace L1261
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨11, by decide⟩
  hi := CT755Cell6.leafHi ⟨11, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8912824029 : Int), 639999999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨11, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1261
namespace L1263
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨13, by decide⟩
  hi := CT755Cell6.leafHi ⟨13, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8912824029 : Int), 639999999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨13, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1263
namespace L1265
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨15, by decide⟩
  hi := CT755Cell6.leafHi ⟨15, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8912824029 : Int), 639999999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨15, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1265
namespace L1266
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨16, by decide⟩
  hi := CT755Cell6.leafHi ⟨16, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8912824029 : Int), 639999999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨16, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1266
namespace L1268
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨18, by decide⟩
  hi := CT755Cell6.leafHi ⟨18, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8912824029 : Int), 639999999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨18, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1268
namespace L1270
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨20, by decide⟩
  hi := CT755Cell6.leafHi ⟨20, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8912824029 : Int), 639999999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨20, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1270
namespace L1271
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨21, by decide⟩
  hi := CT755Cell6.leafHi ⟨21, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8912824029 : Int), 639999999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨21, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1271
namespace L1273
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨23, by decide⟩
  hi := CT755Cell6.leafHi ⟨23, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8912824029 : Int), 639999999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨23, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1273
namespace L1275
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨25, by decide⟩
  hi := CT755Cell6.leafHi ⟨25, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(3149917 : Int), 319999⟩, ⟨(9510557343 : Int), 639999999⟩, ⟨(3149917 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 63999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 63999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨25, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1275
namespace L1276
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨26, by decide⟩
  hi := CT755Cell6.leafHi ⟨26, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(3149917 : Int), 319999⟩, ⟨(4605845343 : Int), 319999999⟩, ⟨(3149917 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 63999⟩, ⟨(298866657 : Int), 319999999⟩, ⟨(50137 : Int), 63999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨26, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1276
namespace L1277
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨27, by decide⟩
  hi := CT755Cell6.leafHi ⟨27, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8912824029 : Int), 639999999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨27, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1277
namespace L1278
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨28, by decide⟩
  hi := CT755Cell6.leafHi ⟨28, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8912824029 : Int), 639999999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨28, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1278
namespace L1280
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨30, by decide⟩
  hi := CT755Cell6.leafHi ⟨30, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8912824029 : Int), 639999999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨30, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1280
namespace L1282
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨32, by decide⟩
  hi := CT755Cell6.leafHi ⟨32, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8912824029 : Int), 639999999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨32, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1282
namespace L1283
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨33, by decide⟩
  hi := CT755Cell6.leafHi ⟨33, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8912824029 : Int), 639999999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨33, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1283
namespace L1285
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨35, by decide⟩
  hi := CT755Cell6.leafHi ⟨35, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8912824029 : Int), 639999999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨35, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1285
namespace L1287
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨37, by decide⟩
  hi := CT755Cell6.leafHi ⟨37, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8912824029 : Int), 639999999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨37, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1287
namespace L1288
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨38, by decide⟩
  hi := CT755Cell6.leafHi ⟨38, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8912824029 : Int), 639999999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨38, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1288
namespace L1290
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨40, by decide⟩
  hi := CT755Cell6.leafHi ⟨40, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8912824029 : Int), 639999999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨40, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1290
namespace L1292
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨42, by decide⟩
  hi := CT755Cell6.leafHi ⟨42, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8912824029 : Int), 639999999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨42, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1292
namespace L1293
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨43, by decide⟩
  hi := CT755Cell6.leafHi ⟨43, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8912824029 : Int), 639999999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨43, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1293
namespace L1295
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨45, by decide⟩
  hi := CT755Cell6.leafHi ⟨45, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8912824029 : Int), 639999999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨45, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1295
namespace L1297
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨47, by decide⟩
  hi := CT755Cell6.leafHi ⟨47, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(3149917 : Int), 319999⟩, ⟨(9510557343 : Int), 639999999⟩, ⟨(3149917 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 63999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 63999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨47, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1297
namespace L1298
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨48, by decide⟩
  hi := CT755Cell6.leafHi ⟨48, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(3149917 : Int), 319999⟩, ⟨(4605845343 : Int), 319999999⟩, ⟨(3651287 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 63999⟩, ⟨(298866657 : Int), 319999999⟩, ⟨(50137 : Int), 63999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨48, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1298
namespace L1299
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨49, by decide⟩
  hi := CT755Cell6.leafHi ⟨49, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(3149917 : Int), 319999⟩, ⟨(4605845343 : Int), 319999999⟩, ⟨(3651287 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 63999⟩, ⟨(298866657 : Int), 319999999⟩, ⟨(50137 : Int), 63999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨49, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1299
namespace L1300
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨50, by decide⟩
  hi := CT755Cell6.leafHi ⟨50, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(3149917 : Int), 319999⟩, ⟨(4605845343 : Int), 319999999⟩, ⟨(3651287 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 63999⟩, ⟨(298866657 : Int), 319999999⟩, ⟨(50137 : Int), 63999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨50, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1300
namespace L1301
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨51, by decide⟩
  hi := CT755Cell6.leafHi ⟨51, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(3149917 : Int), 319999⟩, ⟨(4605845343 : Int), 319999999⟩, ⟨(3651287 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 63999⟩, ⟨(298866657 : Int), 319999999⟩, ⟨(50137 : Int), 63999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨51, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L1301
end

end P2Lc135B2
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
