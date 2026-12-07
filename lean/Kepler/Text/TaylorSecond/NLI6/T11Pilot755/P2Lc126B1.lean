/-
P2Lc126B1 — lane `t11-222-srccompact-w1` (2026-12-07).

Branch `c126` leaf batch 1: 100 leaves (global indices 771–1631), cells [3, 4, 5, 7, 8].
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Templates
import Kepler.Text.TaylorCert.PackedToNLI6LeafKitK
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT3
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT4
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT5
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT7
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT8

namespace Kepler.Text.TaylorSecond.NLI6.T11Pilot755
namespace P2Lc126B1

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

namespace L771
def p : Pc126 where
  lo := CT755Cell3.leafLo ⟨135, by decide⟩
  hi := CT755Cell3.leafHi ⟨135, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8555999 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨135, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L771
namespace L779
def p : Pc126 where
  lo := CT755Cell3.leafLo ⟨143, by decide⟩
  hi := CT755Cell3.leafHi ⟨143, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8555999 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨143, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L779
namespace L780
def p : Pc126 where
  lo := CT755Cell3.leafLo ⟨144, by decide⟩
  hi := CT755Cell3.leafHi ⟨144, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8555999 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨144, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L780
namespace L786
def p : Pc126 where
  lo := CT755Cell3.leafLo ⟨150, by decide⟩
  hi := CT755Cell3.leafHi ⟨150, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8555999 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨150, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L786
namespace L787
def p : Pc126 where
  lo := CT755Cell3.leafLo ⟨151, by decide⟩
  hi := CT755Cell3.leafHi ⟨151, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8555999 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨151, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L787
namespace L794
def p : Pc126 where
  lo := CT755Cell3.leafLo ⟨158, by decide⟩
  hi := CT755Cell3.leafHi ⟨158, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8555999 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨158, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L794
namespace L795
def p : Pc126 where
  lo := CT755Cell3.leafLo ⟨159, by decide⟩
  hi := CT755Cell3.leafHi ⟨159, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8555999 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨159, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L795
namespace L801
def p : Pc126 where
  lo := CT755Cell3.leafLo ⟨165, by decide⟩
  hi := CT755Cell3.leafHi ⟨165, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8555999 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨165, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L801
namespace L802
def p : Pc126 where
  lo := CT755Cell3.leafLo ⟨166, by decide⟩
  hi := CT755Cell3.leafHi ⟨166, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8555999 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨166, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L802
namespace L804
def p : Pc126 where
  lo := CT755Cell3.leafLo ⟨168, by decide⟩
  hi := CT755Cell3.leafHi ⟨168, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨168, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L804
namespace L809
def p : Pc126 where
  lo := CT755Cell3.leafLo ⟨173, by decide⟩
  hi := CT755Cell3.leafHi ⟨173, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(532017471 : Int), 39999999⟩, ⟨(16359943 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(11581647 : Int), 39999999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨173, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L809
namespace L811
def p : Pc126 where
  lo := CT755Cell3.leafLo ⟨175, by decide⟩
  hi := CT755Cell3.leafHi ⟨175, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(532017471 : Int), 39999999⟩, ⟨(16359943 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(11581647 : Int), 39999999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨175, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L811
namespace L818
def p : Pc126 where
  lo := CT755Cell3.leafLo ⟨182, by decide⟩
  hi := CT755Cell3.leafHi ⟨182, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8555999 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨182, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L818
namespace L819
def p : Pc126 where
  lo := CT755Cell3.leafLo ⟨183, by decide⟩
  hi := CT755Cell3.leafHi ⟨183, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8555999 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨183, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L819
namespace L820
def p : Pc126 where
  lo := CT755Cell3.leafLo ⟨184, by decide⟩
  hi := CT755Cell3.leafHi ⟨184, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨184, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L820
namespace L825
def p : Pc126 where
  lo := CT755Cell3.leafLo ⟨189, by decide⟩
  hi := CT755Cell3.leafHi ⟨189, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(532017471 : Int), 39999999⟩, ⟨(16359943 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(11581647 : Int), 39999999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨189, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L825
namespace L826
def p : Pc126 where
  lo := CT755Cell3.leafLo ⟨190, by decide⟩
  hi := CT755Cell3.leafHi ⟨190, by decide⟩
  cq := ![⟨(59097 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(532017471 : Int), 39999999⟩, ⟨(15858573 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(11581647 : Int), 39999999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨190, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L826
namespace L828
def p : Pc126 where
  lo := CT755Cell3.leafLo ⟨192, by decide⟩
  hi := CT755Cell3.leafHi ⟨192, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(532017471 : Int), 39999999⟩, ⟨(16359943 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(11581647 : Int), 39999999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨192, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L828
namespace L835
def p : Pc126 where
  lo := CT755Cell3.leafLo ⟨199, by decide⟩
  hi := CT755Cell3.leafHi ⟨199, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8555999 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨199, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L835
namespace L836
def p : Pc126 where
  lo := CT755Cell3.leafLo ⟨200, by decide⟩
  hi := CT755Cell3.leafHi ⟨200, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8555999 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨200, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L836
namespace L867
def p : Pc126 where
  lo := CT755Cell3.leafLo ⟨231, by decide⟩
  hi := CT755Cell3.leafHi ⟨231, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(14407 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8555999 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨231, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L867
namespace L882
def p : Pc126 where
  lo := CT755Cell3.leafLo ⟨246, by decide⟩
  hi := CT755Cell3.leafHi ⟨246, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(14407 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8555999 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨246, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L882
namespace L891
def p : Pc126 where
  lo := CT755Cell3.leafLo ⟨255, by decide⟩
  hi := CT755Cell3.leafHi ⟨255, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(6469 : Int), 1249⟩, ⟨(6469 : Int), 1249⟩, ⟨(3651287 : Int), 319999⟩, ⟨(141690603 : Int), 9999999⟩, ⟨(4654027 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 1249⟩, ⟨(1469 : Int), 1249⟩, ⟨(50137 : Int), 63999⟩, ⟨(11581647 : Int), 9999999⟩, ⟨(50137 : Int), 63999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨255, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L891
namespace L892
def p : Pc126 where
  lo := CT755Cell3.leafLo ⟨256, by decide⟩
  hi := CT755Cell3.leafHi ⟨256, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(6469 : Int), 1249⟩, ⟨(3651287 : Int), 319999⟩, ⟨(141690603 : Int), 9999999⟩, ⟨(4654027 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 1249⟩, ⟨(50137 : Int), 63999⟩, ⟨(11581647 : Int), 9999999⟩, ⟨(50137 : Int), 63999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨256, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L892
namespace L893
def p : Pc126 where
  lo := CT755Cell3.leafLo ⟨257, by decide⟩
  hi := CT755Cell3.leafHi ⟨257, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(9057369 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨257, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L893
namespace L895
def p : Pc126 where
  lo := CT755Cell3.leafLo ⟨259, by decide⟩
  hi := CT755Cell3.leafHi ⟨259, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(9057369 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨259, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L895
namespace L898
def p : Pc126 where
  lo := CT755Cell3.leafLo ⟨262, by decide⟩
  hi := CT755Cell3.leafHi ⟨262, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(9057369 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨262, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L898
namespace L900
def p : Pc126 where
  lo := CT755Cell3.leafLo ⟨264, by decide⟩
  hi := CT755Cell3.leafHi ⟨264, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(9057369 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨264, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L900
namespace L903
def p : Pc126 where
  lo := CT755Cell4.leafLo ⟨0, by decide⟩
  hi := CT755Cell4.leafHi ⟨0, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(6469 : Int), 1249⟩, ⟨(3149917 : Int), 319999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(8522958717 : Int), 639999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 1249⟩, ⟨(50137 : Int), 63999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(428821761 : Int), 639999999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨0, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L903
namespace L904
def p : Pc126 where
  lo := CT755Cell4.leafLo ⟨1, by decide⟩
  hi := CT755Cell4.leafHi ⟨1, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(16617095673 : Int), 1279999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(428821761 : Int), 1279999999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨1, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L904
namespace L907
def p : Pc126 where
  lo := CT755Cell4.leafLo ⟨4, by decide⟩
  hi := CT755Cell4.leafHi ⟨4, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(16617095673 : Int), 1279999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(428821761 : Int), 1279999999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨4, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L907
namespace L910
def p : Pc126 where
  lo := CT755Cell4.leafLo ⟨7, by decide⟩
  hi := CT755Cell4.leafHi ⟨7, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(16617095673 : Int), 1279999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(428821761 : Int), 1279999999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨7, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L910
namespace L911
def p : Pc126 where
  lo := CT755Cell4.leafLo ⟨8, by decide⟩
  hi := CT755Cell4.leafHi ⟨8, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14407 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(16617095673 : Int), 1279999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(428821761 : Int), 1279999999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨8, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L911
namespace L915
def p : Pc126 where
  lo := CT755Cell4.leafLo ⟨12, by decide⟩
  hi := CT755Cell4.leafHi ⟨12, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(16617095673 : Int), 1279999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(428821761 : Int), 1279999999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨12, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L915
namespace L916
def p : Pc126 where
  lo := CT755Cell4.leafLo ⟨13, by decide⟩
  hi := CT755Cell4.leafHi ⟨13, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14407 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(16617095673 : Int), 1279999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(428821761 : Int), 1279999999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨13, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L916
namespace L920
def p : Pc126 where
  lo := CT755Cell4.leafLo ⟨17, by decide⟩
  hi := CT755Cell4.leafHi ⟨17, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(16617095673 : Int), 1279999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(428821761 : Int), 1279999999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨17, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L920
namespace L921
def p : Pc126 where
  lo := CT755Cell4.leafLo ⟨18, by decide⟩
  hi := CT755Cell4.leafHi ⟨18, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(16617095673 : Int), 1279999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(428821761 : Int), 1279999999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨18, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L921
namespace L926
def p : Pc126 where
  lo := CT755Cell4.leafLo ⟨23, by decide⟩
  hi := CT755Cell4.leafHi ⟨23, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(16617095673 : Int), 1279999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(428821761 : Int), 1279999999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨23, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L926
namespace L927
def p : Pc126 where
  lo := CT755Cell4.leafLo ⟨24, by decide⟩
  hi := CT755Cell4.leafHi ⟨24, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(16617095673 : Int), 1279999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(428821761 : Int), 1279999999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨24, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L927
namespace L932
def p : Pc126 where
  lo := CT755Cell4.leafLo ⟨29, by decide⟩
  hi := CT755Cell4.leafHi ⟨29, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(16617095673 : Int), 1279999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(428821761 : Int), 1279999999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨29, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L932
namespace L933
def p : Pc126 where
  lo := CT755Cell4.leafLo ⟨30, by decide⟩
  hi := CT755Cell4.leafHi ⟨30, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(16617095673 : Int), 1279999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(428821761 : Int), 1279999999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨30, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L933
namespace L937
def p : Pc126 where
  lo := CT755Cell4.leafLo ⟨34, by decide⟩
  hi := CT755Cell4.leafHi ⟨34, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(16617095673 : Int), 1279999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(428821761 : Int), 1279999999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨34, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L937
namespace L938
def p : Pc126 where
  lo := CT755Cell4.leafLo ⟨35, by decide⟩
  hi := CT755Cell4.leafHi ⟨35, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(16617095673 : Int), 1279999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(428821761 : Int), 1279999999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨35, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L938
namespace L974
def p : Pc126 where
  lo := CT755Cell4.leafLo ⟨71, by decide⟩
  hi := CT755Cell4.leafHi ⟨71, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(6469 : Int), 1249⟩, ⟨(3651287 : Int), 319999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(8522958717 : Int), 639999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 1249⟩, ⟨(50137 : Int), 63999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(428821761 : Int), 639999999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨71, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L974
namespace L975
def p : Pc126 where
  lo := CT755Cell4.leafLo ⟨72, by decide⟩
  hi := CT755Cell4.leafHi ⟨72, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(16617095673 : Int), 1279999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(428821761 : Int), 1279999999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨72, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L975
namespace L978
def p : Pc126 where
  lo := CT755Cell4.leafLo ⟨75, by decide⟩
  hi := CT755Cell4.leafHi ⟨75, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(16617095673 : Int), 1279999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(428821761 : Int), 1279999999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨75, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L978
namespace L981
def p : Pc126 where
  lo := CT755Cell4.leafLo ⟨78, by decide⟩
  hi := CT755Cell4.leafHi ⟨78, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(16617095673 : Int), 1279999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(428821761 : Int), 1279999999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨78, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L981
namespace L982
def p : Pc126 where
  lo := CT755Cell4.leafLo ⟨79, by decide⟩
  hi := CT755Cell4.leafHi ⟨79, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14407 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(16617095673 : Int), 1279999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(428821761 : Int), 1279999999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨79, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L982
namespace L986
def p : Pc126 where
  lo := CT755Cell4.leafLo ⟨83, by decide⟩
  hi := CT755Cell4.leafHi ⟨83, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(16617095673 : Int), 1279999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(428821761 : Int), 1279999999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨83, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L986
namespace L987
def p : Pc126 where
  lo := CT755Cell4.leafLo ⟨84, by decide⟩
  hi := CT755Cell4.leafHi ⟨84, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14407 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(16617095673 : Int), 1279999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(428821761 : Int), 1279999999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨84, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L987
namespace L991
def p : Pc126 where
  lo := CT755Cell4.leafLo ⟨88, by decide⟩
  hi := CT755Cell4.leafHi ⟨88, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(16617095673 : Int), 1279999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(428821761 : Int), 1279999999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨88, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L991
namespace L992
def p : Pc126 where
  lo := CT755Cell4.leafLo ⟨89, by decide⟩
  hi := CT755Cell4.leafHi ⟨89, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(16617095673 : Int), 1279999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(428821761 : Int), 1279999999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨89, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L992
namespace L999
def p : Pc126 where
  lo := CT755Cell4.leafLo ⟨96, by decide⟩
  hi := CT755Cell4.leafHi ⟨96, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(16617095673 : Int), 1279999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(428821761 : Int), 1279999999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨96, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L999
namespace L1000
def p : Pc126 where
  lo := CT755Cell4.leafLo ⟨97, by decide⟩
  hi := CT755Cell4.leafHi ⟨97, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(16617095673 : Int), 1279999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(428821761 : Int), 1279999999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨97, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L1000
namespace L1005
def p : Pc126 where
  lo := CT755Cell4.leafLo ⟨102, by decide⟩
  hi := CT755Cell4.leafHi ⟨102, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(512263493 : Int), 39999999⟩, ⟨(33663013107 : Int), 2559999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(8172331 : Int), 39999999⟩, ⟨(428821761 : Int), 2559999999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨102, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L1005
namespace L1007
def p : Pc126 where
  lo := CT755Cell4.leafLo ⟨104, by decide⟩
  hi := CT755Cell4.leafHi ⟨104, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(512263493 : Int), 39999999⟩, ⟨(33663013107 : Int), 2559999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(8172331 : Int), 39999999⟩, ⟨(428821761 : Int), 2559999999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨104, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L1007
namespace L1009
def p : Pc126 where
  lo := CT755Cell4.leafLo ⟨106, by decide⟩
  hi := CT755Cell4.leafHi ⟨106, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(16617095673 : Int), 1279999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(428821761 : Int), 1279999999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨106, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L1009
namespace L1010
def p : Pc126 where
  lo := CT755Cell4.leafLo ⟨107, by decide⟩
  hi := CT755Cell4.leafHi ⟨107, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(16617095673 : Int), 1279999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(428821761 : Int), 1279999999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨107, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L1010
namespace L1014
def p : Pc126 where
  lo := CT755Cell4.leafLo ⟨111, by decide⟩
  hi := CT755Cell4.leafHi ⟨111, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(16617095673 : Int), 1279999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(428821761 : Int), 1279999999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨111, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L1014
namespace L1015
def p : Pc126 where
  lo := CT755Cell4.leafLo ⟨112, by decide⟩
  hi := CT755Cell4.leafHi ⟨112, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(16617095673 : Int), 1279999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(428821761 : Int), 1279999999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨112, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L1015
namespace L1054
def p : Pc126 where
  lo := CT755Cell5.leafLo ⟨0, by decide⟩
  hi := CT755Cell5.leafHi ⟨0, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(6469 : Int), 1249⟩, ⟨(3149917 : Int), 319999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(3974520239 : Int), 319999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 1249⟩, ⟨(50137 : Int), 63999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(72548239 : Int), 319999999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨0, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L1054
namespace L1059
def p : Pc126 where
  lo := CT755Cell5.leafLo ⟨5, by decide⟩
  hi := CT755Cell5.leafHi ⟨5, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14407 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(3974520239 : Int), 319999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(72548239 : Int), 319999999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨5, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L1059
namespace L1066
def p : Pc126 where
  lo := CT755Cell5.leafLo ⟨12, by decide⟩
  hi := CT755Cell5.leafHi ⟨12, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14407 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(3974520239 : Int), 319999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(72548239 : Int), 319999999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨12, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L1066
namespace L1073
def p : Pc126 where
  lo := CT755Cell5.leafLo ⟨19, by decide⟩
  hi := CT755Cell5.leafHi ⟨19, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(3974520239 : Int), 319999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(72548239 : Int), 319999999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨19, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L1073
namespace L1077
def p : Pc126 where
  lo := CT755Cell5.leafLo ⟨23, by decide⟩
  hi := CT755Cell5.leafHi ⟨23, by decide⟩
  cq := ![⟨(59097 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(495918831 : Int), 39999999⟩, ⟨(3974520239 : Int), 319999999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(8172331 : Int), 39999999⟩, ⟨(72548239 : Int), 319999999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨23, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L1077
namespace L1079
def p : Pc126 where
  lo := CT755Cell5.leafLo ⟨25, by decide⟩
  hi := CT755Cell5.leafHi ⟨25, by decide⟩
  cq := ![⟨(59097 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(495918831 : Int), 39999999⟩, ⟨(3974520239 : Int), 319999999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(8172331 : Int), 39999999⟩, ⟨(72548239 : Int), 319999999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨25, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L1079
namespace L1087
def p : Pc126 where
  lo := CT755Cell5.leafLo ⟨33, by decide⟩
  hi := CT755Cell5.leafHi ⟨33, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(3974520239 : Int), 319999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(72548239 : Int), 319999999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨33, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L1087
namespace L1091
def p : Pc126 where
  lo := CT755Cell5.leafLo ⟨37, by decide⟩
  hi := CT755Cell5.leafHi ⟨37, by decide⟩
  cq := ![⟨(59097 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(495918831 : Int), 39999999⟩, ⟨(3974520239 : Int), 319999999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(8172331 : Int), 39999999⟩, ⟨(72548239 : Int), 319999999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨37, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L1091
namespace L1093
def p : Pc126 where
  lo := CT755Cell5.leafLo ⟨39, by decide⟩
  hi := CT755Cell5.leafHi ⟨39, by decide⟩
  cq := ![⟨(59097 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(495918831 : Int), 39999999⟩, ⟨(3974520239 : Int), 319999999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(8172331 : Int), 39999999⟩, ⟨(72548239 : Int), 319999999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨39, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L1093
namespace L1104
def p : Pc126 where
  lo := CT755Cell5.leafLo ⟨50, by decide⟩
  hi := CT755Cell5.leafHi ⟨50, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(3974520239 : Int), 319999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(72548239 : Int), 319999999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨50, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L1104
namespace L1110
def p : Pc126 where
  lo := CT755Cell5.leafLo ⟨56, by decide⟩
  hi := CT755Cell5.leafHi ⟨56, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(3974520239 : Int), 319999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(72548239 : Int), 319999999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨56, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L1110
namespace L1140
def p : Pc126 where
  lo := CT755Cell5.leafLo ⟨86, by decide⟩
  hi := CT755Cell5.leafHi ⟨86, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(6469 : Int), 1249⟩, ⟨(3651287 : Int), 319999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(3974520239 : Int), 319999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 1249⟩, ⟨(50137 : Int), 63999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(72548239 : Int), 319999999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨86, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L1140
namespace L1145
def p : Pc126 where
  lo := CT755Cell5.leafLo ⟨91, by decide⟩
  hi := CT755Cell5.leafHi ⟨91, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14407 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(3974520239 : Int), 319999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(72548239 : Int), 319999999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨91, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L1145
namespace L1152
def p : Pc126 where
  lo := CT755Cell5.leafLo ⟨98, by decide⟩
  hi := CT755Cell5.leafHi ⟨98, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14407 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(3974520239 : Int), 319999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(72548239 : Int), 319999999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨98, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L1152
namespace L1160
def p : Pc126 where
  lo := CT755Cell5.leafLo ⟨106, by decide⟩
  hi := CT755Cell5.leafHi ⟨106, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(3974520239 : Int), 319999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(72548239 : Int), 319999999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨106, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L1160
namespace L1166
def p : Pc126 where
  lo := CT755Cell5.leafLo ⟨112, by decide⟩
  hi := CT755Cell5.leafHi ⟨112, by decide⟩
  cq := ![⟨(59097 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(495918831 : Int), 39999999⟩, ⟨(3974520239 : Int), 319999999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(8172331 : Int), 39999999⟩, ⟨(72548239 : Int), 319999999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨112, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L1166
namespace L1171
def p : Pc126 where
  lo := CT755Cell5.leafLo ⟨117, by decide⟩
  hi := CT755Cell5.leafHi ⟨117, by decide⟩
  cq := ![⟨(59097 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(495918831 : Int), 39999999⟩, ⟨(3974520239 : Int), 319999999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(8172331 : Int), 39999999⟩, ⟨(72548239 : Int), 319999999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨117, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L1171
namespace L1173
def p : Pc126 where
  lo := CT755Cell5.leafLo ⟨119, by decide⟩
  hi := CT755Cell5.leafHi ⟨119, by decide⟩
  cq := ![⟨(59097 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(495918831 : Int), 39999999⟩, ⟨(3974520239 : Int), 319999999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(8172331 : Int), 39999999⟩, ⟨(72548239 : Int), 319999999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨119, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L1173
namespace L1175
def p : Pc126 where
  lo := CT755Cell5.leafLo ⟨121, by decide⟩
  hi := CT755Cell5.leafHi ⟨121, by decide⟩
  cq := ![⟨(59097 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(512263493 : Int), 39999999⟩, ⟨(3974520239 : Int), 319999999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(8172331 : Int), 39999999⟩, ⟨(72548239 : Int), 319999999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨121, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L1175
namespace L1177
def p : Pc126 where
  lo := CT755Cell5.leafLo ⟨123, by decide⟩
  hi := CT755Cell5.leafHi ⟨123, by decide⟩
  cq := ![⟨(59097 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(512263493 : Int), 39999999⟩, ⟨(3974520239 : Int), 319999999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(8172331 : Int), 39999999⟩, ⟨(72548239 : Int), 319999999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨123, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L1177
namespace L1184
def p : Pc126 where
  lo := CT755Cell5.leafLo ⟨130, by decide⟩
  hi := CT755Cell5.leafHi ⟨130, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(3974520239 : Int), 319999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(72548239 : Int), 319999999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨130, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L1184
namespace L1192
def p : Pc126 where
  lo := CT755Cell5.leafLo ⟨138, by decide⟩
  hi := CT755Cell5.leafHi ⟨138, by decide⟩
  cq := ![⟨(59097 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(495918831 : Int), 39999999⟩, ⟨(3974520239 : Int), 319999999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(8172331 : Int), 39999999⟩, ⟨(72548239 : Int), 319999999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨138, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L1192
namespace L1195
def p : Pc126 where
  lo := CT755Cell5.leafLo ⟨141, by decide⟩
  hi := CT755Cell5.leafHi ⟨141, by decide⟩
  cq := ![⟨(59097 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(512263493 : Int), 39999999⟩, ⟨(3974520239 : Int), 319999999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(8172331 : Int), 39999999⟩, ⟨(72548239 : Int), 319999999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨141, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L1195
namespace L1205
def p : Pc126 where
  lo := CT755Cell5.leafLo ⟨151, by decide⟩
  hi := CT755Cell5.leafHi ⟨151, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(3974520239 : Int), 319999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(72548239 : Int), 319999999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨151, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L1205
namespace L1212
def p : Pc126 where
  lo := CT755Cell5.leafLo ⟨158, by decide⟩
  hi := CT755Cell5.leafHi ⟨158, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(3974520239 : Int), 319999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(72548239 : Int), 319999999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨158, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L1212
namespace L1425
def p : Pc126 where
  lo := CT755Cell7.leafLo ⟨8, by decide⟩
  hi := CT755Cell7.leafHi ⟨8, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(15810391343 : Int), 1279999999⟩, ⟨(276510353 : Int), 25599999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 1279999999⟩, ⟨(6367399 : Int), 25599999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨8, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L1425
namespace L1428
def p : Pc126 where
  lo := CT755Cell7.leafLo ⟨11, by decide⟩
  hi := CT755Cell7.leafHi ⟨11, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15810391343 : Int), 1279999999⟩, ⟨(276510353 : Int), 25599999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 1279999999⟩, ⟨(6367399 : Int), 25599999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨11, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L1428
namespace L1563
def p : Pc126 where
  lo := CT755Cell8.leafLo ⟨13, by decide⟩
  hi := CT755Cell8.leafHi ⟨13, by decide⟩
  cq := ![⟨(108254311 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(145098877 : Int), 12799999⟩]
  wq := ![⟨(8254311 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨13, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L1563
namespace L1564
def p : Pc126 where
  lo := CT755Cell8.leafLo ⟨14, by decide⟩
  hi := CT755Cell8.leafHi ⟨14, by decide⟩
  cq := ![⟨(108254311 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(152418879 : Int), 12799999⟩]
  wq := ![⟨(8254311 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨14, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L1564
namespace L1570
def p : Pc126 where
  lo := CT755Cell8.leafLo ⟨20, by decide⟩
  hi := CT755Cell8.leafHi ⟨20, by decide⟩
  cq := ![⟨(108254311 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(152418879 : Int), 12799999⟩]
  wq := ![⟨(8254311 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨20, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L1570
namespace L1578
def p : Pc126 where
  lo := CT755Cell8.leafLo ⟨28, by decide⟩
  hi := CT755Cell8.leafHi ⟨28, by decide⟩
  cq := ![⟨(124762933 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(152418879 : Int), 12799999⟩]
  wq := ![⟨(8254311 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨28, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L1578
namespace L1582
def p : Pc126 where
  lo := CT755Cell8.leafLo ⟨32, by decide⟩
  hi := CT755Cell8.leafHi ⟨32, by decide⟩
  cq := ![⟨(124762933 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(152418879 : Int), 12799999⟩]
  wq := ![⟨(8254311 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨32, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L1582
namespace L1595
def p : Pc126 where
  lo := CT755Cell8.leafLo ⟨45, by decide⟩
  hi := CT755Cell8.leafHi ⟨45, by decide⟩
  cq := ![⟨(124762933 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(152418879 : Int), 12799999⟩]
  wq := ![⟨(8254311 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨45, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L1595
namespace L1600
def p : Pc126 where
  lo := CT755Cell8.leafLo ⟨50, by decide⟩
  hi := CT755Cell8.leafHi ⟨50, by decide⟩
  cq := ![⟨(108254311 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(145098877 : Int), 12799999⟩]
  wq := ![⟨(8254311 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨50, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L1600
namespace L1601
def p : Pc126 where
  lo := CT755Cell8.leafLo ⟨51, by decide⟩
  hi := CT755Cell8.leafHi ⟨51, by decide⟩
  cq := ![⟨(108254311 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(152418879 : Int), 12799999⟩]
  wq := ![⟨(8254311 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨51, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L1601
namespace L1606
def p : Pc126 where
  lo := CT755Cell8.leafLo ⟨56, by decide⟩
  hi := CT755Cell8.leafHi ⟨56, by decide⟩
  cq := ![⟨(108254311 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(152418879 : Int), 12799999⟩]
  wq := ![⟨(8254311 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨56, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L1606
namespace L1608
def p : Pc126 where
  lo := CT755Cell8.leafLo ⟨58, by decide⟩
  hi := CT755Cell8.leafHi ⟨58, by decide⟩
  cq := ![⟨(48254311 : Int), 9999999⟩, ⟨(41469 : Int), 9999⟩, ⟨(5469 : Int), 999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15810391343 : Int), 1279999999⟩, ⟨(145098877 : Int), 12799999⟩]
  wq := ![⟨(8254311 : Int), 49999999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 1279999999⟩, ⟨(3660001 : Int), 12799999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨58, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L1608
namespace L1613
def p : Pc126 where
  lo := CT755Cell8.leafLo ⟨63, by decide⟩
  hi := CT755Cell8.leafHi ⟨63, by decide⟩
  cq := ![⟨(124762933 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(152418879 : Int), 12799999⟩]
  wq := ![⟨(8254311 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨63, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L1613
namespace L1617
def p : Pc126 where
  lo := CT755Cell8.leafLo ⟨67, by decide⟩
  hi := CT755Cell8.leafHi ⟨67, by decide⟩
  cq := ![⟨(124762933 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(152418879 : Int), 12799999⟩]
  wq := ![⟨(8254311 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨67, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L1617
namespace L1631
def p : Pc126 where
  lo := CT755Cell8.leafLo ⟨81, by decide⟩
  hi := CT755Cell8.leafHi ⟨81, by decide⟩
  cq := ![⟨(124762933 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(152418879 : Int), 12799999⟩]
  wq := ![⟨(8254311 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc126 p) = true := checkNLI6_of_packed755K (certc126 p) (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).lo i) ((certc126 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc126 p).cq i) ((certc126 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).cq i) ((certc126 p).lo i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc126 p).hi i) ((certc126 p).cq i)) ((certc126 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc126 p) := mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 := shapec126 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨81, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L1631
end

end P2Lc126B1
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
