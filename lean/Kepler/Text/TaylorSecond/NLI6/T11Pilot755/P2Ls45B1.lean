/-
P2Ls45B1 — lane `t11-222-srccompact-w1` (2026-12-07).

Branch `s45` leaf batch 1: 150 leaves (global indices 1505–4218), cells [7, 8, 10, 14, 18, 20, 21, 22, 23, 24].
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Templates
import Kepler.Text.TaylorCert.PackedToNLI6LeafKitK
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT7
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT8
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT10
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT14
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT18
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT20
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT21
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT22
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT23
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT24

namespace Kepler.Text.TaylorSecond.NLI6.T11Pilot755
namespace P2Ls45B1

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

namespace L1505
def p : Ps45 where
  lo := CT755Cell7.leafLo ⟨88, by decide⟩
  hi := CT755Cell7.leafHi ⟨88, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(3651287 : Int), 319999⟩, ⟨(4104475343 : Int), 319999999⟩, ⟨(122336679 : Int), 12799999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 63999⟩, ⟨(202503343 : Int), 319999999⟩, ⟨(6367399 : Int), 12799999⟩]
  sq := ![(⟨⟨(386441155103 : Int), 124999999999⟩, ⟨(123661169633 : Int), 39999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(317096296001 : Int), 99999999999⟩⟩), (⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨88, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L1505
namespace L1506
def p : Ps45 where
  lo := CT755Cell7.leafLo ⟨89, by decide⟩
  hi := CT755Cell7.leafHi ⟨89, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(52755111 : Int), 5119999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(6367399 : Int), 25599999⟩]
  sq := ![(⟨⟨(100310711711 : Int), 31249999999⟩, ⟨(3209942774753 : Int), 999999999999⟩⟩, ⟨⟨(3170962960009 : Int), 999999999999⟩, ⟨(649690977023 : Int), 199999999999⟩⟩), (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨89, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L1506
namespace L1514
def p : Ps45 where
  lo := CT755Cell7.leafLo ⟨97, by decide⟩
  hi := CT755Cell7.leafHi ⟨97, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(52755111 : Int), 5119999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(6367399 : Int), 25599999⟩]
  sq := ![(⟨⟨(100310711711 : Int), 31249999999⟩, ⟨(3209942774753 : Int), 999999999999⟩⟩, ⟨⟨(3170962960009 : Int), 999999999999⟩, ⟨(649690977023 : Int), 199999999999⟩⟩), (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨97, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L1514
namespace L1523
def p : Ps45 where
  lo := CT755Cell7.leafLo ⟨106, by decide⟩
  hi := CT755Cell7.leafHi ⟨106, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(4104475343 : Int), 319999999⟩, ⟨(135071477 : Int), 12799999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 319999999⟩, ⟨(6367399 : Int), 12799999⟩]
  sq := ![(⟨⟨(1624227442557 : Int), 499999999999⟩, ⟨(649690977023 : Int), 199999999999⟩⟩, ⟨⟨(3170962960009 : Int), 999999999999⟩, ⟨(664828163889 : Int), 199999999999⟩⟩), (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨106, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L1523
namespace L1524
def p : Ps45 where
  lo := CT755Cell7.leafLo ⟨107, by decide⟩
  hi := CT755Cell7.leafHi ⟨107, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(3651287 : Int), 319999⟩, ⟨(4104475343 : Int), 319999999⟩, ⟨(122336679 : Int), 12799999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 63999⟩, ⟨(202503343 : Int), 319999999⟩, ⟨(6367399 : Int), 12799999⟩]
  sq := ![(⟨⟨(386441155103 : Int), 124999999999⟩, ⟨(123661169633 : Int), 39999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(317096296001 : Int), 99999999999⟩⟩), (⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨107, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L1524
namespace L1538
def p : Ps45 where
  lo := CT755Cell7.leafLo ⟨121, by decide⟩
  hi := CT755Cell7.leafHi ⟨121, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(4104475343 : Int), 319999999⟩, ⟨(135071477 : Int), 12799999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 319999999⟩, ⟨(6367399 : Int), 12799999⟩]
  sq := ![(⟨⟨(1624227442557 : Int), 499999999999⟩, ⟨(649690977023 : Int), 199999999999⟩⟩, ⟨⟨(3170962960009 : Int), 999999999999⟩, ⟨(664828163889 : Int), 199999999999⟩⟩), (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨121, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L1538
namespace L1539
def p : Ps45 where
  lo := CT755Cell7.leafLo ⟨122, by decide⟩
  hi := CT755Cell7.leafHi ⟨122, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(3651287 : Int), 319999⟩, ⟨(4104475343 : Int), 319999999⟩, ⟨(122336679 : Int), 12799999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 63999⟩, ⟨(202503343 : Int), 319999999⟩, ⟨(6367399 : Int), 12799999⟩]
  sq := ![(⟨⟨(386441155103 : Int), 124999999999⟩, ⟨(123661169633 : Int), 39999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(317096296001 : Int), 99999999999⟩⟩), (⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨122, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L1539
namespace L1549
def p : Ps45 where
  lo := CT755Cell7.leafLo ⟨132, by decide⟩
  hi := CT755Cell7.leafHi ⟨132, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(4104475343 : Int), 319999999⟩, ⟨(135071477 : Int), 12799999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 319999999⟩, ⟨(6367399 : Int), 12799999⟩]
  sq := ![(⟨⟨(1624227442557 : Int), 499999999999⟩, ⟨(649690977023 : Int), 199999999999⟩⟩, ⟨⟨(3170962960009 : Int), 999999999999⟩, ⟨(664828163889 : Int), 199999999999⟩⟩), (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨132, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L1549
namespace L1605
def p : Ps45 where
  lo := CT755Cell8.leafLo ⟨55, by decide⟩
  hi := CT755Cell8.leafHi ⟨55, by decide⟩
  cq := ![⟨(108254311 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(145098877 : Int), 12799999⟩]
  wq := ![⟨(8254311 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(13151856919 : Int), 3906249999⟩, ⟨(673375074253 : Int), 199999999999⟩⟩, ⟨⟨(831035204861 : Int), 249999999999⟩, ⟨(1704537132461 : Int), 499999999999⟩⟩), (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨55, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L1605
namespace L1612
def p : Ps45 where
  lo := CT755Cell8.leafLo ⟨62, by decide⟩
  hi := CT755Cell8.leafHi ⟨62, by decide⟩
  cq := ![⟨(124762933 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(145098877 : Int), 12799999⟩]
  wq := ![⟨(8254311 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(13151856919 : Int), 3906249999⟩, ⟨(673375074253 : Int), 199999999999⟩⟩, ⟨⟨(831035204861 : Int), 249999999999⟩, ⟨(1704537132461 : Int), 499999999999⟩⟩), (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨62, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L1612
namespace L1616
def p : Ps45 where
  lo := CT755Cell8.leafLo ⟨66, by decide⟩
  hi := CT755Cell8.leafHi ⟨66, by decide⟩
  cq := ![⟨(124762933 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(145098877 : Int), 12799999⟩]
  wq := ![⟨(8254311 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(13151856919 : Int), 3906249999⟩, ⟨(673375074253 : Int), 199999999999⟩⟩, ⟨⟨(831035204861 : Int), 249999999999⟩, ⟨(1704537132461 : Int), 499999999999⟩⟩), (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨66, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L1616
namespace L1620
def p : Ps45 where
  lo := CT755Cell8.leafLo ⟨70, by decide⟩
  hi := CT755Cell8.leafHi ⟨70, by decide⟩
  cq := ![⟨(124762933 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(145098877 : Int), 12799999⟩]
  wq := ![⟨(8254311 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(13151856919 : Int), 3906249999⟩, ⟨(673375074253 : Int), 199999999999⟩⟩, ⟨⟨(831035204861 : Int), 249999999999⟩, ⟨(1704537132461 : Int), 499999999999⟩⟩), (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨70, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L1620
namespace L1630
def p : Ps45 where
  lo := CT755Cell8.leafLo ⟨80, by decide⟩
  hi := CT755Cell8.leafHi ⟨80, by decide⟩
  cq := ![⟨(124762933 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(145098877 : Int), 12799999⟩]
  wq := ![⟨(8254311 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(13151856919 : Int), 3906249999⟩, ⟨(673375074253 : Int), 199999999999⟩⟩, ⟨⟨(831035204861 : Int), 249999999999⟩, ⟨(1704537132461 : Int), 499999999999⟩⟩), (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨80, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L1630
namespace L1798
def p : Ps45 where
  lo := CT755Cell10.leafLo ⟨56, by decide⟩
  hi := CT755Cell10.leafHi ⟨56, by decide⟩
  cq := ![⟨(139452933 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(145098877 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(13151856919 : Int), 3906249999⟩, ⟨(673375074253 : Int), 199999999999⟩⟩, ⟨⟨(831035204861 : Int), 249999999999⟩, ⟨(1704537132461 : Int), 499999999999⟩⟩), (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨56, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L1798
namespace L1801
def p : Ps45 where
  lo := CT755Cell10.leafLo ⟨59, by decide⟩
  hi := CT755Cell10.leafHi ⟨59, by decide⟩
  cq := ![⟨(152324311 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(145098877 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(13151856919 : Int), 3906249999⟩, ⟨(673375074253 : Int), 199999999999⟩⟩, ⟨⟨(831035204861 : Int), 249999999999⟩, ⟨(1704537132461 : Int), 499999999999⟩⟩), (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨59, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L1801
namespace L1813
def p : Ps45 where
  lo := CT755Cell10.leafLo ⟨71, by decide⟩
  hi := CT755Cell10.leafHi ⟨71, by decide⟩
  cq := ![⟨(152324311 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(145098877 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(13151856919 : Int), 3906249999⟩, ⟨(673375074253 : Int), 199999999999⟩⟩, ⟨⟨(831035204861 : Int), 249999999999⟩, ⟨(1704537132461 : Int), 499999999999⟩⟩), (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨71, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L1813
namespace L1820
def p : Ps45 where
  lo := CT755Cell10.leafLo ⟨78, by decide⟩
  hi := CT755Cell10.leafHi ⟨78, by decide⟩
  cq := ![⟨(139452933 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(145098877 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(13151856919 : Int), 3906249999⟩, ⟨(673375074253 : Int), 199999999999⟩⟩, ⟨⟨(831035204861 : Int), 249999999999⟩, ⟨(1704537132461 : Int), 499999999999⟩⟩), (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨78, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L1820
namespace L1831
def p : Ps45 where
  lo := CT755Cell10.leafLo ⟨89, by decide⟩
  hi := CT755Cell10.leafHi ⟨89, by decide⟩
  cq := ![⟨(152324311 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(145098877 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(13151856919 : Int), 3906249999⟩, ⟨(673375074253 : Int), 199999999999⟩⟩, ⟨⟨(831035204861 : Int), 249999999999⟩, ⟨(1704537132461 : Int), 499999999999⟩⟩), (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨89, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L1831
namespace L1871
def p : Ps45 where
  lo := CT755Cell10.leafLo ⟨129, by decide⟩
  hi := CT755Cell10.leafHi ⟨129, by decide⟩
  cq := ![⟨(139452933 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(145098877 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(13151856919 : Int), 3906249999⟩, ⟨(673375074253 : Int), 199999999999⟩⟩, ⟨⟨(831035204861 : Int), 249999999999⟩, ⟨(1704537132461 : Int), 499999999999⟩⟩), (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨129, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L1871
namespace L1890
def p : Ps45 where
  lo := CT755Cell10.leafLo ⟨148, by decide⟩
  hi := CT755Cell10.leafHi ⟨148, by decide⟩
  cq := ![⟨(139452933 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(145098877 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(13151856919 : Int), 3906249999⟩, ⟨(673375074253 : Int), 199999999999⟩⟩, ⟨⟨(831035204861 : Int), 249999999999⟩, ⟨(1704537132461 : Int), 499999999999⟩⟩), (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨148, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L1890
namespace L2375
def p : Ps45 where
  lo := CT755Cell14.leafLo ⟨31, by decide⟩
  hi := CT755Cell14.leafHi ⟨31, by decide⟩
  cq := ![⟨(63824759 : Int), 12499999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(11847613 : Int), 1279999⟩]
  wq := ![⟨(4608253 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(1521179448343 : Int), 499999999999⟩, ⟨(3042358896687 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩), (⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨31, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L2375
namespace L2378
def p : Ps45 where
  lo := CT755Cell14.leafLo ⟨34, by decide⟩
  hi := CT755Cell14.leafHi ⟨34, by decide⟩
  cq := ![⟨(63824759 : Int), 12499999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(4608253 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(19214857647 : Int), 6249999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩), (⟨⟨(3229711069701 : Int), 999999999999⟩, ⟨(1614855534851 : Int), 499999999999⟩⟩, ⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨34, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L2378
namespace L2381
def p : Ps45 where
  lo := CT755Cell14.leafLo ⟨37, by decide⟩
  hi := CT755Cell14.leafHi ⟨37, by decide⟩
  cq := ![⟨(63824759 : Int), 12499999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(4608253 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(19214857647 : Int), 6249999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩), (⟨⟨(3229711069701 : Int), 999999999999⟩, ⟨(1614855534851 : Int), 499999999999⟩⟩, ⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨37, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L2381
namespace L2438
def p : Ps45 where
  lo := CT755Cell14.leafLo ⟨94, by decide⟩
  hi := CT755Cell14.leafHi ⟨94, by decide⟩
  cq := ![⟨(54608253 : Int), 12499999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(11847613 : Int), 1279999⟩]
  wq := ![⟨(4608253 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(1521179448343 : Int), 499999999999⟩, ⟨(3042358896687 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩), (⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨94, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L2438
namespace L2440
def p : Ps45 where
  lo := CT755Cell14.leafLo ⟨96, by decide⟩
  hi := CT755Cell14.leafHi ⟨96, by decide⟩
  cq := ![⟨(54608253 : Int), 12499999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(4608253 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(19214857647 : Int), 6249999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩), (⟨⟨(3229711069701 : Int), 999999999999⟩, ⟨(1614855534851 : Int), 499999999999⟩⟩, ⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨96, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L2440
namespace L2445
def p : Ps45 where
  lo := CT755Cell14.leafLo ⟨101, by decide⟩
  hi := CT755Cell14.leafHi ⟨101, by decide⟩
  cq := ![⟨(63824759 : Int), 12499999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(4608253 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(19214857647 : Int), 6249999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩), (⟨⟨(3229711069701 : Int), 999999999999⟩, ⟨(1614855534851 : Int), 499999999999⟩⟩, ⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨101, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L2445
namespace L3285
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨0, by decide⟩
  hi := CT755Cell18.leafHi ⟨0, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(19214857647 : Int), 6249999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩), (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨0, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3285
namespace L3286
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨1, by decide⟩
  hi := CT755Cell18.leafHi ⟨1, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩), (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨1, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3286
namespace L3291
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨6, by decide⟩
  hi := CT755Cell18.leafHi ⟨6, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩), (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨6, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3291
namespace L3292
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨7, by decide⟩
  hi := CT755Cell18.leafHi ⟨7, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩), (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨7, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3292
namespace L3296
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨11, by decide⟩
  hi := CT755Cell18.leafHi ⟨11, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩), (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨11, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3296
namespace L3301
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨16, by decide⟩
  hi := CT755Cell18.leafHi ⟨16, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩), (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨16, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3301
namespace L3302
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨17, by decide⟩
  hi := CT755Cell18.leafHi ⟨17, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩), (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨17, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3302
namespace L3306
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨21, by decide⟩
  hi := CT755Cell18.leafHi ⟨21, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩), (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨21, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3306
namespace L3307
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨22, by decide⟩
  hi := CT755Cell18.leafHi ⟨22, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩), (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨22, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3307
namespace L3309
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨24, by decide⟩
  hi := CT755Cell18.leafHi ⟨24, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩), (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨24, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3309
namespace L3312
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨27, by decide⟩
  hi := CT755Cell18.leafHi ⟨27, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩), (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨27, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3312
namespace L3313
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨28, by decide⟩
  hi := CT755Cell18.leafHi ⟨28, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩), (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨28, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3313
namespace L3317
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨32, by decide⟩
  hi := CT755Cell18.leafHi ⟨32, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩), (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨32, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3317
namespace L3322
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨37, by decide⟩
  hi := CT755Cell18.leafHi ⟨37, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩), (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨37, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3322
namespace L3323
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨38, by decide⟩
  hi := CT755Cell18.leafHi ⟨38, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩), (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨38, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3323
namespace L3325
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨40, by decide⟩
  hi := CT755Cell18.leafHi ⟨40, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩), (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨40, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3325
namespace L3328
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨43, by decide⟩
  hi := CT755Cell18.leafHi ⟨43, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩), (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨43, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3328
namespace L3329
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨44, by decide⟩
  hi := CT755Cell18.leafHi ⟨44, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩), (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨44, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3329
namespace L3331
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨46, by decide⟩
  hi := CT755Cell18.leafHi ⟨46, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩), (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨46, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3331
namespace L3334
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨49, by decide⟩
  hi := CT755Cell18.leafHi ⟨49, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩), (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨49, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3334
namespace L3336
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨51, by decide⟩
  hi := CT755Cell18.leafHi ⟨51, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(19214857647 : Int), 6249999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩), (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨51, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3336
namespace L3338
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨53, by decide⟩
  hi := CT755Cell18.leafHi ⟨53, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩), (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨53, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3338
namespace L3343
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨58, by decide⟩
  hi := CT755Cell18.leafHi ⟨58, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩), (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨58, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3343
namespace L3345
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨60, by decide⟩
  hi := CT755Cell18.leafHi ⟨60, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩), (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨60, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3345
namespace L3349
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨64, by decide⟩
  hi := CT755Cell18.leafHi ⟨64, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩), (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨64, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3349
namespace L3350
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨65, by decide⟩
  hi := CT755Cell18.leafHi ⟨65, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩), (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨65, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3350
namespace L3355
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨70, by decide⟩
  hi := CT755Cell18.leafHi ⟨70, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩), (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨70, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3355
namespace L3356
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨71, by decide⟩
  hi := CT755Cell18.leafHi ⟨71, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩), (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨71, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3356
namespace L3359
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨74, by decide⟩
  hi := CT755Cell18.leafHi ⟨74, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩), (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨74, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3359
namespace L3362
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨77, by decide⟩
  hi := CT755Cell18.leafHi ⟨77, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩), (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨77, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3362
namespace L3363
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨78, by decide⟩
  hi := CT755Cell18.leafHi ⟨78, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩), (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨78, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3363
namespace L3367
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨82, by decide⟩
  hi := CT755Cell18.leafHi ⟨82, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩), (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨82, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3367
namespace L3370
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨85, by decide⟩
  hi := CT755Cell18.leafHi ⟨85, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩), (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨85, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3370
namespace L3371
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨86, by decide⟩
  hi := CT755Cell18.leafHi ⟨86, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(3651287 : Int), 319999⟩, ⟨(3149917 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 63999⟩]
  sq := ![(⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩), (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨86, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3371
namespace L3372
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨87, by decide⟩
  hi := CT755Cell18.leafHi ⟨87, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(19214857647 : Int), 6249999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩), (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨87, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3372
namespace L3373
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨88, by decide⟩
  hi := CT755Cell18.leafHi ⟨88, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩), (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨88, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3373
namespace L3376
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨91, by decide⟩
  hi := CT755Cell18.leafHi ⟨91, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩), (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨91, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3376
namespace L3379
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨94, by decide⟩
  hi := CT755Cell18.leafHi ⟨94, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩), (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨94, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3379
namespace L3381
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨96, by decide⟩
  hi := CT755Cell18.leafHi ⟨96, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩), (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨96, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3381
namespace L3383
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨98, by decide⟩
  hi := CT755Cell18.leafHi ⟨98, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩), (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨98, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3383
namespace L3386
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨101, by decide⟩
  hi := CT755Cell18.leafHi ⟨101, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩), (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨101, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3386
namespace L3390
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨105, by decide⟩
  hi := CT755Cell18.leafHi ⟨105, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(19214857647 : Int), 6249999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩), (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨105, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3390
namespace L3391
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨106, by decide⟩
  hi := CT755Cell18.leafHi ⟨106, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩), (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨106, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3391
namespace L3394
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨109, by decide⟩
  hi := CT755Cell18.leafHi ⟨109, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩), (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨109, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3394
namespace L3397
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨112, by decide⟩
  hi := CT755Cell18.leafHi ⟨112, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩), (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨112, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3397
namespace L3399
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨114, by decide⟩
  hi := CT755Cell18.leafHi ⟨114, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩), (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨114, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3399
namespace L3401
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨116, by decide⟩
  hi := CT755Cell18.leafHi ⟨116, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩), (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨116, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3401
namespace L3404
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨119, by decide⟩
  hi := CT755Cell18.leafHi ⟨119, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩), (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨119, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3404
namespace L3408
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨123, by decide⟩
  hi := CT755Cell18.leafHi ⟨123, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩), (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨123, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3408
namespace L3412
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨127, by decide⟩
  hi := CT755Cell18.leafHi ⟨127, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(3651287 : Int), 319999⟩, ⟨(3149917 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 63999⟩]
  sq := ![(⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩), (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨127, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3412
namespace L3413
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨128, by decide⟩
  hi := CT755Cell18.leafHi ⟨128, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(19214857647 : Int), 6249999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩), (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨128, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3413
namespace L3414
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨129, by decide⟩
  hi := CT755Cell18.leafHi ⟨129, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩), (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨129, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3414
namespace L3418
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨133, by decide⟩
  hi := CT755Cell18.leafHi ⟨133, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩), (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨133, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3418
namespace L3420
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨135, by decide⟩
  hi := CT755Cell18.leafHi ⟨135, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩), (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨135, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3420
namespace L3423
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨138, by decide⟩
  hi := CT755Cell18.leafHi ⟨138, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩), (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨138, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3423
namespace L3426
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨141, by decide⟩
  hi := CT755Cell18.leafHi ⟨141, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩), (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨141, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3426
namespace L3430
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨145, by decide⟩
  hi := CT755Cell18.leafHi ⟨145, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(19214857647 : Int), 6249999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩), (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨145, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3430
namespace L3434
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨149, by decide⟩
  hi := CT755Cell18.leafHi ⟨149, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩), (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨149, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3434
namespace L3437
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨152, by decide⟩
  hi := CT755Cell18.leafHi ⟨152, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩), (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨152, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3437
namespace L3440
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨155, by decide⟩
  hi := CT755Cell18.leafHi ⟨155, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩), (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨155, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3440
namespace L3443
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨158, by decide⟩
  hi := CT755Cell18.leafHi ⟨158, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩), (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨158, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3443
namespace L3445
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨160, by decide⟩
  hi := CT755Cell18.leafHi ⟨160, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(3651287 : Int), 319999⟩, ⟨(3149917 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 63999⟩]
  sq := ![(⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩), (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨160, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3445
namespace L3446
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨161, by decide⟩
  hi := CT755Cell18.leafHi ⟨161, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(19214857647 : Int), 6249999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩), (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨161, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3446
namespace L3452
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨167, by decide⟩
  hi := CT755Cell18.leafHi ⟨167, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(19214857647 : Int), 6249999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩), (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨167, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3452
namespace L3459
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨174, by decide⟩
  hi := CT755Cell18.leafHi ⟨174, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(3651287 : Int), 319999⟩, ⟨(3149917 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 63999⟩]
  sq := ![(⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩), (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨174, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3459
namespace L3460
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨175, by decide⟩
  hi := CT755Cell18.leafHi ⟨175, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(19214857647 : Int), 6249999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩), (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨175, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3460
namespace L3461
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨176, by decide⟩
  hi := CT755Cell18.leafHi ⟨176, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩), (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨176, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3461
namespace L3464
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨179, by decide⟩
  hi := CT755Cell18.leafHi ⟨179, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩), (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨179, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3464
namespace L3467
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨182, by decide⟩
  hi := CT755Cell18.leafHi ⟨182, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩), (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨182, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3467
namespace L3469
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨184, by decide⟩
  hi := CT755Cell18.leafHi ⟨184, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩), (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨184, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3469
namespace L3471
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨186, by decide⟩
  hi := CT755Cell18.leafHi ⟨186, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩), (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨186, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3471
namespace L3474
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨189, by decide⟩
  hi := CT755Cell18.leafHi ⟨189, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩), (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨189, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3474
namespace L3478
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨193, by decide⟩
  hi := CT755Cell18.leafHi ⟨193, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(19214857647 : Int), 6249999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩), (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨193, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3478
namespace L3479
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨194, by decide⟩
  hi := CT755Cell18.leafHi ⟨194, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩), (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨194, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3479
namespace L3482
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨197, by decide⟩
  hi := CT755Cell18.leafHi ⟨197, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩), (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨197, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3482
namespace L3485
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨200, by decide⟩
  hi := CT755Cell18.leafHi ⟨200, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩), (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨200, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3485
namespace L3488
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨203, by decide⟩
  hi := CT755Cell18.leafHi ⟨203, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩), (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨203, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3488
namespace L3491
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨206, by decide⟩
  hi := CT755Cell18.leafHi ⟨206, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩), (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨206, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3491
namespace L3494
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨209, by decide⟩
  hi := CT755Cell18.leafHi ⟨209, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩), (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨209, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3494
namespace L3496
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨211, by decide⟩
  hi := CT755Cell18.leafHi ⟨211, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩), (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨211, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3496
namespace L3500
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨215, by decide⟩
  hi := CT755Cell18.leafHi ⟨215, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(3651287 : Int), 319999⟩, ⟨(3149917 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 63999⟩]
  sq := ![(⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩), (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨215, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3500
namespace L3501
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨216, by decide⟩
  hi := CT755Cell18.leafHi ⟨216, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(19214857647 : Int), 6249999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩), (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨216, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3501
namespace L3507
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨222, by decide⟩
  hi := CT755Cell18.leafHi ⟨222, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(19214857647 : Int), 6249999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩), (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨222, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3507
namespace L3513
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨228, by decide⟩
  hi := CT755Cell18.leafHi ⟨228, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(3651287 : Int), 319999⟩, ⟨(3149917 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 63999⟩]
  sq := ![(⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩), (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨228, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3513
namespace L3514
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨229, by decide⟩
  hi := CT755Cell18.leafHi ⟨229, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(19214857647 : Int), 6249999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩), (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨229, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3514
namespace L3523
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨238, by decide⟩
  hi := CT755Cell18.leafHi ⟨238, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(19214857647 : Int), 6249999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩), (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨238, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3523
namespace L3532
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨247, by decide⟩
  hi := CT755Cell18.leafHi ⟨247, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(3651287 : Int), 319999⟩, ⟨(3149917 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 63999⟩]
  sq := ![(⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩), (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨247, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3532
namespace L3533
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨248, by decide⟩
  hi := CT755Cell18.leafHi ⟨248, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(19214857647 : Int), 6249999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩), (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨248, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3533
namespace L3538
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨253, by decide⟩
  hi := CT755Cell18.leafHi ⟨253, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(19214857647 : Int), 6249999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩), (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨253, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3538
namespace L3543
def p : Ps45 where
  lo := CT755Cell18.leafLo ⟨258, by decide⟩
  hi := CT755Cell18.leafHi ⟨258, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(3651287 : Int), 319999⟩, ⟨(3149917 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 63999⟩]
  sq := ![(⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩), (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨258, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3543
namespace L3609
def p : Ps45 where
  lo := CT755Cell20.leafLo ⟨34, by decide⟩
  hi := CT755Cell20.leafHi ⟨34, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell20.leafB ⟨34, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3609
namespace L3629
def p : Ps45 where
  lo := CT755Cell20.leafLo ⟨54, by decide⟩
  hi := CT755Cell20.leafHi ⟨54, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell20.leafB ⟨54, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3629
namespace L3683
def p : Ps45 where
  lo := CT755Cell21.leafLo ⟨31, by decide⟩
  hi := CT755Cell21.leafHi ⟨31, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell21.leafB ⟨31, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3683
namespace L3702
def p : Ps45 where
  lo := CT755Cell21.leafLo ⟨50, by decide⟩
  hi := CT755Cell21.leafHi ⟨50, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell21.leafB ⟨50, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3702
namespace L3897
def p : Ps45 where
  lo := CT755Cell22.leafLo ⟨174, by decide⟩
  hi := CT755Cell22.leafHi ⟨174, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩), (⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨174, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3897
namespace L3899
def p : Ps45 where
  lo := CT755Cell22.leafLo ⟨176, by decide⟩
  hi := CT755Cell22.leafHi ⟨176, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩), (⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨176, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3899
namespace L3902
def p : Ps45 where
  lo := CT755Cell22.leafLo ⟨179, by decide⟩
  hi := CT755Cell22.leafHi ⟨179, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨179, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3902
namespace L3903
def p : Ps45 where
  lo := CT755Cell22.leafLo ⟨180, by decide⟩
  hi := CT755Cell22.leafHi ⟨180, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩), (⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨180, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3903
namespace L3905
def p : Ps45 where
  lo := CT755Cell22.leafLo ⟨182, by decide⟩
  hi := CT755Cell22.leafHi ⟨182, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩), (⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨182, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3905
namespace L3908
def p : Ps45 where
  lo := CT755Cell22.leafLo ⟨185, by decide⟩
  hi := CT755Cell22.leafHi ⟨185, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨185, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3908
namespace L3912
def p : Ps45 where
  lo := CT755Cell22.leafLo ⟨189, by decide⟩
  hi := CT755Cell22.leafHi ⟨189, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨189, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3912
namespace L3914
def p : Ps45 where
  lo := CT755Cell22.leafLo ⟨191, by decide⟩
  hi := CT755Cell22.leafHi ⟨191, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨191, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3914
namespace L3939
def p : Ps45 where
  lo := CT755Cell22.leafLo ⟨216, by decide⟩
  hi := CT755Cell22.leafHi ⟨216, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩), (⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨216, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3939
namespace L3942
def p : Ps45 where
  lo := CT755Cell22.leafLo ⟨219, by decide⟩
  hi := CT755Cell22.leafHi ⟨219, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩), (⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨219, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3942
namespace L3945
def p : Ps45 where
  lo := CT755Cell22.leafLo ⟨222, by decide⟩
  hi := CT755Cell22.leafHi ⟨222, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨222, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3945
namespace L3946
def p : Ps45 where
  lo := CT755Cell22.leafLo ⟨223, by decide⟩
  hi := CT755Cell22.leafHi ⟨223, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩), (⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨223, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3946
namespace L3949
def p : Ps45 where
  lo := CT755Cell22.leafLo ⟨226, by decide⟩
  hi := CT755Cell22.leafHi ⟨226, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩), (⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨226, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3949
namespace L3952
def p : Ps45 where
  lo := CT755Cell22.leafLo ⟨229, by decide⟩
  hi := CT755Cell22.leafHi ⟨229, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨229, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3952
namespace L3954
def p : Ps45 where
  lo := CT755Cell22.leafLo ⟨231, by decide⟩
  hi := CT755Cell22.leafHi ⟨231, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨231, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3954
namespace L3958
def p : Ps45 where
  lo := CT755Cell22.leafLo ⟨235, by decide⟩
  hi := CT755Cell22.leafHi ⟨235, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨235, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3958
namespace L3961
def p : Ps45 where
  lo := CT755Cell22.leafLo ⟨238, by decide⟩
  hi := CT755Cell22.leafHi ⟨238, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨238, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L3961
namespace L4055
def p : Ps45 where
  lo := CT755Cell23.leafLo ⟨50, by decide⟩
  hi := CT755Cell23.leafHi ⟨50, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell23.leafB ⟨50, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L4055
namespace L4192
def p : Ps45 where
  lo := CT755Cell24.leafLo ⟨116, by decide⟩
  hi := CT755Cell24.leafHi ⟨116, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩), (⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨116, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L4192
namespace L4196
def p : Ps45 where
  lo := CT755Cell24.leafLo ⟨120, by decide⟩
  hi := CT755Cell24.leafHi ⟨120, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨120, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L4196
namespace L4197
def p : Ps45 where
  lo := CT755Cell24.leafLo ⟨121, by decide⟩
  hi := CT755Cell24.leafHi ⟨121, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩), (⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨121, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L4197
namespace L4199
def p : Ps45 where
  lo := CT755Cell24.leafLo ⟨123, by decide⟩
  hi := CT755Cell24.leafHi ⟨123, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩), (⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨123, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L4199
namespace L4202
def p : Ps45 where
  lo := CT755Cell24.leafLo ⟨126, by decide⟩
  hi := CT755Cell24.leafHi ⟨126, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨126, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L4202
namespace L4203
def p : Ps45 where
  lo := CT755Cell24.leafLo ⟨127, by decide⟩
  hi := CT755Cell24.leafHi ⟨127, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩), (⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨127, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L4203
namespace L4207
def p : Ps45 where
  lo := CT755Cell24.leafLo ⟨131, by decide⟩
  hi := CT755Cell24.leafHi ⟨131, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨131, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L4207
namespace L4209
def p : Ps45 where
  lo := CT755Cell24.leafLo ⟨133, by decide⟩
  hi := CT755Cell24.leafHi ⟨133, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨133, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L4209
namespace L4210
def p : Ps45 where
  lo := CT755Cell24.leafLo ⟨134, by decide⟩
  hi := CT755Cell24.leafHi ⟨134, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩), (⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨134, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L4210
namespace L4212
def p : Ps45 where
  lo := CT755Cell24.leafLo ⟨136, by decide⟩
  hi := CT755Cell24.leafHi ⟨136, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩), (⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨136, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L4212
namespace L4215
def p : Ps45 where
  lo := CT755Cell24.leafLo ⟨139, by decide⟩
  hi := CT755Cell24.leafHi ⟨139, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨139, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L4215
namespace L4218
def p : Ps45 where
  lo := CT755Cell24.leafLo ⟨142, by decide⟩
  hi := CT755Cell24.leafHi ⟨142, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs45 p) = true := checkNLI6_of_packed755K (certs45 p) (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).lo i) ((certs45 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs45 p).cq i) ((certs45 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).cq i) ((certs45 p).lo i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs45 p).hi i) ((certs45 p).cq i)) ((certs45 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs45 p) := mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 := shapes45 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨142, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L4218
end

end P2Ls45B1
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
