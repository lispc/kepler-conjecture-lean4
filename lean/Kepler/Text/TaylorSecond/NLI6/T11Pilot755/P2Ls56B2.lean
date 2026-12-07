/-
P2Ls56B2 — lane `t11-222-srccompact-w1` (2026-12-07).

Branch `s56` leaf batch 2: 150 leaves (global indices 2965–4243), cells [16, 17, 20, 21, 22, 23, 24].
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Templates
import Kepler.Text.TaylorCert.PackedToNLI6LeafKitK
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT16
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT17
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT20
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT21
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT22
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT23
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT24

namespace Kepler.Text.TaylorSecond.NLI6.T11Pilot755
namespace P2Ls56B2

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

namespace L2965
def p : Ps56 where
  lo := CT755Cell16.leafLo ⟨260, by decide⟩
  hi := CT755Cell16.leafHi ⟨260, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15737181 : Int), 1249999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(1955343 : Int), 4999999⟩]
  sq := ![(⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(1774101519079 : Int), 499999999999⟩, ⟨(3548203038159 : Int), 999999999999⟩⟩, ⟨⟨(1746330166377 : Int), 499999999999⟩, ⟨(720577918063 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨260, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L2965
namespace L2967
def p : Ps56 where
  lo := CT755Cell16.leafLo ⟨262, by decide⟩
  hi := CT755Cell16.leafHi ⟨262, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15737181 : Int), 1249999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(1955343 : Int), 4999999⟩]
  sq := ![(⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩), (⟨⟨(1774101519079 : Int), 499999999999⟩, ⟨(3548203038159 : Int), 999999999999⟩⟩, ⟨⟨(1746330166377 : Int), 499999999999⟩, ⟨(720577918063 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨262, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L2967
namespace L2968
def p : Ps56 where
  lo := CT755Cell16.leafLo ⟨263, by decide⟩
  hi := CT755Cell16.leafHi ⟨263, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15737181 : Int), 1249999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(1955343 : Int), 4999999⟩]
  sq := ![(⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(1774101519079 : Int), 499999999999⟩, ⟨(3548203038159 : Int), 999999999999⟩⟩, ⟨⟨(1746330166377 : Int), 499999999999⟩, ⟨(720577918063 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨263, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L2968
namespace L2969
def p : Ps56 where
  lo := CT755Cell16.leafLo ⟨264, by decide⟩
  hi := CT755Cell16.leafHi ⟨264, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15737181 : Int), 1249999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(1955343 : Int), 4999999⟩]
  sq := ![(⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩), (⟨⟨(1774101519079 : Int), 499999999999⟩, ⟨(3548203038159 : Int), 999999999999⟩⟩, ⟨⟨(1746330166377 : Int), 499999999999⟩, ⟨(720577918063 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨264, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L2969
namespace L2970
def p : Ps56 where
  lo := CT755Cell16.leafLo ⟨265, by decide⟩
  hi := CT755Cell16.leafHi ⟨265, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15737181 : Int), 1249999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(1955343 : Int), 4999999⟩]
  sq := ![(⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(1774101519079 : Int), 499999999999⟩, ⟨(3548203038159 : Int), 999999999999⟩⟩, ⟨⟨(1746330166377 : Int), 499999999999⟩, ⟨(720577918063 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨265, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L2970
namespace L2971
def p : Ps56 where
  lo := CT755Cell16.leafLo ⟨266, by decide⟩
  hi := CT755Cell16.leafHi ⟨266, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15737181 : Int), 1249999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(1955343 : Int), 4999999⟩]
  sq := ![(⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩), (⟨⟨(1774101519079 : Int), 499999999999⟩, ⟨(3548203038159 : Int), 999999999999⟩⟩, ⟨⟨(1746330166377 : Int), 499999999999⟩, ⟨(720577918063 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨266, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L2971
namespace L2972
def p : Ps56 where
  lo := CT755Cell16.leafLo ⟨267, by decide⟩
  hi := CT755Cell16.leafHi ⟨267, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15737181 : Int), 1249999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(1955343 : Int), 4999999⟩]
  sq := ![(⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(1774101519079 : Int), 499999999999⟩, ⟨(3548203038159 : Int), 999999999999⟩⟩, ⟨⟨(1746330166377 : Int), 499999999999⟩, ⟨(720577918063 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨267, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L2972
namespace L2973
def p : Ps56 where
  lo := CT755Cell16.leafLo ⟨268, by decide⟩
  hi := CT755Cell16.leafHi ⟨268, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15737181 : Int), 1249999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(1955343 : Int), 4999999⟩]
  sq := ![(⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩), (⟨⟨(1774101519079 : Int), 499999999999⟩, ⟨(3548203038159 : Int), 999999999999⟩⟩, ⟨⟨(1746330166377 : Int), 499999999999⟩, ⟨(720577918063 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨268, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L2973
namespace L2974
def p : Ps56 where
  lo := CT755Cell16.leafLo ⟨269, by decide⟩
  hi := CT755Cell16.leafHi ⟨269, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15737181 : Int), 1249999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(1955343 : Int), 4999999⟩]
  sq := ![(⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(1774101519079 : Int), 499999999999⟩, ⟨(3548203038159 : Int), 999999999999⟩⟩, ⟨⟨(1746330166377 : Int), 499999999999⟩, ⟨(720577918063 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨269, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L2974
namespace L2976
def p : Ps56 where
  lo := CT755Cell16.leafLo ⟨271, by decide⟩
  hi := CT755Cell16.leafHi ⟨271, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(6685941 : Int), 499999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(1955343 : Int), 4999999⟩]
  sq := ![(⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(73135168011 : Int), 19999999999⟩, ⟨(3656758400551 : Int), 999999999999⟩⟩, ⟨⟨(1801444795157 : Int), 499999999999⟩, ⟨(1854922545553 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨271, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L2976
namespace L2977
def p : Ps56 where
  lo := CT755Cell16.leafLo ⟨272, by decide⟩
  hi := CT755Cell16.leafHi ⟨272, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(64904067 : Int), 4999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(1955343 : Int), 2499999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(1801444795157 : Int), 499999999999⟩, ⟨(720577918063 : Int), 199999999999⟩⟩, ⟨⟨(1746330166377 : Int), 499999999999⟩, ⟨(1854922545553 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨272, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L2977
namespace L2979
def p : Ps56 where
  lo := CT755Cell16.leafLo ⟨274, by decide⟩
  hi := CT755Cell16.leafHi ⟨274, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15737181 : Int), 1249999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(1955343 : Int), 4999999⟩]
  sq := ![(⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩), (⟨⟨(1774101519079 : Int), 499999999999⟩, ⟨(3548203038159 : Int), 999999999999⟩⟩, ⟨⟨(1746330166377 : Int), 499999999999⟩, ⟨(720577918063 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨274, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L2979
namespace L2980
def p : Ps56 where
  lo := CT755Cell16.leafLo ⟨275, by decide⟩
  hi := CT755Cell16.leafHi ⟨275, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15737181 : Int), 1249999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(1955343 : Int), 4999999⟩]
  sq := ![(⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(1774101519079 : Int), 499999999999⟩, ⟨(3548203038159 : Int), 999999999999⟩⟩, ⟨⟨(1746330166377 : Int), 499999999999⟩, ⟨(720577918063 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨275, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L2980
namespace L2982
def p : Ps56 where
  lo := CT755Cell16.leafLo ⟨277, by decide⟩
  hi := CT755Cell16.leafHi ⟨277, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15737181 : Int), 1249999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(1955343 : Int), 4999999⟩]
  sq := ![(⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩), (⟨⟨(1774101519079 : Int), 499999999999⟩, ⟨(3548203038159 : Int), 999999999999⟩⟩, ⟨⟨(1746330166377 : Int), 499999999999⟩, ⟨(720577918063 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨277, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L2982
namespace L2983
def p : Ps56 where
  lo := CT755Cell16.leafLo ⟨278, by decide⟩
  hi := CT755Cell16.leafHi ⟨278, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15737181 : Int), 1249999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(1955343 : Int), 4999999⟩]
  sq := ![(⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(1774101519079 : Int), 499999999999⟩, ⟨(3548203038159 : Int), 999999999999⟩⟩, ⟨⟨(1746330166377 : Int), 499999999999⟩, ⟨(720577918063 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨278, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L2983
namespace L2984
def p : Ps56 where
  lo := CT755Cell16.leafLo ⟨279, by decide⟩
  hi := CT755Cell16.leafHi ⟨279, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15737181 : Int), 1249999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(1955343 : Int), 4999999⟩]
  sq := ![(⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩), (⟨⟨(1774101519079 : Int), 499999999999⟩, ⟨(3548203038159 : Int), 999999999999⟩⟩, ⟨⟨(1746330166377 : Int), 499999999999⟩, ⟨(720577918063 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨279, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L2984
namespace L2985
def p : Ps56 where
  lo := CT755Cell16.leafLo ⟨280, by decide⟩
  hi := CT755Cell16.leafHi ⟨280, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15737181 : Int), 1249999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(1955343 : Int), 4999999⟩]
  sq := ![(⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(1774101519079 : Int), 499999999999⟩, ⟨(3548203038159 : Int), 999999999999⟩⟩, ⟨⟨(1746330166377 : Int), 499999999999⟩, ⟨(720577918063 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨280, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L2985
namespace L2987
def p : Ps56 where
  lo := CT755Cell16.leafLo ⟨282, by decide⟩
  hi := CT755Cell16.leafHi ⟨282, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15737181 : Int), 1249999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(1955343 : Int), 4999999⟩]
  sq := ![(⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩), (⟨⟨(1774101519079 : Int), 499999999999⟩, ⟨(3548203038159 : Int), 999999999999⟩⟩, ⟨⟨(1746330166377 : Int), 499999999999⟩, ⟨(720577918063 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨282, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L2987
namespace L2988
def p : Ps56 where
  lo := CT755Cell16.leafLo ⟨283, by decide⟩
  hi := CT755Cell16.leafHi ⟨283, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15737181 : Int), 1249999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(1955343 : Int), 4999999⟩]
  sq := ![(⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(1774101519079 : Int), 499999999999⟩, ⟨(3548203038159 : Int), 999999999999⟩⟩, ⟨⟨(1746330166377 : Int), 499999999999⟩, ⟨(720577918063 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨283, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L2988
namespace L2990
def p : Ps56 where
  lo := CT755Cell16.leafLo ⟨285, by decide⟩
  hi := CT755Cell16.leafHi ⟨285, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15737181 : Int), 1249999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(1955343 : Int), 4999999⟩]
  sq := ![(⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩), (⟨⟨(1774101519079 : Int), 499999999999⟩, ⟨(3548203038159 : Int), 999999999999⟩⟩, ⟨⟨(1746330166377 : Int), 499999999999⟩, ⟨(720577918063 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨285, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L2990
namespace L2991
def p : Ps56 where
  lo := CT755Cell16.leafLo ⟨286, by decide⟩
  hi := CT755Cell16.leafHi ⟨286, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15737181 : Int), 1249999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(1955343 : Int), 4999999⟩]
  sq := ![(⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(1774101519079 : Int), 499999999999⟩, ⟨(3548203038159 : Int), 999999999999⟩⟩, ⟨⟨(1746330166377 : Int), 499999999999⟩, ⟨(720577918063 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨286, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L2991
namespace L2995
def p : Ps56 where
  lo := CT755Cell16.leafLo ⟨290, by decide⟩
  hi := CT755Cell16.leafHi ⟨290, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(6685941 : Int), 499999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(1955343 : Int), 4999999⟩]
  sq := ![(⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(73135168011 : Int), 19999999999⟩, ⟨(3656758400551 : Int), 999999999999⟩⟩, ⟨⟨(1801444795157 : Int), 499999999999⟩, ⟨(1854922545553 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨290, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L2995
namespace L2996
def p : Ps56 where
  lo := CT755Cell16.leafLo ⟨291, by decide⟩
  hi := CT755Cell16.leafHi ⟨291, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(64904067 : Int), 4999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(1955343 : Int), 2499999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(1801444795157 : Int), 499999999999⟩, ⟨(720577918063 : Int), 199999999999⟩⟩, ⟨⟨(1746330166377 : Int), 499999999999⟩, ⟨(1854922545553 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨291, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L2996
namespace L3004
def p : Ps56 where
  lo := CT755Cell16.leafLo ⟨299, by decide⟩
  hi := CT755Cell16.leafHi ⟨299, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(6685941 : Int), 499999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(1955343 : Int), 4999999⟩]
  sq := ![(⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(73135168011 : Int), 19999999999⟩, ⟨(3656758400551 : Int), 999999999999⟩⟩, ⟨⟨(1801444795157 : Int), 499999999999⟩, ⟨(1854922545553 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨299, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3004
namespace L3005
def p : Ps56 where
  lo := CT755Cell16.leafLo ⟨300, by decide⟩
  hi := CT755Cell16.leafHi ⟨300, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(64904067 : Int), 4999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(1955343 : Int), 2499999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(1801444795157 : Int), 499999999999⟩, ⟨(720577918063 : Int), 199999999999⟩⟩, ⟨⟨(1746330166377 : Int), 499999999999⟩, ⟨(1854922545553 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨300, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3005
namespace L3011
def p : Ps56 where
  lo := CT755Cell16.leafLo ⟨306, by decide⟩
  hi := CT755Cell16.leafHi ⟨306, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15737181 : Int), 1249999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(1955343 : Int), 4999999⟩]
  sq := ![(⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩), (⟨⟨(1774101519079 : Int), 499999999999⟩, ⟨(3548203038159 : Int), 999999999999⟩⟩, ⟨⟨(1746330166377 : Int), 499999999999⟩, ⟨(720577918063 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨306, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3011
namespace L3012
def p : Ps56 where
  lo := CT755Cell16.leafLo ⟨307, by decide⟩
  hi := CT755Cell16.leafHi ⟨307, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15737181 : Int), 1249999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(1955343 : Int), 4999999⟩]
  sq := ![(⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(1774101519079 : Int), 499999999999⟩, ⟨(3548203038159 : Int), 999999999999⟩⟩, ⟨⟨(1746330166377 : Int), 499999999999⟩, ⟨(720577918063 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨307, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3012
namespace L3016
def p : Ps56 where
  lo := CT755Cell16.leafLo ⟨311, by decide⟩
  hi := CT755Cell16.leafHi ⟨311, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(6685941 : Int), 499999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(1955343 : Int), 4999999⟩]
  sq := ![(⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(73135168011 : Int), 19999999999⟩, ⟨(3656758400551 : Int), 999999999999⟩⟩, ⟨⟨(1801444795157 : Int), 499999999999⟩, ⟨(1854922545553 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨311, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3016
namespace L3017
def p : Ps56 where
  lo := CT755Cell16.leafLo ⟨312, by decide⟩
  hi := CT755Cell16.leafHi ⟨312, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(64904067 : Int), 4999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(1955343 : Int), 2499999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(1801444795157 : Int), 499999999999⟩, ⟨(720577918063 : Int), 199999999999⟩⟩, ⟨⟨(1746330166377 : Int), 499999999999⟩, ⟨(1854922545553 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨312, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3017
namespace L3018
def p : Ps56 where
  lo := CT755Cell16.leafLo ⟨313, by decide⟩
  hi := CT755Cell16.leafHi ⟨313, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15737181 : Int), 1249999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(1955343 : Int), 4999999⟩]
  sq := ![(⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩), (⟨⟨(1774101519079 : Int), 499999999999⟩, ⟨(3548203038159 : Int), 999999999999⟩⟩, ⟨⟨(1746330166377 : Int), 499999999999⟩, ⟨(720577918063 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨313, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3018
namespace L3019
def p : Ps56 where
  lo := CT755Cell16.leafLo ⟨314, by decide⟩
  hi := CT755Cell16.leafHi ⟨314, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15737181 : Int), 1249999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(1955343 : Int), 4999999⟩]
  sq := ![(⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(1774101519079 : Int), 499999999999⟩, ⟨(3548203038159 : Int), 999999999999⟩⟩, ⟨⟨(1746330166377 : Int), 499999999999⟩, ⟨(720577918063 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨314, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3019
namespace L3020
def p : Ps56 where
  lo := CT755Cell16.leafLo ⟨315, by decide⟩
  hi := CT755Cell16.leafHi ⟨315, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15737181 : Int), 1249999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(1955343 : Int), 4999999⟩]
  sq := ![(⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩), (⟨⟨(1774101519079 : Int), 499999999999⟩, ⟨(3548203038159 : Int), 999999999999⟩⟩, ⟨⟨(1746330166377 : Int), 499999999999⟩, ⟨(720577918063 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨315, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3020
namespace L3021
def p : Ps56 where
  lo := CT755Cell16.leafLo ⟨316, by decide⟩
  hi := CT755Cell16.leafHi ⟨316, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15737181 : Int), 1249999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(1955343 : Int), 4999999⟩]
  sq := ![(⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(1774101519079 : Int), 499999999999⟩, ⟨(3548203038159 : Int), 999999999999⟩⟩, ⟨⟨(1746330166377 : Int), 499999999999⟩, ⟨(720577918063 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨316, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3021
namespace L3029
def p : Ps56 where
  lo := CT755Cell16.leafLo ⟨324, by decide⟩
  hi := CT755Cell16.leafHi ⟨324, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(6685941 : Int), 499999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(1955343 : Int), 4999999⟩]
  sq := ![(⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(73135168011 : Int), 19999999999⟩, ⟨(3656758400551 : Int), 999999999999⟩⟩, ⟨⟨(1801444795157 : Int), 499999999999⟩, ⟨(1854922545553 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨324, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3029
namespace L3030
def p : Ps56 where
  lo := CT755Cell16.leafLo ⟨325, by decide⟩
  hi := CT755Cell16.leafHi ⟨325, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(64904067 : Int), 4999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(1955343 : Int), 2499999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(1801444795157 : Int), 499999999999⟩, ⟨(720577918063 : Int), 199999999999⟩⟩, ⟨⟨(1746330166377 : Int), 499999999999⟩, ⟨(1854922545553 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨325, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3030
namespace L3031
def p : Ps56 where
  lo := CT755Cell16.leafLo ⟨326, by decide⟩
  hi := CT755Cell16.leafHi ⟨326, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15737181 : Int), 1249999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(1955343 : Int), 4999999⟩]
  sq := ![(⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩), (⟨⟨(1774101519079 : Int), 499999999999⟩, ⟨(3548203038159 : Int), 999999999999⟩⟩, ⟨⟨(1746330166377 : Int), 499999999999⟩, ⟨(720577918063 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨326, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3031
namespace L3032
def p : Ps56 where
  lo := CT755Cell16.leafLo ⟨327, by decide⟩
  hi := CT755Cell16.leafHi ⟨327, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15737181 : Int), 1249999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(1955343 : Int), 4999999⟩]
  sq := ![(⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(1774101519079 : Int), 499999999999⟩, ⟨(3548203038159 : Int), 999999999999⟩⟩, ⟨⟨(1746330166377 : Int), 499999999999⟩, ⟨(720577918063 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨327, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3032
namespace L3033
def p : Ps56 where
  lo := CT755Cell16.leafLo ⟨328, by decide⟩
  hi := CT755Cell16.leafHi ⟨328, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15737181 : Int), 1249999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(1955343 : Int), 4999999⟩]
  sq := ![(⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩), (⟨⟨(1774101519079 : Int), 499999999999⟩, ⟨(3548203038159 : Int), 999999999999⟩⟩, ⟨⟨(1746330166377 : Int), 499999999999⟩, ⟨(720577918063 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨328, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3033
namespace L3034
def p : Ps56 where
  lo := CT755Cell16.leafLo ⟨329, by decide⟩
  hi := CT755Cell16.leafHi ⟨329, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15737181 : Int), 1249999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(1955343 : Int), 4999999⟩]
  sq := ![(⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(1774101519079 : Int), 499999999999⟩, ⟨(3548203038159 : Int), 999999999999⟩⟩, ⟨⟨(1746330166377 : Int), 499999999999⟩, ⟨(720577918063 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨329, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3034
namespace L3038
def p : Ps56 where
  lo := CT755Cell16.leafLo ⟨333, by decide⟩
  hi := CT755Cell16.leafHi ⟨333, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15737181 : Int), 1249999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(1955343 : Int), 4999999⟩]
  sq := ![(⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩), (⟨⟨(1774101519079 : Int), 499999999999⟩, ⟨(3548203038159 : Int), 999999999999⟩⟩, ⟨⟨(1746330166377 : Int), 499999999999⟩, ⟨(720577918063 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨333, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3038
namespace L3039
def p : Ps56 where
  lo := CT755Cell16.leafLo ⟨334, by decide⟩
  hi := CT755Cell16.leafHi ⟨334, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15737181 : Int), 1249999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(1955343 : Int), 4999999⟩]
  sq := ![(⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(1774101519079 : Int), 499999999999⟩, ⟨(3548203038159 : Int), 999999999999⟩⟩, ⟨⟨(1746330166377 : Int), 499999999999⟩, ⟨(720577918063 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨334, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3039
namespace L3042
def p : Ps56 where
  lo := CT755Cell16.leafLo ⟨337, by decide⟩
  hi := CT755Cell16.leafHi ⟨337, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15737181 : Int), 1249999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(1955343 : Int), 4999999⟩]
  sq := ![(⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩), (⟨⟨(1774101519079 : Int), 499999999999⟩, ⟨(3548203038159 : Int), 999999999999⟩⟩, ⟨⟨(1746330166377 : Int), 499999999999⟩, ⟨(720577918063 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨337, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3042
namespace L3043
def p : Ps56 where
  lo := CT755Cell16.leafLo ⟨338, by decide⟩
  hi := CT755Cell16.leafHi ⟨338, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15737181 : Int), 1249999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(1955343 : Int), 4999999⟩]
  sq := ![(⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(1774101519079 : Int), 499999999999⟩, ⟨(3548203038159 : Int), 999999999999⟩⟩, ⟨⟨(1746330166377 : Int), 499999999999⟩, ⟨(720577918063 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨338, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3043
namespace L3047
def p : Ps56 where
  lo := CT755Cell16.leafLo ⟨342, by decide⟩
  hi := CT755Cell16.leafHi ⟨342, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(6685941 : Int), 499999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(1955343 : Int), 4999999⟩]
  sq := ![(⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(73135168011 : Int), 19999999999⟩, ⟨(3656758400551 : Int), 999999999999⟩⟩, ⟨⟨(1801444795157 : Int), 499999999999⟩, ⟨(1854922545553 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨342, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3047
namespace L3048
def p : Ps56 where
  lo := CT755Cell16.leafLo ⟨343, by decide⟩
  hi := CT755Cell16.leafHi ⟨343, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(64904067 : Int), 4999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(1955343 : Int), 2499999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(1801444795157 : Int), 499999999999⟩, ⟨(720577918063 : Int), 199999999999⟩⟩, ⟨⟨(1746330166377 : Int), 499999999999⟩, ⟨(1854922545553 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨343, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3048
namespace L3054
def p : Ps56 where
  lo := CT755Cell16.leafLo ⟨349, by decide⟩
  hi := CT755Cell16.leafHi ⟨349, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(6685941 : Int), 499999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(1955343 : Int), 4999999⟩]
  sq := ![(⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(73135168011 : Int), 19999999999⟩, ⟨(3656758400551 : Int), 999999999999⟩⟩, ⟨⟨(1801444795157 : Int), 499999999999⟩, ⟨(1854922545553 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨349, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3054
namespace L3055
def p : Ps56 where
  lo := CT755Cell16.leafLo ⟨350, by decide⟩
  hi := CT755Cell16.leafHi ⟨350, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(64904067 : Int), 4999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(1955343 : Int), 2499999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(1801444795157 : Int), 499999999999⟩, ⟨(720577918063 : Int), 199999999999⟩⟩, ⟨⟨(1746330166377 : Int), 499999999999⟩, ⟨(1854922545553 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨350, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3055
namespace L3061
def p : Ps56 where
  lo := CT755Cell16.leafLo ⟨356, by decide⟩
  hi := CT755Cell16.leafHi ⟨356, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(6685941 : Int), 499999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(1955343 : Int), 4999999⟩]
  sq := ![(⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(73135168011 : Int), 19999999999⟩, ⟨(3656758400551 : Int), 999999999999⟩⟩, ⟨⟨(1801444795157 : Int), 499999999999⟩, ⟨(1854922545553 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨356, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3061
namespace L3062
def p : Ps56 where
  lo := CT755Cell16.leafLo ⟨357, by decide⟩
  hi := CT755Cell16.leafHi ⟨357, by decide⟩
  cq := ![⟨(6469 : Int), 1249⟩, ⟨(6469 : Int), 1249⟩, ⟨(6469 : Int), 1249⟩, ⟨(3651287 : Int), 319999⟩, ⟨(3651287 : Int), 319999⟩, ⟨(72725439 : Int), 4999999⟩]
  wq := ![⟨(1469 : Int), 1249⟩, ⟨(1469 : Int), 1249⟩, ⟨(1469 : Int), 1249⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 63999⟩, ⟨(1955343 : Int), 2499999⟩]
  sq := ![(⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(476725284493 : Int), 124999999999⟩, ⟨(762760455189 : Int), 199999999999⟩⟩, ⟨⟨(741969018221 : Int), 199999999999⟩, ⟨(3915000000001 : Int), 999999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨357, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3062
namespace L3063
def p : Ps56 where
  lo := CT755Cell17.leafLo ⟨0, by decide⟩
  hi := CT755Cell17.leafHi ⟨0, by decide⟩
  cq := ![⟨(6469 : Int), 1249⟩, ⟨(6469 : Int), 1249⟩, ⟨(6469 : Int), 1249⟩, ⟨(3149917 : Int), 319999⟩, ⟨(3149917 : Int), 319999⟩, ⟨(243923387 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 1249⟩, ⟨(1469 : Int), 1249⟩, ⟨(1469 : Int), 1249⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 19999999⟩]
  sq := ![(⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩), (⟨⟨(3492301440311 : Int), 999999999999⟩, ⟨(436537680039 : Int), 124999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(698532066551 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell17.leafB ⟨0, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3063
namespace L3065
def p : Ps56 where
  lo := CT755Cell17.leafLo ⟨2, by decide⟩
  hi := CT755Cell17.leafHi ⟨2, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(243923387 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 19999999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(3492301440311 : Int), 999999999999⟩, ⟨(436537680039 : Int), 124999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(698532066551 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell17.leafB ⟨2, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3065
namespace L3069
def p : Ps56 where
  lo := CT755Cell17.leafLo ⟨6, by decide⟩
  hi := CT755Cell17.leafHi ⟨6, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(243923387 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 19999999⟩]
  sq := ![(⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩), (⟨⟨(3492301440311 : Int), 999999999999⟩, ⟨(436537680039 : Int), 124999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(698532066551 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell17.leafB ⟨6, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3069
namespace L3071
def p : Ps56 where
  lo := CT755Cell17.leafLo ⟨8, by decide⟩
  hi := CT755Cell17.leafHi ⟨8, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(243923387 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 19999999⟩]
  sq := ![(⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩), (⟨⟨(3492301440311 : Int), 999999999999⟩, ⟨(436537680039 : Int), 124999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(698532066551 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell17.leafB ⟨8, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3071
namespace L3076
def p : Ps56 where
  lo := CT755Cell17.leafLo ⟨13, by decide⟩
  hi := CT755Cell17.leafHi ⟨13, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(243923387 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 19999999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(3492301440311 : Int), 999999999999⟩, ⟨(436537680039 : Int), 124999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(698532066551 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell17.leafB ⟨13, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3076
namespace L3081
def p : Ps56 where
  lo := CT755Cell17.leafLo ⟨18, by decide⟩
  hi := CT755Cell17.leafHi ⟨18, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(243923387 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 19999999⟩]
  sq := ![(⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩), (⟨⟨(3492301440311 : Int), 999999999999⟩, ⟨(436537680039 : Int), 124999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(698532066551 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell17.leafB ⟨18, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3081
namespace L3083
def p : Ps56 where
  lo := CT755Cell17.leafLo ⟨20, by decide⟩
  hi := CT755Cell17.leafHi ⟨20, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(243923387 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 19999999⟩]
  sq := ![(⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩), (⟨⟨(3492301440311 : Int), 999999999999⟩, ⟨(436537680039 : Int), 124999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(698532066551 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell17.leafB ⟨20, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3083
namespace L3088
def p : Ps56 where
  lo := CT755Cell17.leafLo ⟨25, by decide⟩
  hi := CT755Cell17.leafHi ⟨25, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(243923387 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 19999999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(3492301440311 : Int), 999999999999⟩, ⟨(436537680039 : Int), 124999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(698532066551 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell17.leafB ⟨25, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3088
namespace L3094
def p : Ps56 where
  lo := CT755Cell17.leafLo ⟨31, by decide⟩
  hi := CT755Cell17.leafHi ⟨31, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(243923387 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 19999999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(3492301440311 : Int), 999999999999⟩, ⟨(436537680039 : Int), 124999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(698532066551 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell17.leafB ⟨31, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3094
namespace L3100
def p : Ps56 where
  lo := CT755Cell17.leafLo ⟨37, by decide⟩
  hi := CT755Cell17.leafHi ⟨37, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(243923387 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 19999999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(3492301440311 : Int), 999999999999⟩, ⟨(436537680039 : Int), 124999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(698532066551 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell17.leafB ⟨37, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3100
namespace L3110
def p : Ps56 where
  lo := CT755Cell17.leafLo ⟨47, by decide⟩
  hi := CT755Cell17.leafHi ⟨47, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(243923387 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 19999999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(3492301440311 : Int), 999999999999⟩, ⟨(436537680039 : Int), 124999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(698532066551 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell17.leafB ⟨47, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3110
namespace L3112
def p : Ps56 where
  lo := CT755Cell17.leafLo ⟨49, by decide⟩
  hi := CT755Cell17.leafHi ⟨49, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(243923387 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 19999999⟩]
  sq := ![(⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩), (⟨⟨(3492301440311 : Int), 999999999999⟩, ⟨(436537680039 : Int), 124999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(698532066551 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell17.leafB ⟨49, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3112
namespace L3114
def p : Ps56 where
  lo := CT755Cell17.leafLo ⟨51, by decide⟩
  hi := CT755Cell17.leafHi ⟨51, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(243923387 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 19999999⟩]
  sq := ![(⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩), (⟨⟨(3492301440311 : Int), 999999999999⟩, ⟨(436537680039 : Int), 124999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(698532066551 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell17.leafB ⟨51, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3114
namespace L3118
def p : Ps56 where
  lo := CT755Cell17.leafLo ⟨55, by decide⟩
  hi := CT755Cell17.leafHi ⟨55, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(243923387 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 19999999⟩]
  sq := ![(⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩), (⟨⟨(3492301440311 : Int), 999999999999⟩, ⟨(436537680039 : Int), 124999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(698532066551 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell17.leafB ⟨55, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3118
namespace L3120
def p : Ps56 where
  lo := CT755Cell17.leafLo ⟨57, by decide⟩
  hi := CT755Cell17.leafHi ⟨57, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(243923387 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 19999999⟩]
  sq := ![(⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩), (⟨⟨(3492301440311 : Int), 999999999999⟩, ⟨(436537680039 : Int), 124999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(698532066551 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell17.leafB ⟨57, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3120
namespace L3126
def p : Ps56 where
  lo := CT755Cell17.leafLo ⟨63, by decide⟩
  hi := CT755Cell17.leafHi ⟨63, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(243923387 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 19999999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(3492301440311 : Int), 999999999999⟩, ⟨(436537680039 : Int), 124999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(698532066551 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell17.leafB ⟨63, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3126
namespace L3131
def p : Ps56 where
  lo := CT755Cell17.leafLo ⟨68, by decide⟩
  hi := CT755Cell17.leafHi ⟨68, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(243923387 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 19999999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(3492301440311 : Int), 999999999999⟩, ⟨(436537680039 : Int), 124999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(698532066551 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell17.leafB ⟨68, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3131
namespace L3136
def p : Ps56 where
  lo := CT755Cell17.leafLo ⟨73, by decide⟩
  hi := CT755Cell17.leafHi ⟨73, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(243923387 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 19999999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(3492301440311 : Int), 999999999999⟩, ⟨(436537680039 : Int), 124999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(698532066551 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell17.leafB ⟨73, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3136
namespace L3143
def p : Ps56 where
  lo := CT755Cell17.leafLo ⟨80, by decide⟩
  hi := CT755Cell17.leafHi ⟨80, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(243923387 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 19999999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(3492301440311 : Int), 999999999999⟩, ⟨(436537680039 : Int), 124999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(698532066551 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell17.leafB ⟨80, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3143
namespace L3151
def p : Ps56 where
  lo := CT755Cell17.leafLo ⟨88, by decide⟩
  hi := CT755Cell17.leafHi ⟨88, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(243923387 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 19999999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(3492301440311 : Int), 999999999999⟩, ⟨(436537680039 : Int), 124999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(698532066551 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell17.leafB ⟨88, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3151
namespace L3155
def p : Ps56 where
  lo := CT755Cell17.leafLo ⟨92, by decide⟩
  hi := CT755Cell17.leafHi ⟨92, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(243923387 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 19999999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(3492301440311 : Int), 999999999999⟩, ⟨(436537680039 : Int), 124999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(698532066551 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell17.leafB ⟨92, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3155
namespace L3159
def p : Ps56 where
  lo := CT755Cell17.leafLo ⟨96, by decide⟩
  hi := CT755Cell17.leafHi ⟨96, by decide⟩
  cq := ![⟨(6469 : Int), 1249⟩, ⟨(6469 : Int), 1249⟩, ⟨(6469 : Int), 1249⟩, ⟨(3651287 : Int), 319999⟩, ⟨(3149917 : Int), 319999⟩, ⟨(243923387 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 1249⟩, ⟨(1469 : Int), 1249⟩, ⟨(1469 : Int), 1249⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 19999999⟩]
  sq := ![(⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩), (⟨⟨(3492301440311 : Int), 999999999999⟩, ⟨(436537680039 : Int), 124999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(698532066551 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell17.leafB ⟨96, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3159
namespace L3161
def p : Ps56 where
  lo := CT755Cell17.leafLo ⟨98, by decide⟩
  hi := CT755Cell17.leafHi ⟨98, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(243923387 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 19999999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(3492301440311 : Int), 999999999999⟩, ⟨(436537680039 : Int), 124999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(698532066551 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell17.leafB ⟨98, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3161
namespace L3165
def p : Ps56 where
  lo := CT755Cell17.leafLo ⟨102, by decide⟩
  hi := CT755Cell17.leafHi ⟨102, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(243923387 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 19999999⟩]
  sq := ![(⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩), (⟨⟨(3492301440311 : Int), 999999999999⟩, ⟨(436537680039 : Int), 124999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(698532066551 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell17.leafB ⟨102, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3165
namespace L3167
def p : Ps56 where
  lo := CT755Cell17.leafLo ⟨104, by decide⟩
  hi := CT755Cell17.leafHi ⟨104, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(243923387 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 19999999⟩]
  sq := ![(⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩), (⟨⟨(3492301440311 : Int), 999999999999⟩, ⟨(436537680039 : Int), 124999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(698532066551 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell17.leafB ⟨104, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3167
namespace L3169
def p : Ps56 where
  lo := CT755Cell17.leafLo ⟨106, by decide⟩
  hi := CT755Cell17.leafHi ⟨106, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(243923387 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 19999999⟩]
  sq := ![(⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩), (⟨⟨(3492301440311 : Int), 999999999999⟩, ⟨(436537680039 : Int), 124999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(698532066551 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell17.leafB ⟨106, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3169
namespace L3173
def p : Ps56 where
  lo := CT755Cell17.leafLo ⟨110, by decide⟩
  hi := CT755Cell17.leafHi ⟨110, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(243923387 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 19999999⟩]
  sq := ![(⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩), (⟨⟨(3492301440311 : Int), 999999999999⟩, ⟨(436537680039 : Int), 124999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(698532066551 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell17.leafB ⟨110, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3173
namespace L3176
def p : Ps56 where
  lo := CT755Cell17.leafLo ⟨113, by decide⟩
  hi := CT755Cell17.leafHi ⟨113, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(243923387 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 19999999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(3492301440311 : Int), 999999999999⟩, ⟨(436537680039 : Int), 124999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(698532066551 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell17.leafB ⟨113, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3176
namespace L3179
def p : Ps56 where
  lo := CT755Cell17.leafLo ⟨116, by decide⟩
  hi := CT755Cell17.leafHi ⟨116, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(243923387 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 19999999⟩]
  sq := ![(⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩), (⟨⟨(3492301440311 : Int), 999999999999⟩, ⟨(436537680039 : Int), 124999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(698532066551 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell17.leafB ⟨116, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3179
namespace L3181
def p : Ps56 where
  lo := CT755Cell17.leafLo ⟨118, by decide⟩
  hi := CT755Cell17.leafHi ⟨118, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(243923387 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 19999999⟩]
  sq := ![(⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩), (⟨⟨(3492301440311 : Int), 999999999999⟩, ⟨(436537680039 : Int), 124999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(698532066551 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell17.leafB ⟨118, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3181
namespace L3183
def p : Ps56 where
  lo := CT755Cell17.leafLo ⟨120, by decide⟩
  hi := CT755Cell17.leafHi ⟨120, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(243923387 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 19999999⟩]
  sq := ![(⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩), (⟨⟨(3492301440311 : Int), 999999999999⟩, ⟨(436537680039 : Int), 124999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(698532066551 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell17.leafB ⟨120, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3183
namespace L3185
def p : Ps56 where
  lo := CT755Cell17.leafLo ⟨122, by decide⟩
  hi := CT755Cell17.leafHi ⟨122, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(243923387 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 19999999⟩]
  sq := ![(⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩), (⟨⟨(3492301440311 : Int), 999999999999⟩, ⟨(436537680039 : Int), 124999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(698532066551 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell17.leafB ⟨122, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3185
namespace L3188
def p : Ps56 where
  lo := CT755Cell17.leafLo ⟨125, by decide⟩
  hi := CT755Cell17.leafHi ⟨125, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(243923387 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 19999999⟩]
  sq := ![(⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩), (⟨⟨(3492301440311 : Int), 999999999999⟩, ⟨(436537680039 : Int), 124999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(698532066551 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell17.leafB ⟨125, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3188
namespace L3190
def p : Ps56 where
  lo := CT755Cell17.leafLo ⟨127, by decide⟩
  hi := CT755Cell17.leafHi ⟨127, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(243923387 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 19999999⟩]
  sq := ![(⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩), (⟨⟨(3492301440311 : Int), 999999999999⟩, ⟨(436537680039 : Int), 124999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(698532066551 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell17.leafB ⟨127, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3190
namespace L3192
def p : Ps56 where
  lo := CT755Cell17.leafLo ⟨129, by decide⟩
  hi := CT755Cell17.leafHi ⟨129, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(243923387 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 19999999⟩]
  sq := ![(⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩), (⟨⟨(3492301440311 : Int), 999999999999⟩, ⟨(436537680039 : Int), 124999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(698532066551 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell17.leafB ⟨129, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3192
namespace L3195
def p : Ps56 where
  lo := CT755Cell17.leafLo ⟨132, by decide⟩
  hi := CT755Cell17.leafHi ⟨132, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(243923387 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 19999999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(3492301440311 : Int), 999999999999⟩, ⟨(436537680039 : Int), 124999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(698532066551 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell17.leafB ⟨132, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3195
namespace L3202
def p : Ps56 where
  lo := CT755Cell17.leafLo ⟨139, by decide⟩
  hi := CT755Cell17.leafHi ⟨139, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(243923387 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 19999999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(3492301440311 : Int), 999999999999⟩, ⟨(436537680039 : Int), 124999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(698532066551 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell17.leafB ⟨139, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3202
namespace L3209
def p : Ps56 where
  lo := CT755Cell17.leafLo ⟨146, by decide⟩
  hi := CT755Cell17.leafHi ⟨146, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(243923387 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 19999999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(3492301440311 : Int), 999999999999⟩, ⟨(436537680039 : Int), 124999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(698532066551 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell17.leafB ⟨146, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3209
namespace L3211
def p : Ps56 where
  lo := CT755Cell17.leafLo ⟨148, by decide⟩
  hi := CT755Cell17.leafHi ⟨148, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(243923387 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 19999999⟩]
  sq := ![(⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩), (⟨⟨(3492301440311 : Int), 999999999999⟩, ⟨(436537680039 : Int), 124999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(698532066551 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell17.leafB ⟨148, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3211
namespace L3214
def p : Ps56 where
  lo := CT755Cell17.leafLo ⟨151, by decide⟩
  hi := CT755Cell17.leafHi ⟨151, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(243923387 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 19999999⟩]
  sq := ![(⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩), (⟨⟨(3492301440311 : Int), 999999999999⟩, ⟨(436537680039 : Int), 124999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(698532066551 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell17.leafB ⟨151, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3214
namespace L3218
def p : Ps56 where
  lo := CT755Cell17.leafLo ⟨155, by decide⟩
  hi := CT755Cell17.leafHi ⟨155, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(243923387 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 19999999⟩]
  sq := ![(⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩), (⟨⟨(3492301440311 : Int), 999999999999⟩, ⟨(436537680039 : Int), 124999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(698532066551 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell17.leafB ⟨155, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3218
namespace L3227
def p : Ps56 where
  lo := CT755Cell17.leafLo ⟨164, by decide⟩
  hi := CT755Cell17.leafHi ⟨164, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(243923387 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 19999999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(3492301440311 : Int), 999999999999⟩, ⟨(436537680039 : Int), 124999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(698532066551 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell17.leafB ⟨164, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3227
namespace L3229
def p : Ps56 where
  lo := CT755Cell17.leafLo ⟨166, by decide⟩
  hi := CT755Cell17.leafHi ⟨166, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(243923387 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 19999999⟩]
  sq := ![(⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩), (⟨⟨(3492301440311 : Int), 999999999999⟩, ⟨(436537680039 : Int), 124999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(698532066551 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell17.leafB ⟨166, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3229
namespace L3234
def p : Ps56 where
  lo := CT755Cell17.leafLo ⟨171, by decide⟩
  hi := CT755Cell17.leafHi ⟨171, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(243923387 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 19999999⟩]
  sq := ![(⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩), (⟨⟨(3492301440311 : Int), 999999999999⟩, ⟨(436537680039 : Int), 124999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(698532066551 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell17.leafB ⟨171, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3234
namespace L3237
def p : Ps56 where
  lo := CT755Cell17.leafLo ⟨174, by decide⟩
  hi := CT755Cell17.leafHi ⟨174, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(243923387 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 19999999⟩]
  sq := ![(⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩), (⟨⟨(3492301440311 : Int), 999999999999⟩, ⟨(436537680039 : Int), 124999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(698532066551 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell17.leafB ⟨174, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3237
namespace L3240
def p : Ps56 where
  lo := CT755Cell17.leafLo ⟨177, by decide⟩
  hi := CT755Cell17.leafHi ⟨177, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(243923387 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 19999999⟩]
  sq := ![(⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩), (⟨⟨(3492301440311 : Int), 999999999999⟩, ⟨(436537680039 : Int), 124999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(698532066551 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell17.leafB ⟨177, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3240
namespace L3244
def p : Ps56 where
  lo := CT755Cell17.leafLo ⟨181, by decide⟩
  hi := CT755Cell17.leafHi ⟨181, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(243923387 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 19999999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(3492301440311 : Int), 999999999999⟩, ⟨(436537680039 : Int), 124999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(698532066551 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell17.leafB ⟨181, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3244
namespace L3251
def p : Ps56 where
  lo := CT755Cell17.leafLo ⟨188, by decide⟩
  hi := CT755Cell17.leafHi ⟨188, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(243923387 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 19999999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(3492301440311 : Int), 999999999999⟩, ⟨(436537680039 : Int), 124999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(698532066551 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell17.leafB ⟨188, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3251
namespace L3258
def p : Ps56 where
  lo := CT755Cell17.leafLo ⟨195, by decide⟩
  hi := CT755Cell17.leafHi ⟨195, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(243923387 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 19999999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(3492301440311 : Int), 999999999999⟩, ⟨(436537680039 : Int), 124999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(698532066551 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell17.leafB ⟨195, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3258
namespace L3266
def p : Ps56 where
  lo := CT755Cell17.leafLo ⟨203, by decide⟩
  hi := CT755Cell17.leafHi ⟨203, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(243923387 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 19999999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(3492301440311 : Int), 999999999999⟩, ⟨(436537680039 : Int), 124999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(698532066551 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell17.leafB ⟨203, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3266
namespace L3268
def p : Ps56 where
  lo := CT755Cell17.leafLo ⟨205, by decide⟩
  hi := CT755Cell17.leafHi ⟨205, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(243923387 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 19999999⟩]
  sq := ![(⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩), (⟨⟨(3492301440311 : Int), 999999999999⟩, ⟨(436537680039 : Int), 124999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(698532066551 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell17.leafB ⟨205, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3268
namespace L3277
def p : Ps56 where
  lo := CT755Cell17.leafLo ⟨214, by decide⟩
  hi := CT755Cell17.leafHi ⟨214, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(243923387 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 19999999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(3492301440311 : Int), 999999999999⟩, ⟨(436537680039 : Int), 124999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(698532066551 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell17.leafB ⟨214, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3277
namespace L3281
def p : Ps56 where
  lo := CT755Cell17.leafLo ⟨218, by decide⟩
  hi := CT755Cell17.leafHi ⟨218, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(243923387 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 19999999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(3492301440311 : Int), 999999999999⟩, ⟨(436537680039 : Int), 124999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(698532066551 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell17.leafB ⟨218, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3281
namespace L3618
def p : Ps56 where
  lo := CT755Cell20.leafLo ⟨43, by decide⟩
  hi := CT755Cell20.leafHi ⟨43, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩), (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell20.leafB ⟨43, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3618
namespace L3690
def p : Ps56 where
  lo := CT755Cell21.leafLo ⟨38, by decide⟩
  hi := CT755Cell21.leafHi ⟨38, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩), (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell21.leafB ⟨38, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3690
namespace L3692
def p : Ps56 where
  lo := CT755Cell21.leafLo ⟨40, by decide⟩
  hi := CT755Cell21.leafHi ⟨40, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩), (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell21.leafB ⟨40, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3692
namespace L3694
def p : Ps56 where
  lo := CT755Cell21.leafLo ⟨42, by decide⟩
  hi := CT755Cell21.leafHi ⟨42, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell21.leafB ⟨42, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3694
namespace L3751
def p : Ps56 where
  lo := CT755Cell22.leafLo ⟨28, by decide⟩
  hi := CT755Cell22.leafHi ⟨28, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩), (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨28, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3751
namespace L3755
def p : Ps56 where
  lo := CT755Cell22.leafLo ⟨32, by decide⟩
  hi := CT755Cell22.leafHi ⟨32, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨32, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3755
namespace L3757
def p : Ps56 where
  lo := CT755Cell22.leafLo ⟨34, by decide⟩
  hi := CT755Cell22.leafHi ⟨34, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩), (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨34, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3757
namespace L3759
def p : Ps56 where
  lo := CT755Cell22.leafLo ⟨36, by decide⟩
  hi := CT755Cell22.leafHi ⟨36, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨36, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3759
namespace L3760
def p : Ps56 where
  lo := CT755Cell22.leafLo ⟨37, by decide⟩
  hi := CT755Cell22.leafHi ⟨37, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩), (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨37, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3760
namespace L3763
def p : Ps56 where
  lo := CT755Cell22.leafLo ⟨40, by decide⟩
  hi := CT755Cell22.leafHi ⟨40, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨40, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3763
namespace L3764
def p : Ps56 where
  lo := CT755Cell22.leafLo ⟨41, by decide⟩
  hi := CT755Cell22.leafHi ⟨41, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩), (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨41, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3764
namespace L3766
def p : Ps56 where
  lo := CT755Cell22.leafLo ⟨43, by decide⟩
  hi := CT755Cell22.leafHi ⟨43, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨43, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3766
namespace L3767
def p : Ps56 where
  lo := CT755Cell22.leafLo ⟨44, by decide⟩
  hi := CT755Cell22.leafHi ⟨44, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩), (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨44, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3767
namespace L3770
def p : Ps56 where
  lo := CT755Cell22.leafLo ⟨47, by decide⟩
  hi := CT755Cell22.leafHi ⟨47, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨47, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3770
namespace L3772
def p : Ps56 where
  lo := CT755Cell22.leafLo ⟨49, by decide⟩
  hi := CT755Cell22.leafHi ⟨49, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩), (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨49, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3772
namespace L3775
def p : Ps56 where
  lo := CT755Cell22.leafLo ⟨52, by decide⟩
  hi := CT755Cell22.leafHi ⟨52, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨52, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3775
namespace L3917
def p : Ps56 where
  lo := CT755Cell22.leafLo ⟨194, by decide⟩
  hi := CT755Cell22.leafHi ⟨194, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩), (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨194, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3917
namespace L3920
def p : Ps56 where
  lo := CT755Cell22.leafLo ⟨197, by decide⟩
  hi := CT755Cell22.leafHi ⟨197, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨197, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3920
namespace L3922
def p : Ps56 where
  lo := CT755Cell22.leafLo ⟨199, by decide⟩
  hi := CT755Cell22.leafHi ⟨199, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩), (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨199, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3922
namespace L3925
def p : Ps56 where
  lo := CT755Cell22.leafLo ⟨202, by decide⟩
  hi := CT755Cell22.leafHi ⟨202, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨202, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3925
namespace L3928
def p : Ps56 where
  lo := CT755Cell22.leafLo ⟨205, by decide⟩
  hi := CT755Cell22.leafHi ⟨205, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩), (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨205, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3928
namespace L3931
def p : Ps56 where
  lo := CT755Cell22.leafLo ⟨208, by decide⟩
  hi := CT755Cell22.leafHi ⟨208, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩), (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨208, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3931
namespace L3934
def p : Ps56 where
  lo := CT755Cell22.leafLo ⟨211, by decide⟩
  hi := CT755Cell22.leafHi ⟨211, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩), (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨211, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3934
namespace L4046
def p : Ps56 where
  lo := CT755Cell23.leafLo ⟨41, by decide⟩
  hi := CT755Cell23.leafHi ⟨41, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩), (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell23.leafB ⟨41, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L4046
namespace L4105
def p : Ps56 where
  lo := CT755Cell24.leafLo ⟨29, by decide⟩
  hi := CT755Cell24.leafHi ⟨29, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩), (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨29, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L4105
namespace L4107
def p : Ps56 where
  lo := CT755Cell24.leafLo ⟨31, by decide⟩
  hi := CT755Cell24.leafHi ⟨31, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩), (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨31, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L4107
namespace L4109
def p : Ps56 where
  lo := CT755Cell24.leafLo ⟨33, by decide⟩
  hi := CT755Cell24.leafHi ⟨33, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩), (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨33, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L4109
namespace L4111
def p : Ps56 where
  lo := CT755Cell24.leafLo ⟨35, by decide⟩
  hi := CT755Cell24.leafHi ⟨35, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨35, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L4111
namespace L4112
def p : Ps56 where
  lo := CT755Cell24.leafLo ⟨36, by decide⟩
  hi := CT755Cell24.leafHi ⟨36, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩), (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨36, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L4112
namespace L4115
def p : Ps56 where
  lo := CT755Cell24.leafLo ⟨39, by decide⟩
  hi := CT755Cell24.leafHi ⟨39, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨39, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L4115
namespace L4116
def p : Ps56 where
  lo := CT755Cell24.leafLo ⟨40, by decide⟩
  hi := CT755Cell24.leafHi ⟨40, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩), (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨40, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L4116
namespace L4118
def p : Ps56 where
  lo := CT755Cell24.leafLo ⟨42, by decide⟩
  hi := CT755Cell24.leafHi ⟨42, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩), (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨42, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L4118
namespace L4122
def p : Ps56 where
  lo := CT755Cell24.leafLo ⟨46, by decide⟩
  hi := CT755Cell24.leafHi ⟨46, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩), (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨46, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L4122
namespace L4124
def p : Ps56 where
  lo := CT755Cell24.leafLo ⟨48, by decide⟩
  hi := CT755Cell24.leafHi ⟨48, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨48, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L4124
namespace L4125
def p : Ps56 where
  lo := CT755Cell24.leafLo ⟨49, by decide⟩
  hi := CT755Cell24.leafHi ⟨49, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩), (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨49, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L4125
namespace L4128
def p : Ps56 where
  lo := CT755Cell24.leafLo ⟨52, by decide⟩
  hi := CT755Cell24.leafHi ⟨52, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨52, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L4128
namespace L4220
def p : Ps56 where
  lo := CT755Cell24.leafLo ⟨144, by decide⟩
  hi := CT755Cell24.leafHi ⟨144, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩), (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨144, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L4220
namespace L4222
def p : Ps56 where
  lo := CT755Cell24.leafLo ⟨146, by decide⟩
  hi := CT755Cell24.leafHi ⟨146, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩), (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨146, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L4222
namespace L4224
def p : Ps56 where
  lo := CT755Cell24.leafLo ⟨148, by decide⟩
  hi := CT755Cell24.leafHi ⟨148, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩), (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨148, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L4224
namespace L4227
def p : Ps56 where
  lo := CT755Cell24.leafLo ⟨151, by decide⟩
  hi := CT755Cell24.leafHi ⟨151, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨151, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L4227
namespace L4228
def p : Ps56 where
  lo := CT755Cell24.leafLo ⟨152, by decide⟩
  hi := CT755Cell24.leafHi ⟨152, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩), (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨152, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L4228
namespace L4231
def p : Ps56 where
  lo := CT755Cell24.leafLo ⟨155, by decide⟩
  hi := CT755Cell24.leafHi ⟨155, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨155, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L4231
namespace L4232
def p : Ps56 where
  lo := CT755Cell24.leafLo ⟨156, by decide⟩
  hi := CT755Cell24.leafHi ⟨156, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩), (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨156, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L4232
namespace L4234
def p : Ps56 where
  lo := CT755Cell24.leafLo ⟨158, by decide⟩
  hi := CT755Cell24.leafHi ⟨158, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩), (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨158, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L4234
namespace L4236
def p : Ps56 where
  lo := CT755Cell24.leafLo ⟨160, by decide⟩
  hi := CT755Cell24.leafHi ⟨160, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩), (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨160, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L4236
namespace L4238
def p : Ps56 where
  lo := CT755Cell24.leafLo ⟨162, by decide⟩
  hi := CT755Cell24.leafHi ⟨162, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩), (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨162, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L4238
namespace L4240
def p : Ps56 where
  lo := CT755Cell24.leafLo ⟨164, by decide⟩
  hi := CT755Cell24.leafHi ⟨164, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩), (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨164, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L4240
namespace L4243
def p : Ps56 where
  lo := CT755Cell24.leafLo ⟨167, by decide⟩
  hi := CT755Cell24.leafHi ⟨167, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certs56 p) = true := checkNLI6_of_packed755K (certs56 p) (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).lo i) ((certs56 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certs56 p).cq i) ((certs56 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).cq i) ((certs56 p).lo i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certs56 p).hi i) ((certs56 p).cq i)) ((certs56 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certs56 p) := mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 := shapes56 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨167, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L4243
end

end P2Ls56B2
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
