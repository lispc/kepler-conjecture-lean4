/-
P2Ls45B0 — lane `t11-222-srccompact-w1` (2026-12-07).

Branch `s45` leaf batch 0: 150 leaves (global indices 0–1504), cells [0, 1, 2, 6, 7].
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Templates
import Kepler.Text.TaylorCert.PackedToNLI6LeafKitK
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT0
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT1
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT2
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT6
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT7

namespace Kepler.Text.TaylorSecond.NLI6.T11Pilot755
namespace P2Ls45B0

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

namespace L0
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨0, by decide⟩
  hi := CT755Cell0.leafHi ⟨0, by decide⟩
  cq := ![⟨(6469 : Int), 1249⟩, ⟨(6469 : Int), 1249⟩, ⟨(6469 : Int), 1249⟩, ⟨(4152657 : Int), 319999⟩, ⟨(3149917 : Int), 319999⟩, ⟨(3149917 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 1249⟩, ⟨(1469 : Int), 1249⟩, ⟨(1469 : Int), 1249⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 63999⟩]
  sq := ![(⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩), (⟨⟨(900591927741 : Int), 249999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(463688401401 : Int), 124999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨0, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L0
namespace L2
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨2, by decide⟩
  hi := CT755Cell0.leafHi ⟨2, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(3547584785809 : Int), 999999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨2, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L2
namespace L4
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨4, by decide⟩
  hi := CT755Cell0.leafHi ⟨4, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(8555999 : Int), 639999⟩, ⟨(3149917 : Int), 319999⟩, ⟨(3651287 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 63999⟩]
  sq := ![(⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(457041239207 : Int), 124999999999⟩, ⟨(3656329913657 : Int), 999999999999⟩⟩, ⟨⟨(900591927741 : Int), 249999999999⟩, ⟨(463688401401 : Int), 124999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨4, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L4
namespace L6
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨6, by decide⟩
  hi := CT755Cell0.leafHi ⟨6, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(3547584785809 : Int), 999999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨6, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L6
namespace L8
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨8, by decide⟩
  hi := CT755Cell0.leafHi ⟨8, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(8555999 : Int), 639999⟩, ⟨(3149917 : Int), 319999⟩, ⟨(3651287 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 63999⟩]
  sq := ![(⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(457041239207 : Int), 124999999999⟩, ⟨(3656329913657 : Int), 999999999999⟩⟩, ⟨⟨(900591927741 : Int), 249999999999⟩, ⟨(463688401401 : Int), 124999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨8, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L8
namespace L10
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨10, by decide⟩
  hi := CT755Cell0.leafHi ⟨10, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(3547584785809 : Int), 999999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨10, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L10
namespace L12
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨12, by decide⟩
  hi := CT755Cell0.leafHi ⟨12, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(8555999 : Int), 639999⟩, ⟨(3149917 : Int), 319999⟩, ⟨(3651287 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 63999⟩]
  sq := ![(⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(457041239207 : Int), 124999999999⟩, ⟨(3656329913657 : Int), 999999999999⟩⟩, ⟨⟨(900591927741 : Int), 249999999999⟩, ⟨(463688401401 : Int), 124999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨12, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L12
namespace L14
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨14, by decide⟩
  hi := CT755Cell0.leafHi ⟨14, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(3547584785809 : Int), 999999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨14, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L14
namespace L16
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨16, by decide⟩
  hi := CT755Cell0.leafHi ⟨16, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(8555999 : Int), 639999⟩, ⟨(3149917 : Int), 319999⟩, ⟨(3651287 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 63999⟩]
  sq := ![(⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(457041239207 : Int), 124999999999⟩, ⟨(3656329913657 : Int), 999999999999⟩⟩, ⟨⟨(900591927741 : Int), 249999999999⟩, ⟨(463688401401 : Int), 124999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨16, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L16
namespace L18
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨18, by decide⟩
  hi := CT755Cell0.leafHi ⟨18, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(3547584785809 : Int), 999999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨18, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L18
namespace L20
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨20, by decide⟩
  hi := CT755Cell0.leafHi ⟨20, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(8555999 : Int), 639999⟩, ⟨(3149917 : Int), 319999⟩, ⟨(3651287 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 63999⟩]
  sq := ![(⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(457041239207 : Int), 124999999999⟩, ⟨(3656329913657 : Int), 999999999999⟩⟩, ⟨⟨(900591927741 : Int), 249999999999⟩, ⟨(463688401401 : Int), 124999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨20, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L20
namespace L22
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨22, by decide⟩
  hi := CT755Cell0.leafHi ⟨22, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(3547584785809 : Int), 999999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨22, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L22
namespace L24
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨24, by decide⟩
  hi := CT755Cell0.leafHi ⟨24, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(8555999 : Int), 639999⟩, ⟨(3149917 : Int), 319999⟩, ⟨(3651287 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 63999⟩]
  sq := ![(⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(457041239207 : Int), 124999999999⟩, ⟨(3656329913657 : Int), 999999999999⟩⟩, ⟨⟨(900591927741 : Int), 249999999999⟩, ⟨(463688401401 : Int), 124999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨24, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L24
namespace L26
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨26, by decide⟩
  hi := CT755Cell0.leafHi ⟨26, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(3547584785809 : Int), 999999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨26, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L26
namespace L28
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨28, by decide⟩
  hi := CT755Cell0.leafHi ⟨28, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(8555999 : Int), 639999⟩, ⟨(3149917 : Int), 319999⟩, ⟨(3651287 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 63999⟩]
  sq := ![(⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(457041239207 : Int), 124999999999⟩, ⟨(3656329913657 : Int), 999999999999⟩⟩, ⟨⟨(900591927741 : Int), 249999999999⟩, ⟨(463688401401 : Int), 124999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨28, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L28
namespace L30
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨30, by decide⟩
  hi := CT755Cell0.leafHi ⟨30, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(3547584785809 : Int), 999999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨30, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L30
namespace L32
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨32, by decide⟩
  hi := CT755Cell0.leafHi ⟨32, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(8555999 : Int), 639999⟩, ⟨(3149917 : Int), 319999⟩, ⟨(3651287 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 63999⟩]
  sq := ![(⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(457041239207 : Int), 124999999999⟩, ⟨(3656329913657 : Int), 999999999999⟩⟩, ⟨⟨(900591927741 : Int), 249999999999⟩, ⟨(463688401401 : Int), 124999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨32, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L32
namespace L33
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨33, by decide⟩
  hi := CT755Cell0.leafHi ⟨33, by decide⟩
  cq := ![⟨(6469 : Int), 1249⟩, ⟨(6469 : Int), 1249⟩, ⟨(6469 : Int), 1249⟩, ⟨(4152657 : Int), 319999⟩, ⟨(3651287 : Int), 319999⟩, ⟨(3149917 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 1249⟩, ⟨(1469 : Int), 1249⟩, ⟨(1469 : Int), 1249⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 63999⟩]
  sq := ![(⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩), (⟨⟨(900591927741 : Int), 249999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(463688401401 : Int), 124999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨33, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L33
namespace L34
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨34, by decide⟩
  hi := CT755Cell0.leafHi ⟨34, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(3547584785809 : Int), 999999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨34, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L34
namespace L39
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨39, by decide⟩
  hi := CT755Cell0.leafHi ⟨39, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(3547584785809 : Int), 999999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨39, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L39
namespace L44
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨44, by decide⟩
  hi := CT755Cell0.leafHi ⟨44, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(8555999 : Int), 639999⟩, ⟨(3651287 : Int), 319999⟩, ⟨(3651287 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 63999⟩]
  sq := ![(⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(457041239207 : Int), 124999999999⟩, ⟨(3656329913657 : Int), 999999999999⟩⟩, ⟨⟨(900591927741 : Int), 249999999999⟩, ⟨(463688401401 : Int), 124999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨44, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L44
namespace L45
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨45, by decide⟩
  hi := CT755Cell0.leafHi ⟨45, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(3547584785809 : Int), 999999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨45, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L45
namespace L48
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨48, by decide⟩
  hi := CT755Cell0.leafHi ⟨48, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(15858573 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩), (⟨⟨(351987359947 : Int), 99999999999⟩, ⟨(3519873599471 : Int), 999999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(3547584785809 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨48, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L48
namespace L50
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨50, by decide⟩
  hi := CT755Cell0.leafHi ⟨50, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(16359943 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(1787540591759 : Int), 499999999999⟩, ⟨(3575081183519 : Int), 999999999999⟩⟩, ⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨50, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L50
namespace L52
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨52, by decide⟩
  hi := CT755Cell0.leafHi ⟨52, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(15858573 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩), (⟨⟨(351987359947 : Int), 99999999999⟩, ⟨(3519873599471 : Int), 999999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(3547584785809 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨52, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L52
namespace L54
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨54, by decide⟩
  hi := CT755Cell0.leafHi ⟨54, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(16359943 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(1787540591759 : Int), 499999999999⟩, ⟨(3575081183519 : Int), 999999999999⟩⟩, ⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨54, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L54
namespace L57
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨57, by decide⟩
  hi := CT755Cell0.leafHi ⟨57, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(15858573 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩), (⟨⟨(351987359947 : Int), 99999999999⟩, ⟨(3519873599471 : Int), 999999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(3547584785809 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨57, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L57
namespace L59
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨59, by decide⟩
  hi := CT755Cell0.leafHi ⟨59, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(16359943 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(1787540591759 : Int), 499999999999⟩, ⟨(3575081183519 : Int), 999999999999⟩⟩, ⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨59, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L59
namespace L61
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨61, by decide⟩
  hi := CT755Cell0.leafHi ⟨61, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(15858573 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩), (⟨⟨(351987359947 : Int), 99999999999⟩, ⟨(3519873599471 : Int), 999999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(3547584785809 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨61, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L61
namespace L63
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨63, by decide⟩
  hi := CT755Cell0.leafHi ⟨63, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(16359943 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(1787540591759 : Int), 499999999999⟩, ⟨(3575081183519 : Int), 999999999999⟩⟩, ⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨63, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L63
namespace L65
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨65, by decide⟩
  hi := CT755Cell0.leafHi ⟨65, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(3547584785809 : Int), 999999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨65, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L65
namespace L67
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨67, by decide⟩
  hi := CT755Cell0.leafHi ⟨67, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(15858573 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩), (⟨⟨(351987359947 : Int), 99999999999⟩, ⟨(3519873599471 : Int), 999999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(3547584785809 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨67, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L67
namespace L69
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨69, by decide⟩
  hi := CT755Cell0.leafHi ⟨69, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(15858573 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩), (⟨⟨(351987359947 : Int), 99999999999⟩, ⟨(3519873599471 : Int), 999999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(3547584785809 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨69, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L69
namespace L71
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨71, by decide⟩
  hi := CT755Cell0.leafHi ⟨71, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(16359943 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(1787540591759 : Int), 499999999999⟩, ⟨(3575081183519 : Int), 999999999999⟩⟩, ⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨71, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L71
namespace L72
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨72, by decide⟩
  hi := CT755Cell0.leafHi ⟨72, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(15858573 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩), (⟨⟨(351987359947 : Int), 99999999999⟩, ⟨(3519873599471 : Int), 999999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(3547584785809 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨72, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L72
namespace L74
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨74, by decide⟩
  hi := CT755Cell0.leafHi ⟨74, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(15858573 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩), (⟨⟨(351987359947 : Int), 99999999999⟩, ⟨(3519873599471 : Int), 999999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(3547584785809 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨74, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L74
namespace L76
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨76, by decide⟩
  hi := CT755Cell0.leafHi ⟨76, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(16359943 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(1787540591759 : Int), 499999999999⟩, ⟨(3575081183519 : Int), 999999999999⟩⟩, ⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨76, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L76
namespace L78
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨78, by decide⟩
  hi := CT755Cell0.leafHi ⟨78, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(15858573 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩), (⟨⟨(351987359947 : Int), 99999999999⟩, ⟨(3519873599471 : Int), 999999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(3547584785809 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨78, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L78
namespace L80
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨80, by decide⟩
  hi := CT755Cell0.leafHi ⟨80, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(15858573 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩), (⟨⟨(351987359947 : Int), 99999999999⟩, ⟨(3519873599471 : Int), 999999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(3547584785809 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨80, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L80
namespace L82
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨82, by decide⟩
  hi := CT755Cell0.leafHi ⟨82, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(16359943 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(1787540591759 : Int), 499999999999⟩, ⟨(3575081183519 : Int), 999999999999⟩⟩, ⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨82, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L82
namespace L83
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨83, by decide⟩
  hi := CT755Cell0.leafHi ⟨83, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(15858573 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩), (⟨⟨(351987359947 : Int), 99999999999⟩, ⟨(3519873599471 : Int), 999999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(3547584785809 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨83, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L83
namespace L86
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨86, by decide⟩
  hi := CT755Cell0.leafHi ⟨86, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(15858573 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩), (⟨⟨(351987359947 : Int), 99999999999⟩, ⟨(3519873599471 : Int), 999999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(3547584785809 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨86, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L86
namespace L89
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨89, by decide⟩
  hi := CT755Cell0.leafHi ⟨89, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(16359943 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(1787540591759 : Int), 499999999999⟩, ⟨(3575081183519 : Int), 999999999999⟩⟩, ⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨89, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L89
namespace L91
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨91, by decide⟩
  hi := CT755Cell0.leafHi ⟨91, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(16359943 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(1787540591759 : Int), 499999999999⟩, ⟨(3575081183519 : Int), 999999999999⟩⟩, ⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨91, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L91
namespace L92
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨92, by decide⟩
  hi := CT755Cell0.leafHi ⟨92, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(8555999 : Int), 639999⟩, ⟨(3651287 : Int), 319999⟩, ⟨(3651287 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 63999⟩]
  sq := ![(⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(457041239207 : Int), 124999999999⟩, ⟨(3656329913657 : Int), 999999999999⟩⟩, ⟨⟨(900591927741 : Int), 249999999999⟩, ⟨(463688401401 : Int), 124999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨92, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L92
namespace L93
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨93, by decide⟩
  hi := CT755Cell0.leafHi ⟨93, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(3547584785809 : Int), 999999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨93, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L93
namespace L96
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨96, by decide⟩
  hi := CT755Cell0.leafHi ⟨96, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15858573 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩), (⟨⟨(351987359947 : Int), 99999999999⟩, ⟨(3519873599471 : Int), 999999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(3547584785809 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨96, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L96
namespace L98
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨98, by decide⟩
  hi := CT755Cell0.leafHi ⟨98, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(16359943 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(1787540591759 : Int), 499999999999⟩, ⟨(3575081183519 : Int), 999999999999⟩⟩, ⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨98, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L98
namespace L101
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨101, by decide⟩
  hi := CT755Cell0.leafHi ⟨101, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(16359943 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(1787540591759 : Int), 499999999999⟩, ⟨(3575081183519 : Int), 999999999999⟩⟩, ⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨101, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L101
namespace L103
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨103, by decide⟩
  hi := CT755Cell0.leafHi ⟨103, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15858573 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩), (⟨⟨(351987359947 : Int), 99999999999⟩, ⟨(3519873599471 : Int), 999999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(3547584785809 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨103, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L103
namespace L105
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨105, by decide⟩
  hi := CT755Cell0.leafHi ⟨105, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(16359943 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(1787540591759 : Int), 499999999999⟩, ⟨(3575081183519 : Int), 999999999999⟩⟩, ⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨105, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L105
namespace L109
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨109, by decide⟩
  hi := CT755Cell0.leafHi ⟨109, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(16359943 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(1787540591759 : Int), 499999999999⟩, ⟨(3575081183519 : Int), 999999999999⟩⟩, ⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨109, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L109
namespace L111
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨111, by decide⟩
  hi := CT755Cell0.leafHi ⟨111, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(15858573 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩), (⟨⟨(351987359947 : Int), 99999999999⟩, ⟨(3519873599471 : Int), 999999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(3547584785809 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨111, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L111
namespace L113
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨113, by decide⟩
  hi := CT755Cell0.leafHi ⟨113, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(16359943 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(1787540591759 : Int), 499999999999⟩, ⟨(3575081183519 : Int), 999999999999⟩⟩, ⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨113, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L113
namespace L115
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨115, by decide⟩
  hi := CT755Cell0.leafHi ⟨115, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(3547584785809 : Int), 999999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨115, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L115
namespace L117
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨117, by decide⟩
  hi := CT755Cell0.leafHi ⟨117, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15858573 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩), (⟨⟨(351987359947 : Int), 99999999999⟩, ⟨(3519873599471 : Int), 999999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(3547584785809 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨117, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L117
namespace L121
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨121, by decide⟩
  hi := CT755Cell0.leafHi ⟨121, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(16359943 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(1787540591759 : Int), 499999999999⟩, ⟨(3575081183519 : Int), 999999999999⟩⟩, ⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨121, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L121
namespace L123
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨123, by decide⟩
  hi := CT755Cell0.leafHi ⟨123, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15858573 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩), (⟨⟨(351987359947 : Int), 99999999999⟩, ⟨(3519873599471 : Int), 999999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(3547584785809 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨123, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L123
namespace L127
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨127, by decide⟩
  hi := CT755Cell0.leafHi ⟨127, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(16359943 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(1787540591759 : Int), 499999999999⟩, ⟨(3575081183519 : Int), 999999999999⟩⟩, ⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨127, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L127
namespace L129
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨129, by decide⟩
  hi := CT755Cell0.leafHi ⟨129, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15858573 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩), (⟨⟨(351987359947 : Int), 99999999999⟩, ⟨(3519873599471 : Int), 999999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(3547584785809 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨129, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L129
namespace L131
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨131, by decide⟩
  hi := CT755Cell0.leafHi ⟨131, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15858573 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩), (⟨⟨(351987359947 : Int), 99999999999⟩, ⟨(3519873599471 : Int), 999999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(3547584785809 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨131, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L131
namespace L134
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨134, by decide⟩
  hi := CT755Cell0.leafHi ⟨134, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(16359943 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(1787540591759 : Int), 499999999999⟩, ⟨(3575081183519 : Int), 999999999999⟩⟩, ⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨134, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L134
namespace L135
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨135, by decide⟩
  hi := CT755Cell0.leafHi ⟨135, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(15858573 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩), (⟨⟨(351987359947 : Int), 99999999999⟩, ⟨(3519873599471 : Int), 999999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(3547584785809 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨135, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L135
namespace L139
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨139, by decide⟩
  hi := CT755Cell0.leafHi ⟨139, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(16359943 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(1787540591759 : Int), 499999999999⟩, ⟨(3575081183519 : Int), 999999999999⟩⟩, ⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨139, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L139
namespace L141
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨141, by decide⟩
  hi := CT755Cell0.leafHi ⟨141, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(16359943 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(1787540591759 : Int), 499999999999⟩, ⟨(3575081183519 : Int), 999999999999⟩⟩, ⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨141, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L141
namespace L142
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨142, by decide⟩
  hi := CT755Cell0.leafHi ⟨142, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(8555999 : Int), 639999⟩, ⟨(3651287 : Int), 319999⟩, ⟨(3651287 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 63999⟩]
  sq := ![(⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(457041239207 : Int), 124999999999⟩, ⟨(3656329913657 : Int), 999999999999⟩⟩, ⟨⟨(900591927741 : Int), 249999999999⟩, ⟨(463688401401 : Int), 124999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨142, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L142
namespace L143
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨143, by decide⟩
  hi := CT755Cell0.leafHi ⟨143, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(3547584785809 : Int), 999999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨143, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L143
namespace L145
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨145, by decide⟩
  hi := CT755Cell0.leafHi ⟨145, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(15858573 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩), (⟨⟨(351987359947 : Int), 99999999999⟩, ⟨(3519873599471 : Int), 999999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(3547584785809 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨145, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L145
namespace L147
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨147, by decide⟩
  hi := CT755Cell0.leafHi ⟨147, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(16359943 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(1787540591759 : Int), 499999999999⟩, ⟨(3575081183519 : Int), 999999999999⟩⟩, ⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨147, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L147
namespace L154
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨154, by decide⟩
  hi := CT755Cell0.leafHi ⟨154, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(3547584785809 : Int), 999999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨154, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L154
namespace L155
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨155, by decide⟩
  hi := CT755Cell0.leafHi ⟨155, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(15858573 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩), (⟨⟨(351987359947 : Int), 99999999999⟩, ⟨(3519873599471 : Int), 999999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(3547584785809 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨155, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L155
namespace L158
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨158, by decide⟩
  hi := CT755Cell0.leafHi ⟨158, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(15858573 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩), (⟨⟨(351987359947 : Int), 99999999999⟩, ⟨(3519873599471 : Int), 999999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(3547584785809 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨158, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L158
namespace L161
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨161, by decide⟩
  hi := CT755Cell0.leafHi ⟨161, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(16359943 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(1787540591759 : Int), 499999999999⟩, ⟨(3575081183519 : Int), 999999999999⟩⟩, ⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨161, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L161
namespace L163
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨163, by decide⟩
  hi := CT755Cell0.leafHi ⟨163, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(30283 : Int), 4999⟩, ⟨(16359943 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(1787540591759 : Int), 499999999999⟩, ⟨(3575081183519 : Int), 999999999999⟩⟩, ⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨163, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L163
namespace L165
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨165, by decide⟩
  hi := CT755Cell0.leafHi ⟨165, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(16359943 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(1787540591759 : Int), 499999999999⟩, ⟨(3575081183519 : Int), 999999999999⟩⟩, ⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨165, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L165
namespace L168
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨168, by decide⟩
  hi := CT755Cell0.leafHi ⟨168, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(16359943 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(1787540591759 : Int), 499999999999⟩, ⟨(3575081183519 : Int), 999999999999⟩⟩, ⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨168, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L168
namespace L172
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨172, by decide⟩
  hi := CT755Cell0.leafHi ⟨172, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(8555999 : Int), 639999⟩, ⟨(3651287 : Int), 319999⟩, ⟨(3651287 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 63999⟩]
  sq := ![(⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(457041239207 : Int), 124999999999⟩, ⟨(3656329913657 : Int), 999999999999⟩⟩, ⟨⟨(900591927741 : Int), 249999999999⟩, ⟨(463688401401 : Int), 124999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨172, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L172
namespace L173
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨173, by decide⟩
  hi := CT755Cell0.leafHi ⟨173, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(3547584785809 : Int), 999999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨173, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L173
namespace L178
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨178, by decide⟩
  hi := CT755Cell0.leafHi ⟨178, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(3547584785809 : Int), 999999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨178, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L178
namespace L183
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨183, by decide⟩
  hi := CT755Cell0.leafHi ⟨183, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(8555999 : Int), 639999⟩, ⟨(3651287 : Int), 319999⟩, ⟨(3651287 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 63999⟩]
  sq := ![(⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(457041239207 : Int), 124999999999⟩, ⟨(3656329913657 : Int), 999999999999⟩⟩, ⟨⟨(900591927741 : Int), 249999999999⟩, ⟨(463688401401 : Int), 124999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨183, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L183
namespace L184
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨184, by decide⟩
  hi := CT755Cell0.leafHi ⟨184, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(3547584785809 : Int), 999999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨184, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L184
namespace L187
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨187, by decide⟩
  hi := CT755Cell0.leafHi ⟨187, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(16359943 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(1787540591759 : Int), 499999999999⟩, ⟨(3575081183519 : Int), 999999999999⟩⟩, ⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨187, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L187
namespace L194
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨194, by decide⟩
  hi := CT755Cell0.leafHi ⟨194, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(3547584785809 : Int), 999999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨194, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L194
namespace L197
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨197, by decide⟩
  hi := CT755Cell0.leafHi ⟨197, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(16359943 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(1787540591759 : Int), 499999999999⟩, ⟨(3575081183519 : Int), 999999999999⟩⟩, ⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨197, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L197
namespace L199
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨199, by decide⟩
  hi := CT755Cell0.leafHi ⟨199, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(16359943 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(1787540591759 : Int), 499999999999⟩, ⟨(3575081183519 : Int), 999999999999⟩⟩, ⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨199, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L199
namespace L205
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨205, by decide⟩
  hi := CT755Cell0.leafHi ⟨205, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(8555999 : Int), 639999⟩, ⟨(3651287 : Int), 319999⟩, ⟨(3651287 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 63999⟩]
  sq := ![(⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(457041239207 : Int), 124999999999⟩, ⟨(3656329913657 : Int), 999999999999⟩⟩, ⟨⟨(900591927741 : Int), 249999999999⟩, ⟨(463688401401 : Int), 124999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨205, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L205
namespace L206
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨206, by decide⟩
  hi := CT755Cell0.leafHi ⟨206, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(3547584785809 : Int), 999999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨206, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L206
namespace L215
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨215, by decide⟩
  hi := CT755Cell0.leafHi ⟨215, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(3547584785809 : Int), 999999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨215, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L215
namespace L218
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨218, by decide⟩
  hi := CT755Cell0.leafHi ⟨218, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(16359943 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(1787540591759 : Int), 499999999999⟩, ⟨(3575081183519 : Int), 999999999999⟩⟩, ⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨218, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L218
namespace L220
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨220, by decide⟩
  hi := CT755Cell0.leafHi ⟨220, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(16359943 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(1787540591759 : Int), 499999999999⟩, ⟨(3575081183519 : Int), 999999999999⟩⟩, ⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨220, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L220
namespace L226
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨226, by decide⟩
  hi := CT755Cell0.leafHi ⟨226, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(8555999 : Int), 639999⟩, ⟨(3651287 : Int), 319999⟩, ⟨(3651287 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 63999⟩]
  sq := ![(⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(457041239207 : Int), 124999999999⟩, ⟨(3656329913657 : Int), 999999999999⟩⟩, ⟨⟨(900591927741 : Int), 249999999999⟩, ⟨(463688401401 : Int), 124999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨226, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L226
namespace L227
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨227, by decide⟩
  hi := CT755Cell0.leafHi ⟨227, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(3547584785809 : Int), 999999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨227, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L227
namespace L232
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨232, by decide⟩
  hi := CT755Cell0.leafHi ⟨232, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(3547584785809 : Int), 999999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨232, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L232
namespace L238
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨238, by decide⟩
  hi := CT755Cell0.leafHi ⟨238, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(8555999 : Int), 639999⟩, ⟨(3651287 : Int), 319999⟩, ⟨(3651287 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 63999⟩]
  sq := ![(⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(457041239207 : Int), 124999999999⟩, ⟨(3656329913657 : Int), 999999999999⟩⟩, ⟨⟨(900591927741 : Int), 249999999999⟩, ⟨(463688401401 : Int), 124999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨238, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L238
namespace L239
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨239, by decide⟩
  hi := CT755Cell0.leafHi ⟨239, by decide⟩
  cq := ![⟨(6469 : Int), 1249⟩, ⟨(6469 : Int), 1249⟩, ⟨(6469 : Int), 1249⟩, ⟨(4654027 : Int), 319999⟩, ⟨(1700301 : Int), 159999⟩, ⟨(1700301 : Int), 159999⟩]
  wq := ![⟨(1469 : Int), 1249⟩, ⟨(1469 : Int), 1249⟩, ⟨(1469 : Int), 1249⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 31999⟩, ⟨(50137 : Int), 31999⟩]
  sq := ![(⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(119176185779 : Int), 31249999999⟩, ⟨(3813637944929 : Int), 999999999999⟩⟩, ⟨⟨(3709507211207 : Int), 999999999999⟩, ⟨(3915000000001 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨239, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L239
namespace L303
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨303, by decide⟩
  hi := CT755Cell0.leafHi ⟨303, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(16861313 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15858573 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(351987359947 : Int), 99999999999⟩, ⟨(3519873599471 : Int), 999999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(3547584785809 : Int), 999999999999⟩⟩), (⟨⟨(3629449101619 : Int), 999999999999⟩, ⟨(181472455081 : Int), 49999999999⟩⟩, ⟨⟨(900591927741 : Int), 249999999999⟩, ⟨(3656329913657 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨303, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L303
namespace L305
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨305, by decide⟩
  hi := CT755Cell0.leafHi ⟨305, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(17362683 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(3547584785809 : Int), 999999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩), (⟨⟨(36830145389 : Int), 9999999999⟩, ⟨(3683014538901 : Int), 999999999999⟩⟩, ⟨⟨(457041239207 : Int), 124999999999⟩, ⟨(463688401401 : Int), 124999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨305, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L305
namespace L307
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨307, by decide⟩
  hi := CT755Cell0.leafHi ⟨307, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(17362683 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(3547584785809 : Int), 999999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩), (⟨⟨(36830145389 : Int), 9999999999⟩, ⟨(3683014538901 : Int), 999999999999⟩⟩, ⟨⟨(457041239207 : Int), 124999999999⟩, ⟨(463688401401 : Int), 124999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨307, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L307
namespace L380
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨380, by decide⟩
  hi := CT755Cell0.leafHi ⟨380, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(9558739 : Int), 639999⟩, ⟨(3651287 : Int), 319999⟩, ⟨(4152657 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 63999⟩]
  sq := ![(⟨⟨(900591927741 : Int), 249999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(463688401401 : Int), 124999999999⟩⟩), (⟨⟨(3864651302187 : Int), 999999999999⟩, ⟨(966162825547 : Int), 249999999999⟩⟩, ⟨⟨(119176185779 : Int), 31249999999⟩, ⟨(3915000000001 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨380, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L380
namespace L384
def p : Ps45 where
  lo := CT755Cell0.leafLo ⟨384, by decide⟩
  hi := CT755Cell0.leafHi ⟨384, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(9558739 : Int), 639999⟩, ⟨(3651287 : Int), 319999⟩, ⟨(4152657 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 63999⟩]
  sq := ![(⟨⟨(900591927741 : Int), 249999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(463688401401 : Int), 124999999999⟩⟩), (⟨⟨(3864651302187 : Int), 999999999999⟩, ⟨(966162825547 : Int), 249999999999⟩⟩, ⟨⟨(119176185779 : Int), 31249999999⟩, ⟨(3915000000001 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨384, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L384
namespace L386
def p : Ps45 where
  lo := CT755Cell1.leafLo ⟨0, by decide⟩
  hi := CT755Cell1.leafHi ⟨0, by decide⟩
  cq := ![⟨(6469 : Int), 1249⟩, ⟨(6469 : Int), 1249⟩, ⟨(6469 : Int), 1249⟩, ⟨(2201671 : Int), 159999⟩, ⟨(2201671 : Int), 159999⟩, ⟨(402162641 : Int), 39999999⟩]
  wq := ![⟨(1469 : Int), 1249⟩, ⟨(1469 : Int), 1249⟩, ⟨(1469 : Int), 1249⟩, ⟨(50137 : Int), 31999⟩, ⟨(50137 : Int), 31999⟩, ⟨(39758641 : Int), 39999999⟩]
  sq := ![(⟨⟨(198175920359 : Int), 62499999999⟩, ⟨(634162945149 : Int), 199999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(664771601379 : Int), 199999999999⟩⟩), (⟨⟨(3709507211207 : Int), 999999999999⟩, ⟨(463688401401 : Int), 124999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(3915000000001 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨0, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L386
namespace L387
def p : Ps45 where
  lo := CT755Cell1.leafLo ⟨1, by decide⟩
  hi := CT755Cell1.leafHi ⟨1, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(4152657 : Int), 319999⟩, ⟨(4152657 : Int), 319999⟩, ⟨(184720241 : Int), 15999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 63999⟩, ⟨(39758641 : Int), 79999999⟩]
  sq := ![(⟨⟨(3397795618117 : Int), 999999999999⟩, ⟨(1698897809059 : Int), 499999999999⟩⟩, ⟨⟨(1661929003447 : Int), 499999999999⟩, ⟨(3470158220457 : Int), 999999999999⟩⟩), (⟨⟨(900591927741 : Int), 249999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(463688401401 : Int), 124999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨1, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L387
namespace L392
def p : Ps45 where
  lo := CT755Cell1.leafLo ⟨6, by decide⟩
  hi := CT755Cell1.leafHi ⟨6, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(4152657 : Int), 319999⟩, ⟨(4152657 : Int), 319999⟩, ⟨(184720241 : Int), 15999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 63999⟩, ⟨(39758641 : Int), 79999999⟩]
  sq := ![(⟨⟨(3397795618117 : Int), 999999999999⟩, ⟨(1698897809059 : Int), 499999999999⟩⟩, ⟨⟨(1661929003447 : Int), 499999999999⟩, ⟨(3470158220457 : Int), 999999999999⟩⟩), (⟨⟨(900591927741 : Int), 249999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(463688401401 : Int), 124999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨6, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L392
namespace L406
def p : Ps45 where
  lo := CT755Cell1.leafLo ⟨20, by decide⟩
  hi := CT755Cell1.leafHi ⟨20, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(4152657 : Int), 319999⟩, ⟨(4152657 : Int), 319999⟩, ⟨(184720241 : Int), 15999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 63999⟩, ⟨(39758641 : Int), 79999999⟩]
  sq := ![(⟨⟨(3397795618117 : Int), 999999999999⟩, ⟨(1698897809059 : Int), 499999999999⟩⟩, ⟨⟨(1661929003447 : Int), 499999999999⟩, ⟨(3470158220457 : Int), 999999999999⟩⟩), (⟨⟨(900591927741 : Int), 249999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(463688401401 : Int), 124999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨20, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L406
namespace L413
def p : Ps45 where
  lo := CT755Cell1.leafLo ⟨27, by decide⟩
  hi := CT755Cell1.leafHi ⟨27, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(4152657 : Int), 319999⟩, ⟨(4152657 : Int), 319999⟩, ⟨(184720241 : Int), 15999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 63999⟩, ⟨(39758641 : Int), 79999999⟩]
  sq := ![(⟨⟨(3397795618117 : Int), 999999999999⟩, ⟨(1698897809059 : Int), 499999999999⟩⟩, ⟨⟨(1661929003447 : Int), 499999999999⟩, ⟨(3470158220457 : Int), 999999999999⟩⟩), (⟨⟨(900591927741 : Int), 249999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(463688401401 : Int), 124999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨27, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L413
namespace L420
def p : Ps45 where
  lo := CT755Cell1.leafLo ⟨34, by decide⟩
  hi := CT755Cell1.leafHi ⟨34, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(16359943 : Int), 1279999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(1966478333 : Int), 159999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(39758641 : Int), 159999999⟩]
  sq := ![(⟨⟨(701155890833 : Int), 199999999999⟩, ⟨(1752889727083 : Int), 499999999999⟩⟩, ⟨⟨(433769777557 : Int), 124999999999⟩, ⟨(3541042373017 : Int), 999999999999⟩⟩), (⟨⟨(1787540591759 : Int), 499999999999⟩, ⟨(3575081183519 : Int), 999999999999⟩⟩, ⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨34, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L420
namespace L431
def p : Ps45 where
  lo := CT755Cell1.leafLo ⟨45, by decide⟩
  hi := CT755Cell1.leafHi ⟨45, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(8555999 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(1966478333 : Int), 159999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(39758641 : Int), 159999999⟩]
  sq := ![(⟨⟨(701155890833 : Int), 199999999999⟩, ⟨(1752889727083 : Int), 499999999999⟩⟩, ⟨⟨(433769777557 : Int), 124999999999⟩, ⟨(3541042373017 : Int), 999999999999⟩⟩), (⟨⟨(457041239207 : Int), 124999999999⟩, ⟨(3656329913657 : Int), 999999999999⟩⟩, ⟨⟨(900591927741 : Int), 249999999999⟩, ⟨(463688401401 : Int), 124999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨45, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L431
namespace L434
def p : Ps45 where
  lo := CT755Cell1.leafLo ⟨48, by decide⟩
  hi := CT755Cell1.leafHi ⟨48, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(30283 : Int), 4999⟩, ⟨(8555999 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(1966478333 : Int), 159999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(39758641 : Int), 159999999⟩]
  sq := ![(⟨⟨(701155890833 : Int), 199999999999⟩, ⟨(1752889727083 : Int), 499999999999⟩⟩, ⟨⟨(433769777557 : Int), 124999999999⟩, ⟨(3541042373017 : Int), 999999999999⟩⟩), (⟨⟨(457041239207 : Int), 124999999999⟩, ⟨(3656329913657 : Int), 999999999999⟩⟩, ⟨⟨(900591927741 : Int), 249999999999⟩, ⟨(463688401401 : Int), 124999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨48, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L434
namespace L436
def p : Ps45 where
  lo := CT755Cell1.leafLo ⟨50, by decide⟩
  hi := CT755Cell1.leafHi ⟨50, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(8555999 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(1966478333 : Int), 159999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(39758641 : Int), 159999999⟩]
  sq := ![(⟨⟨(701155890833 : Int), 199999999999⟩, ⟨(1752889727083 : Int), 499999999999⟩⟩, ⟨⟨(433769777557 : Int), 124999999999⟩, ⟨(3541042373017 : Int), 999999999999⟩⟩), (⟨⟨(457041239207 : Int), 124999999999⟩, ⟨(3656329913657 : Int), 999999999999⟩⟩, ⟨⟨(900591927741 : Int), 249999999999⟩, ⟨(463688401401 : Int), 124999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨50, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L436
namespace L438
def p : Ps45 where
  lo := CT755Cell1.leafLo ⟨52, by decide⟩
  hi := CT755Cell1.leafHi ⟨52, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(17362683 : Int), 1279999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(409199123 : Int), 31999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(39758641 : Int), 159999999⟩]
  sq := ![(⟨⟨(1787978788587 : Int), 499999999999⟩, ⟨(143038303087 : Int), 39999999999⟩⟩, ⟨⟨(442630296627 : Int), 124999999999⟩, ⟨(11282922357 : Int), 3124999999⟩⟩), (⟨⟨(36830145389 : Int), 9999999999⟩, ⟨(3683014538901 : Int), 999999999999⟩⟩, ⟨⟨(457041239207 : Int), 124999999999⟩, ⟨(463688401401 : Int), 124999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨52, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L438
namespace L442
def p : Ps45 where
  lo := CT755Cell1.leafLo ⟨56, by decide⟩
  hi := CT755Cell1.leafHi ⟨56, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(4152657 : Int), 319999⟩, ⟨(4152657 : Int), 319999⟩, ⟨(184720241 : Int), 15999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 63999⟩, ⟨(39758641 : Int), 79999999⟩]
  sq := ![(⟨⟨(3397795618117 : Int), 999999999999⟩, ⟨(1698897809059 : Int), 499999999999⟩⟩, ⟨⟨(1661929003447 : Int), 499999999999⟩, ⟨(3470158220457 : Int), 999999999999⟩⟩), (⟨⟨(900591927741 : Int), 249999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(463688401401 : Int), 124999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨56, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L442
namespace L450
def p : Ps45 where
  lo := CT755Cell1.leafLo ⟨64, by decide⟩
  hi := CT755Cell1.leafHi ⟨64, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(4152657 : Int), 319999⟩, ⟨(4152657 : Int), 319999⟩, ⟨(184720241 : Int), 15999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 63999⟩, ⟨(39758641 : Int), 79999999⟩]
  sq := ![(⟨⟨(3397795618117 : Int), 999999999999⟩, ⟨(1698897809059 : Int), 499999999999⟩⟩, ⟨⟨(1661929003447 : Int), 499999999999⟩, ⟨(3470158220457 : Int), 999999999999⟩⟩), (⟨⟨(900591927741 : Int), 249999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(463688401401 : Int), 124999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨64, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L450
namespace L454
def p : Ps45 where
  lo := CT755Cell1.leafLo ⟨68, by decide⟩
  hi := CT755Cell1.leafHi ⟨68, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(16359943 : Int), 1279999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(1966478333 : Int), 159999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(39758641 : Int), 159999999⟩]
  sq := ![(⟨⟨(701155890833 : Int), 199999999999⟩, ⟨(1752889727083 : Int), 499999999999⟩⟩, ⟨⟨(433769777557 : Int), 124999999999⟩, ⟨(3541042373017 : Int), 999999999999⟩⟩), (⟨⟨(1787540591759 : Int), 499999999999⟩, ⟨(3575081183519 : Int), 999999999999⟩⟩, ⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨68, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L454
namespace L470
def p : Ps45 where
  lo := CT755Cell1.leafLo ⟨84, by decide⟩
  hi := CT755Cell1.leafHi ⟨84, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(16359943 : Int), 1279999⟩, ⟨(8555999 : Int), 639999⟩, ⟨(1966478333 : Int), 159999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(39758641 : Int), 159999999⟩]
  sq := ![(⟨⟨(701155890833 : Int), 199999999999⟩, ⟨(1752889727083 : Int), 499999999999⟩⟩, ⟨⟨(433769777557 : Int), 124999999999⟩, ⟨(3541042373017 : Int), 999999999999⟩⟩), (⟨⟨(1787540591759 : Int), 499999999999⟩, ⟨(3575081183519 : Int), 999999999999⟩⟩, ⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨84, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L470
namespace L473
def p : Ps45 where
  lo := CT755Cell1.leafLo ⟨87, by decide⟩
  hi := CT755Cell1.leafHi ⟨87, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(16359943 : Int), 1279999⟩, ⟨(8555999 : Int), 639999⟩, ⟨(1966478333 : Int), 159999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(39758641 : Int), 159999999⟩]
  sq := ![(⟨⟨(701155890833 : Int), 199999999999⟩, ⟨(1752889727083 : Int), 499999999999⟩⟩, ⟨⟨(433769777557 : Int), 124999999999⟩, ⟨(3541042373017 : Int), 999999999999⟩⟩), (⟨⟨(1787540591759 : Int), 499999999999⟩, ⟨(3575081183519 : Int), 999999999999⟩⟩, ⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨87, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L473
namespace L485
def p : Ps45 where
  lo := CT755Cell1.leafLo ⟨99, by decide⟩
  hi := CT755Cell1.leafHi ⟨99, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(4152657 : Int), 319999⟩, ⟨(4152657 : Int), 319999⟩, ⟨(184720241 : Int), 15999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 63999⟩, ⟨(39758641 : Int), 79999999⟩]
  sq := ![(⟨⟨(3397795618117 : Int), 999999999999⟩, ⟨(1698897809059 : Int), 499999999999⟩⟩, ⟨⟨(1661929003447 : Int), 499999999999⟩, ⟨(3470158220457 : Int), 999999999999⟩⟩), (⟨⟨(900591927741 : Int), 249999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(463688401401 : Int), 124999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨99, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L485
namespace L489
def p : Ps45 where
  lo := CT755Cell1.leafLo ⟨103, by decide⟩
  hi := CT755Cell1.leafHi ⟨103, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(16359943 : Int), 1279999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(1966478333 : Int), 159999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(39758641 : Int), 159999999⟩]
  sq := ![(⟨⟨(701155890833 : Int), 199999999999⟩, ⟨(1752889727083 : Int), 499999999999⟩⟩, ⟨⟨(433769777557 : Int), 124999999999⟩, ⟨(3541042373017 : Int), 999999999999⟩⟩), (⟨⟨(1787540591759 : Int), 499999999999⟩, ⟨(3575081183519 : Int), 999999999999⟩⟩, ⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨103, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L489
namespace L511
def p : Ps45 where
  lo := CT755Cell1.leafLo ⟨125, by decide⟩
  hi := CT755Cell1.leafHi ⟨125, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(4152657 : Int), 319999⟩, ⟨(4152657 : Int), 319999⟩, ⟨(184720241 : Int), 15999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 63999⟩, ⟨(39758641 : Int), 79999999⟩]
  sq := ![(⟨⟨(3397795618117 : Int), 999999999999⟩, ⟨(1698897809059 : Int), 499999999999⟩⟩, ⟨⟨(1661929003447 : Int), 499999999999⟩, ⟨(3470158220457 : Int), 999999999999⟩⟩), (⟨⟨(900591927741 : Int), 249999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(463688401401 : Int), 124999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨125, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L511
namespace L543
def p : Ps45 where
  lo := CT755Cell1.leafLo ⟨157, by decide⟩
  hi := CT755Cell1.leafHi ⟨157, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(4152657 : Int), 319999⟩, ⟨(4654027 : Int), 319999⟩, ⟨(184720241 : Int), 15999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 63999⟩, ⟨(39758641 : Int), 79999999⟩]
  sq := ![(⟨⟨(3397795618117 : Int), 999999999999⟩, ⟨(1698897809059 : Int), 499999999999⟩⟩, ⟨⟨(1661929003447 : Int), 499999999999⟩, ⟨(3470158220457 : Int), 999999999999⟩⟩), (⟨⟨(900591927741 : Int), 249999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(463688401401 : Int), 124999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨157, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L543
namespace L549
def p : Ps45 where
  lo := CT755Cell1.leafLo ⟨163, by decide⟩
  hi := CT755Cell1.leafHi ⟨163, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(4152657 : Int), 319999⟩, ⟨(4654027 : Int), 319999⟩, ⟨(184720241 : Int), 15999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 63999⟩, ⟨(39758641 : Int), 79999999⟩]
  sq := ![(⟨⟨(3397795618117 : Int), 999999999999⟩, ⟨(1698897809059 : Int), 499999999999⟩⟩, ⟨⟨(1661929003447 : Int), 499999999999⟩, ⟨(3470158220457 : Int), 999999999999⟩⟩), (⟨⟨(900591927741 : Int), 249999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(463688401401 : Int), 124999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨163, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L549
namespace L554
def p : Ps45 where
  lo := CT755Cell1.leafLo ⟨168, by decide⟩
  hi := CT755Cell1.leafHi ⟨168, by decide⟩
  cq := ![⟨(6469 : Int), 1249⟩, ⟨(6469 : Int), 1249⟩, ⟨(6469 : Int), 1249⟩, ⟨(4654027 : Int), 319999⟩, ⟨(2201671 : Int), 159999⟩, ⟨(481679923 : Int), 39999999⟩]
  wq := ![⟨(1469 : Int), 1249⟩, ⟨(1469 : Int), 1249⟩, ⟨(1469 : Int), 1249⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 31999⟩, ⟨(39758641 : Int), 39999999⟩]
  sq := ![(⟨⟨(433769777557 : Int), 124999999999⟩, ⟨(3470158220457 : Int), 999999999999⟩⟩, ⟨⟨(1661929003447 : Int), 499999999999⟩, ⟨(11282922357 : Int), 3124999999⟩⟩), (⟨⟨(119176185779 : Int), 31249999999⟩, ⟨(3813637944929 : Int), 999999999999⟩⟩, ⟨⟨(3709507211207 : Int), 999999999999⟩, ⟨(3915000000001 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨168, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L554
namespace L623
def p : Ps45 where
  lo := CT755Cell2.leafLo ⟨68, by decide⟩
  hi := CT755Cell2.leafHi ⟨68, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(9558739 : Int), 639999⟩, ⟨(4152657 : Int), 319999⟩, ⟨(544351173 : Int), 39999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 63999⟩, ⟨(22912609 : Int), 39999999⟩]
  sq := ![(⟨⟨(14756031621 : Int), 3999999999⟩, ⟨(3689007905251 : Int), 999999999999⟩⟩, ⟨⟨(3610535154239 : Int), 999999999999⟩, ⟨(941461448693 : Int), 249999999999⟩⟩), (⟨⟨(3864651302187 : Int), 999999999999⟩, ⟨(966162825547 : Int), 249999999999⟩⟩, ⟨⟨(119176185779 : Int), 31249999999⟩, ⟨(3915000000001 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell2.leafB ⟨68, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L623
namespace L628
def p : Ps45 where
  lo := CT755Cell2.leafLo ⟨73, by decide⟩
  hi := CT755Cell2.leafHi ⟨73, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(9558739 : Int), 639999⟩, ⟨(4152657 : Int), 319999⟩, ⟨(544351173 : Int), 39999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 63999⟩, ⟨(22912609 : Int), 39999999⟩]
  sq := ![(⟨⟨(14756031621 : Int), 3999999999⟩, ⟨(3689007905251 : Int), 999999999999⟩⟩, ⟨⟨(3610535154239 : Int), 999999999999⟩, ⟨(941461448693 : Int), 249999999999⟩⟩), (⟨⟨(3864651302187 : Int), 999999999999⟩, ⟨(966162825547 : Int), 249999999999⟩⟩, ⟨⟨(119176185779 : Int), 31249999999⟩, ⟨(3915000000001 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell2.leafB ⟨73, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L628
namespace L634
def p : Ps45 where
  lo := CT755Cell2.leafLo ⟨79, by decide⟩
  hi := CT755Cell2.leafHi ⟨79, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(9558739 : Int), 639999⟩, ⟨(4654027 : Int), 319999⟩, ⟨(544351173 : Int), 39999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 63999⟩, ⟨(22912609 : Int), 39999999⟩]
  sq := ![(⟨⟨(14756031621 : Int), 3999999999⟩, ⟨(3689007905251 : Int), 999999999999⟩⟩, ⟨⟨(3610535154239 : Int), 999999999999⟩, ⟨(941461448693 : Int), 249999999999⟩⟩), (⟨⟨(3864651302187 : Int), 999999999999⟩, ⟨(966162825547 : Int), 249999999999⟩⟩, ⟨⟨(119176185779 : Int), 31249999999⟩, ⟨(3915000000001 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell2.leafB ⟨79, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L634
namespace L1351
def p : Ps45 where
  lo := CT755Cell6.leafLo ⟨101, by decide⟩
  hi := CT755Cell6.leafHi ⟨101, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8912824029 : Int), 639999999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨101, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L1351
namespace L1357
def p : Ps45 where
  lo := CT755Cell6.leafLo ⟨107, by decide⟩
  hi := CT755Cell6.leafHi ⟨107, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8912824029 : Int), 639999999⟩, ⟨(3149917 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 63999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨107, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L1357
namespace L1360
def p : Ps45 where
  lo := CT755Cell6.leafLo ⟨110, by decide⟩
  hi := CT755Cell6.leafHi ⟨110, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8912824029 : Int), 639999999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨110, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L1360
namespace L1366
def p : Ps45 where
  lo := CT755Cell6.leafLo ⟨116, by decide⟩
  hi := CT755Cell6.leafHi ⟨116, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8912824029 : Int), 639999999⟩, ⟨(3149917 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 63999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨116, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L1366
namespace L1417
def p : Ps45 where
  lo := CT755Cell7.leafLo ⟨0, by decide⟩
  hi := CT755Cell7.leafHi ⟨0, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(3651287 : Int), 319999⟩, ⟨(4104475343 : Int), 319999999⟩, ⟨(122336679 : Int), 12799999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨0, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L1417
namespace L1421
def p : Ps45 where
  lo := CT755Cell7.leafLo ⟨4, by decide⟩
  hi := CT755Cell7.leafHi ⟨4, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(4104475343 : Int), 319999999⟩, ⟨(135071477 : Int), 12799999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨4, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L1421
namespace L1422
def p : Ps45 where
  lo := CT755Cell7.leafLo ⟨5, by decide⟩
  hi := CT755Cell7.leafHi ⟨5, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(3651287 : Int), 319999⟩, ⟨(4104475343 : Int), 319999999⟩, ⟨(122336679 : Int), 12799999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨5, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L1422
namespace L1424
def p : Ps45 where
  lo := CT755Cell7.leafLo ⟨7, by decide⟩
  hi := CT755Cell7.leafHi ⟨7, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(52755111 : Int), 5119999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨7, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L1424
namespace L1432
def p : Ps45 where
  lo := CT755Cell7.leafLo ⟨15, by decide⟩
  hi := CT755Cell7.leafHi ⟨15, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(52755111 : Int), 5119999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨15, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L1432
namespace L1434
def p : Ps45 where
  lo := CT755Cell7.leafLo ⟨17, by decide⟩
  hi := CT755Cell7.leafHi ⟨17, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(52755111 : Int), 5119999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨17, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L1434
namespace L1440
def p : Ps45 where
  lo := CT755Cell7.leafLo ⟨23, by decide⟩
  hi := CT755Cell7.leafHi ⟨23, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(52755111 : Int), 5119999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨23, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L1440
namespace L1442
def p : Ps45 where
  lo := CT755Cell7.leafLo ⟨25, by decide⟩
  hi := CT755Cell7.leafHi ⟨25, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(52755111 : Int), 5119999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨25, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L1442
namespace L1447
def p : Ps45 where
  lo := CT755Cell7.leafLo ⟨30, by decide⟩
  hi := CT755Cell7.leafHi ⟨30, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(52755111 : Int), 5119999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨30, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L1447
namespace L1453
def p : Ps45 where
  lo := CT755Cell7.leafLo ⟨36, by decide⟩
  hi := CT755Cell7.leafHi ⟨36, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(4104475343 : Int), 319999999⟩, ⟨(135071477 : Int), 12799999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨36, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L1453
namespace L1454
def p : Ps45 where
  lo := CT755Cell7.leafLo ⟨37, by decide⟩
  hi := CT755Cell7.leafHi ⟨37, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(3651287 : Int), 319999⟩, ⟨(4104475343 : Int), 319999999⟩, ⟨(122336679 : Int), 12799999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨37, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L1454
namespace L1458
def p : Ps45 where
  lo := CT755Cell7.leafLo ⟨41, by decide⟩
  hi := CT755Cell7.leafHi ⟨41, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(4104475343 : Int), 319999999⟩, ⟨(135071477 : Int), 12799999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨41, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L1458
namespace L1459
def p : Ps45 where
  lo := CT755Cell7.leafLo ⟨42, by decide⟩
  hi := CT755Cell7.leafHi ⟨42, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(3651287 : Int), 319999⟩, ⟨(4104475343 : Int), 319999999⟩, ⟨(122336679 : Int), 12799999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨42, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L1459
namespace L1473
def p : Ps45 where
  lo := CT755Cell7.leafLo ⟨56, by decide⟩
  hi := CT755Cell7.leafHi ⟨56, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(4104475343 : Int), 319999999⟩, ⟨(135071477 : Int), 12799999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨56, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L1473
namespace L1474
def p : Ps45 where
  lo := CT755Cell7.leafLo ⟨57, by decide⟩
  hi := CT755Cell7.leafHi ⟨57, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(3651287 : Int), 319999⟩, ⟨(4104475343 : Int), 319999999⟩, ⟨(122336679 : Int), 12799999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨57, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L1474
namespace L1476
def p : Ps45 where
  lo := CT755Cell7.leafLo ⟨59, by decide⟩
  hi := CT755Cell7.leafHi ⟨59, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(52755111 : Int), 5119999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨59, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L1476
namespace L1483
def p : Ps45 where
  lo := CT755Cell7.leafLo ⟨66, by decide⟩
  hi := CT755Cell7.leafHi ⟨66, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(52755111 : Int), 5119999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨66, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L1483
namespace L1485
def p : Ps45 where
  lo := CT755Cell7.leafLo ⟨68, by decide⟩
  hi := CT755Cell7.leafHi ⟨68, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(52755111 : Int), 5119999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨68, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L1485
namespace L1490
def p : Ps45 where
  lo := CT755Cell7.leafLo ⟨73, by decide⟩
  hi := CT755Cell7.leafHi ⟨73, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(52755111 : Int), 5119999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨73, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L1490
namespace L1492
def p : Ps45 where
  lo := CT755Cell7.leafLo ⟨75, by decide⟩
  hi := CT755Cell7.leafHi ⟨75, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(52755111 : Int), 5119999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨75, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L1492
namespace L1498
def p : Ps45 where
  lo := CT755Cell7.leafLo ⟨81, by decide⟩
  hi := CT755Cell7.leafHi ⟨81, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(52755111 : Int), 5119999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨81, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L1498
namespace L1504
def p : Ps45 where
  lo := CT755Cell7.leafLo ⟨87, by decide⟩
  hi := CT755Cell7.leafHi ⟨87, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(4104475343 : Int), 319999999⟩, ⟨(135071477 : Int), 12799999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨87, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx
end L1504
end

end P2Ls45B0
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
