/-
P2Ls56B0 — lane `t11-222-srccompact-w1` (2026-12-07).

Branch `s56` leaf batch 0: 150 leaves (global indices 1–1052), cells [0, 2, 3, 4].
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Templates
import Kepler.Text.TaylorCert.PackedToNLI6LeafKitK
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT0
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT2
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT3
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT4

namespace Kepler.Text.TaylorSecond.NLI6.T11Pilot755
namespace P2Ls56B0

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

namespace L1
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨1, by decide⟩
  hi := CT755Cell0.leafHi ⟨1, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(3651287 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 63999⟩]
  sq := ![(⟨⟨(19214857647 : Int), 6249999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩), (⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨1, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L1
namespace L3
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨3, by decide⟩
  hi := CT755Cell0.leafHi ⟨3, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩), (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨3, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L3
namespace L5
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨5, by decide⟩
  hi := CT755Cell0.leafHi ⟨5, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(3651287 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 63999⟩]
  sq := ![(⟨⟨(19214857647 : Int), 6249999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩), (⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨5, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L5
namespace L7
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨7, by decide⟩
  hi := CT755Cell0.leafHi ⟨7, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩), (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨7, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L7
namespace L9
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨9, by decide⟩
  hi := CT755Cell0.leafHi ⟨9, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(3651287 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 63999⟩]
  sq := ![(⟨⟨(19214857647 : Int), 6249999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩), (⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨9, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L9
namespace L11
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨11, by decide⟩
  hi := CT755Cell0.leafHi ⟨11, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩), (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨11, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L11
namespace L13
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨13, by decide⟩
  hi := CT755Cell0.leafHi ⟨13, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(3651287 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 63999⟩]
  sq := ![(⟨⟨(19214857647 : Int), 6249999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩), (⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨13, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L13
namespace L15
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨15, by decide⟩
  hi := CT755Cell0.leafHi ⟨15, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩), (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨15, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L15
namespace L17
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨17, by decide⟩
  hi := CT755Cell0.leafHi ⟨17, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(3651287 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 63999⟩]
  sq := ![(⟨⟨(19214857647 : Int), 6249999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩), (⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨17, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L17
namespace L19
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨19, by decide⟩
  hi := CT755Cell0.leafHi ⟨19, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩), (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨19, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L19
namespace L21
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨21, by decide⟩
  hi := CT755Cell0.leafHi ⟨21, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(3651287 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 63999⟩]
  sq := ![(⟨⟨(19214857647 : Int), 6249999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩), (⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨21, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L21
namespace L23
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨23, by decide⟩
  hi := CT755Cell0.leafHi ⟨23, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩), (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨23, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L23
namespace L25
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨25, by decide⟩
  hi := CT755Cell0.leafHi ⟨25, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(3651287 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 63999⟩]
  sq := ![(⟨⟨(19214857647 : Int), 6249999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩), (⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨25, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L25
namespace L27
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨27, by decide⟩
  hi := CT755Cell0.leafHi ⟨27, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩), (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨27, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L27
namespace L29
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨29, by decide⟩
  hi := CT755Cell0.leafHi ⟨29, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(3651287 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 63999⟩]
  sq := ![(⟨⟨(19214857647 : Int), 6249999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩), (⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨29, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L29
namespace L31
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨31, by decide⟩
  hi := CT755Cell0.leafHi ⟨31, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩), (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨31, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L31
namespace L47
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨47, by decide⟩
  hi := CT755Cell0.leafHi ⟨47, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(15858573 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨47, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L47
namespace L49
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨49, by decide⟩
  hi := CT755Cell0.leafHi ⟨49, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(15858573 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨49, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L49
namespace L51
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨51, by decide⟩
  hi := CT755Cell0.leafHi ⟨51, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(15858573 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨51, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L51
namespace L53
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨53, by decide⟩
  hi := CT755Cell0.leafHi ⟨53, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(15858573 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨53, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L53
namespace L56
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨56, by decide⟩
  hi := CT755Cell0.leafHi ⟨56, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(15858573 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨56, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L56
namespace L58
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨58, by decide⟩
  hi := CT755Cell0.leafHi ⟨58, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(15858573 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨58, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L58
namespace L60
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨60, by decide⟩
  hi := CT755Cell0.leafHi ⟨60, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(15858573 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨60, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L60
namespace L62
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨62, by decide⟩
  hi := CT755Cell0.leafHi ⟨62, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(15858573 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨62, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L62
namespace L95
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨95, by decide⟩
  hi := CT755Cell0.leafHi ⟨95, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15858573 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨95, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L95
namespace L97
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨97, by decide⟩
  hi := CT755Cell0.leafHi ⟨97, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15858573 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨97, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L97
namespace L99
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨99, by decide⟩
  hi := CT755Cell0.leafHi ⟨99, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(15858573 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨99, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L99
namespace L102
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨102, by decide⟩
  hi := CT755Cell0.leafHi ⟨102, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15858573 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨102, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L102
namespace L104
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨104, by decide⟩
  hi := CT755Cell0.leafHi ⟨104, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15858573 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨104, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L104
namespace L107
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨107, by decide⟩
  hi := CT755Cell0.leafHi ⟨107, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15858573 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨107, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L107
namespace L110
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨110, by decide⟩
  hi := CT755Cell0.leafHi ⟨110, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(15858573 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨110, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L110
namespace L112
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨112, by decide⟩
  hi := CT755Cell0.leafHi ⟨112, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(15858573 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨112, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L112
namespace L144
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨144, by decide⟩
  hi := CT755Cell0.leafHi ⟨144, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(15858573 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨144, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L144
namespace L146
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨146, by decide⟩
  hi := CT755Cell0.leafHi ⟨146, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(15858573 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨146, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L146
namespace L240
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨240, by decide⟩
  hi := CT755Cell0.leafHi ⟨240, by decide⟩
  cq := ![⟨(6469 : Int), 1249⟩, ⟨(6469 : Int), 1249⟩, ⟨(6469 : Int), 1249⟩, ⟨(4152657 : Int), 319999⟩, ⟨(3149917 : Int), 319999⟩, ⟨(2201671 : Int), 159999⟩]
  wq := ![⟨(1469 : Int), 1249⟩, ⟨(1469 : Int), 1249⟩, ⟨(1469 : Int), 1249⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 31999⟩]
  sq := ![(⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩), (⟨⟨(3709507211207 : Int), 999999999999⟩, ⟨(463688401401 : Int), 124999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(3915000000001 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨240, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L240
namespace L241
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨241, by decide⟩
  hi := CT755Cell0.leafHi ⟨241, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(4152657 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 63999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(900591927741 : Int), 249999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(463688401401 : Int), 124999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨241, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L241
namespace L244
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨244, by decide⟩
  hi := CT755Cell0.leafHi ⟨244, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8555999 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(457041239207 : Int), 124999999999⟩, ⟨(3656329913657 : Int), 999999999999⟩⟩, ⟨⟨(900591927741 : Int), 249999999999⟩, ⟨(463688401401 : Int), 124999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨244, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L244
namespace L246
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨246, by decide⟩
  hi := CT755Cell0.leafHi ⟨246, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(4152657 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 63999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(900591927741 : Int), 249999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(463688401401 : Int), 124999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨246, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L246
namespace L249
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨249, by decide⟩
  hi := CT755Cell0.leafHi ⟨249, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8555999 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(457041239207 : Int), 124999999999⟩, ⟨(3656329913657 : Int), 999999999999⟩⟩, ⟨⟨(900591927741 : Int), 249999999999⟩, ⟨(463688401401 : Int), 124999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨249, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L249
namespace L250
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨250, by decide⟩
  hi := CT755Cell0.leafHi ⟨250, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(8555999 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(4152657 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 63999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(900591927741 : Int), 249999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(463688401401 : Int), 124999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨250, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L250
namespace L253
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨253, by decide⟩
  hi := CT755Cell0.leafHi ⟨253, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(8555999 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8555999 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(457041239207 : Int), 124999999999⟩, ⟨(3656329913657 : Int), 999999999999⟩⟩, ⟨⟨(900591927741 : Int), 249999999999⟩, ⟨(463688401401 : Int), 124999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨253, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L253
namespace L254
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨254, by decide⟩
  hi := CT755Cell0.leafHi ⟨254, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(4152657 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 63999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(900591927741 : Int), 249999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(463688401401 : Int), 124999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨254, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L254
namespace L257
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨257, by decide⟩
  hi := CT755Cell0.leafHi ⟨257, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15858573 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩), (⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(3547584785809 : Int), 999999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨257, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L257
namespace L259
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨259, by decide⟩
  hi := CT755Cell0.leafHi ⟨259, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(16359943 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩), (⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(3547584785809 : Int), 999999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨259, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L259
namespace L262
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨262, by decide⟩
  hi := CT755Cell0.leafHi ⟨262, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15858573 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩), (⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(3547584785809 : Int), 999999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨262, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L262
namespace L265
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨265, by decide⟩
  hi := CT755Cell0.leafHi ⟨265, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15858573 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(16359943 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(1787540591759 : Int), 499999999999⟩, ⟨(3575081183519 : Int), 999999999999⟩⟩, ⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨265, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L265
namespace L267
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨267, by decide⟩
  hi := CT755Cell0.leafHi ⟨267, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(15858573 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩), (⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(3547584785809 : Int), 999999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨267, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L267
namespace L270
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨270, by decide⟩
  hi := CT755Cell0.leafHi ⟨270, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15858573 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩), (⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(3547584785809 : Int), 999999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨270, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L270
namespace L272
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨272, by decide⟩
  hi := CT755Cell0.leafHi ⟨272, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(16359943 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩), (⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(3547584785809 : Int), 999999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨272, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L272
namespace L274
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨274, by decide⟩
  hi := CT755Cell0.leafHi ⟨274, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(16359943 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(16359943 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(1787540591759 : Int), 499999999999⟩, ⟨(3575081183519 : Int), 999999999999⟩⟩, ⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨274, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L274
namespace L275
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨275, by decide⟩
  hi := CT755Cell0.leafHi ⟨275, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8555999 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(457041239207 : Int), 124999999999⟩, ⟨(3656329913657 : Int), 999999999999⟩⟩, ⟨⟨(900591927741 : Int), 249999999999⟩, ⟨(463688401401 : Int), 124999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨275, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L275
namespace L276
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨276, by decide⟩
  hi := CT755Cell0.leafHi ⟨276, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(8555999 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(4152657 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 63999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(900591927741 : Int), 249999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(463688401401 : Int), 124999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨276, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L276
namespace L281
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨281, by decide⟩
  hi := CT755Cell0.leafHi ⟨281, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(8555999 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8555999 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(457041239207 : Int), 124999999999⟩, ⟨(3656329913657 : Int), 999999999999⟩⟩, ⟨⟨(900591927741 : Int), 249999999999⟩, ⟨(463688401401 : Int), 124999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨281, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L281
namespace L282
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨282, by decide⟩
  hi := CT755Cell0.leafHi ⟨282, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(4152657 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 63999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(900591927741 : Int), 249999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(463688401401 : Int), 124999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨282, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L282
namespace L284
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨284, by decide⟩
  hi := CT755Cell0.leafHi ⟨284, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(15858573 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩), (⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(3547584785809 : Int), 999999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨284, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L284
namespace L286
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨286, by decide⟩
  hi := CT755Cell0.leafHi ⟨286, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(15858573 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(16359943 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(1787540591759 : Int), 499999999999⟩, ⟨(3575081183519 : Int), 999999999999⟩⟩, ⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨286, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L286
namespace L287
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨287, by decide⟩
  hi := CT755Cell0.leafHi ⟨287, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(16359943 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩), (⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(3547584785809 : Int), 999999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨287, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L287
namespace L289
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨289, by decide⟩
  hi := CT755Cell0.leafHi ⟨289, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(16359943 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(16359943 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(1787540591759 : Int), 499999999999⟩, ⟨(3575081183519 : Int), 999999999999⟩⟩, ⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨289, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L289
namespace L291
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨291, by decide⟩
  hi := CT755Cell0.leafHi ⟨291, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(15858573 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩), (⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(3547584785809 : Int), 999999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨291, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L291
namespace L293
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨293, by decide⟩
  hi := CT755Cell0.leafHi ⟨293, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(16359943 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩), (⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(3547584785809 : Int), 999999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨293, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L293
namespace L295
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨295, by decide⟩
  hi := CT755Cell0.leafHi ⟨295, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(16359943 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(16359943 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(1787540591759 : Int), 499999999999⟩, ⟨(3575081183519 : Int), 999999999999⟩⟩, ⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨295, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L295
namespace L299
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨299, by decide⟩
  hi := CT755Cell0.leafHi ⟨299, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8555999 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(457041239207 : Int), 124999999999⟩, ⟨(3656329913657 : Int), 999999999999⟩⟩, ⟨⟨(900591927741 : Int), 249999999999⟩, ⟨(463688401401 : Int), 124999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨299, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L299
namespace L300
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨300, by decide⟩
  hi := CT755Cell0.leafHi ⟨300, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(8555999 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(4152657 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 63999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(900591927741 : Int), 249999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(463688401401 : Int), 124999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨300, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L300
namespace L302
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨302, by decide⟩
  hi := CT755Cell0.leafHi ⟨302, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(16861313 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩), (⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(3547584785809 : Int), 999999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨302, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L302
namespace L304
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨304, by decide⟩
  hi := CT755Cell0.leafHi ⟨304, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(16861313 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(16359943 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(1787540591759 : Int), 499999999999⟩, ⟨(3575081183519 : Int), 999999999999⟩⟩, ⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨304, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L304
namespace L312
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨312, by decide⟩
  hi := CT755Cell0.leafHi ⟨312, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(8555999 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8555999 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(457041239207 : Int), 124999999999⟩, ⟨(3656329913657 : Int), 999999999999⟩⟩, ⟨⟨(900591927741 : Int), 249999999999⟩, ⟨(463688401401 : Int), 124999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨312, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L312
namespace L313
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨313, by decide⟩
  hi := CT755Cell0.leafHi ⟨313, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(4152657 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 63999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(900591927741 : Int), 249999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(463688401401 : Int), 124999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨313, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L313
namespace L318
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨318, by decide⟩
  hi := CT755Cell0.leafHi ⟨318, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8555999 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(457041239207 : Int), 124999999999⟩, ⟨(3656329913657 : Int), 999999999999⟩⟩, ⟨⟨(900591927741 : Int), 249999999999⟩, ⟨(463688401401 : Int), 124999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨318, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L318
namespace L320
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨320, by decide⟩
  hi := CT755Cell0.leafHi ⟨320, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(4152657 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 63999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(900591927741 : Int), 249999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(463688401401 : Int), 124999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨320, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L320
namespace L322
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨322, by decide⟩
  hi := CT755Cell0.leafHi ⟨322, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(15858573 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩), (⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(3547584785809 : Int), 999999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨322, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L322
namespace L331
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨331, by decide⟩
  hi := CT755Cell0.leafHi ⟨331, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8555999 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(457041239207 : Int), 124999999999⟩, ⟨(3656329913657 : Int), 999999999999⟩⟩, ⟨⟨(900591927741 : Int), 249999999999⟩, ⟨(463688401401 : Int), 124999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨331, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L331
namespace L332
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨332, by decide⟩
  hi := CT755Cell0.leafHi ⟨332, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(8555999 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(4152657 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 63999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(900591927741 : Int), 249999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(463688401401 : Int), 124999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨332, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L332
namespace L337
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨337, by decide⟩
  hi := CT755Cell0.leafHi ⟨337, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(8555999 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8555999 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(457041239207 : Int), 124999999999⟩, ⟨(3656329913657 : Int), 999999999999⟩⟩, ⟨⟨(900591927741 : Int), 249999999999⟩, ⟨(463688401401 : Int), 124999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨337, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L337
namespace L338
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨338, by decide⟩
  hi := CT755Cell0.leafHi ⟨338, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(4152657 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 63999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(900591927741 : Int), 249999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(463688401401 : Int), 124999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨338, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L338
namespace L340
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨340, by decide⟩
  hi := CT755Cell0.leafHi ⟨340, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15858573 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩), (⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(3547584785809 : Int), 999999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨340, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L340
namespace L343
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨343, by decide⟩
  hi := CT755Cell0.leafHi ⟨343, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(15858573 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩), (⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(3547584785809 : Int), 999999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨343, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L343
namespace L345
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨345, by decide⟩
  hi := CT755Cell0.leafHi ⟨345, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(15858573 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(16359943 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(1787540591759 : Int), 499999999999⟩, ⟨(3575081183519 : Int), 999999999999⟩⟩, ⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨345, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L345
namespace L352
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨352, by decide⟩
  hi := CT755Cell0.leafHi ⟨352, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8555999 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(457041239207 : Int), 124999999999⟩, ⟨(3656329913657 : Int), 999999999999⟩⟩, ⟨⟨(900591927741 : Int), 249999999999⟩, ⟨(463688401401 : Int), 124999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨352, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L352
namespace L353
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨353, by decide⟩
  hi := CT755Cell0.leafHi ⟨353, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(8555999 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(4152657 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 63999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(900591927741 : Int), 249999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(463688401401 : Int), 124999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨353, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L353
namespace L358
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨358, by decide⟩
  hi := CT755Cell0.leafHi ⟨358, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(8555999 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8555999 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(457041239207 : Int), 124999999999⟩, ⟨(3656329913657 : Int), 999999999999⟩⟩, ⟨⟨(900591927741 : Int), 249999999999⟩, ⟨(463688401401 : Int), 124999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨358, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L358
namespace L359
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨359, by decide⟩
  hi := CT755Cell0.leafHi ⟨359, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(4152657 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 63999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(900591927741 : Int), 249999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(463688401401 : Int), 124999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨359, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L359
namespace L365
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨365, by decide⟩
  hi := CT755Cell0.leafHi ⟨365, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8555999 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(457041239207 : Int), 124999999999⟩, ⟨(3656329913657 : Int), 999999999999⟩⟩, ⟨⟨(900591927741 : Int), 249999999999⟩, ⟨(463688401401 : Int), 124999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨365, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L365
namespace L366
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨366, by decide⟩
  hi := CT755Cell0.leafHi ⟨366, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(8555999 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(4152657 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 63999⟩]
  sq := ![(⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩), (⟨⟨(900591927741 : Int), 249999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(463688401401 : Int), 124999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨366, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L366
namespace L374
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨374, by decide⟩
  hi := CT755Cell0.leafHi ⟨374, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(8555999 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8555999 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(457041239207 : Int), 124999999999⟩, ⟨(3656329913657 : Int), 999999999999⟩⟩, ⟨⟨(900591927741 : Int), 249999999999⟩, ⟨(463688401401 : Int), 124999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨374, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L374
namespace L375
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨375, by decide⟩
  hi := CT755Cell0.leafHi ⟨375, by decide⟩
  cq := ![⟨(6469 : Int), 1249⟩, ⟨(6469 : Int), 1249⟩, ⟨(6469 : Int), 1249⟩, ⟨(4152657 : Int), 319999⟩, ⟨(3651287 : Int), 319999⟩, ⟨(4654027 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 1249⟩, ⟨(1469 : Int), 1249⟩, ⟨(1469 : Int), 1249⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 63999⟩]
  sq := ![(⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(119176185779 : Int), 31249999999⟩, ⟨(3813637944929 : Int), 999999999999⟩⟩, ⟨⟨(3709507211207 : Int), 999999999999⟩, ⟨(3915000000001 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨375, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L375
namespace L376
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨376, by decide⟩
  hi := CT755Cell0.leafHi ⟨376, by decide⟩
  cq := ![⟨(6469 : Int), 1249⟩, ⟨(6469 : Int), 1249⟩, ⟨(6469 : Int), 1249⟩, ⟨(4654027 : Int), 319999⟩, ⟨(3149917 : Int), 319999⟩, ⟨(2201671 : Int), 159999⟩]
  wq := ![⟨(1469 : Int), 1249⟩, ⟨(1469 : Int), 1249⟩, ⟨(1469 : Int), 1249⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 31999⟩]
  sq := ![(⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩), (⟨⟨(3709507211207 : Int), 999999999999⟩, ⟨(463688401401 : Int), 124999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(3915000000001 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨376, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L376
namespace L385
def p : Ps56 where
  lo := CT755Cell0.leafLo ⟨385, by decide⟩
  hi := CT755Cell0.leafHi ⟨385, by decide⟩
  cq := ![⟨(6469 : Int), 1249⟩, ⟨(6469 : Int), 1249⟩, ⟨(6469 : Int), 1249⟩, ⟨(4654027 : Int), 319999⟩, ⟨(3651287 : Int), 319999⟩, ⟨(4654027 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 1249⟩, ⟨(1469 : Int), 1249⟩, ⟨(1469 : Int), 1249⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 63999⟩]
  sq := ![(⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩), (⟨⟨(119176185779 : Int), 31249999999⟩, ⟨(3813637944929 : Int), 999999999999⟩⟩, ⟨⟨(3709507211207 : Int), 999999999999⟩, ⟨(3915000000001 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨385, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L385
namespace L556
def p : Ps56 where
  lo := CT755Cell2.leafLo ⟨1, by decide⟩
  hi := CT755Cell2.leafHi ⟨1, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(544351173 : Int), 39999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(22912609 : Int), 39999999⟩]
  sq := ![(⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(3547584785809 : Int), 999999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩), (⟨⟨(14756031621 : Int), 3999999999⟩, ⟨(3689007905251 : Int), 999999999999⟩⟩, ⟨⟨(3610535154239 : Int), 999999999999⟩, ⟨(941461448693 : Int), 249999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell2.leafB ⟨1, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L556
namespace L558
def p : Ps56 where
  lo := CT755Cell2.leafLo ⟨3, by decide⟩
  hi := CT755Cell2.leafHi ⟨3, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(8555999 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(544351173 : Int), 39999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(22912609 : Int), 39999999⟩]
  sq := ![(⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(3547584785809 : Int), 999999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩), (⟨⟨(14756031621 : Int), 3999999999⟩, ⟨(3689007905251 : Int), 999999999999⟩⟩, ⟨⟨(3610535154239 : Int), 999999999999⟩, ⟨(941461448693 : Int), 249999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell2.leafB ⟨3, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L558
namespace L560
def p : Ps56 where
  lo := CT755Cell2.leafLo ⟨5, by decide⟩
  hi := CT755Cell2.leafHi ⟨5, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(4152657 : Int), 319999⟩, ⟨(4152657 : Int), 319999⟩, ⟨(590176391 : Int), 39999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 63999⟩, ⟨(22912609 : Int), 39999999⟩]
  sq := ![(⟨⟨(900591927741 : Int), 249999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(463688401401 : Int), 124999999999⟩⟩), (⟨⟨(960286733709 : Int), 249999999999⟩, ⟨(3841146934837 : Int), 999999999999⟩⟩, ⟨⟨(3765845794771 : Int), 999999999999⟩, ⟨(3915000000001 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell2.leafB ⟨5, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L560
namespace L561
def p : Ps56 where
  lo := CT755Cell2.leafLo ⟨6, by decide⟩
  hi := CT755Cell2.leafHi ⟨6, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(544351173 : Int), 39999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(22912609 : Int), 39999999⟩]
  sq := ![(⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(3547584785809 : Int), 999999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩), (⟨⟨(14756031621 : Int), 3999999999⟩, ⟨(3689007905251 : Int), 999999999999⟩⟩, ⟨⟨(3610535154239 : Int), 999999999999⟩, ⟨(941461448693 : Int), 249999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell2.leafB ⟨6, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L561
namespace L564
def p : Ps56 where
  lo := CT755Cell2.leafLo ⟨9, by decide⟩
  hi := CT755Cell2.leafHi ⟨9, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(8555999 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(544351173 : Int), 39999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(22912609 : Int), 39999999⟩]
  sq := ![(⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(3547584785809 : Int), 999999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩), (⟨⟨(14756031621 : Int), 3999999999⟩, ⟨(3689007905251 : Int), 999999999999⟩⟩, ⟨⟨(3610535154239 : Int), 999999999999⟩, ⟨(941461448693 : Int), 249999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell2.leafB ⟨9, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L564
namespace L567
def p : Ps56 where
  lo := CT755Cell2.leafLo ⟨12, by decide⟩
  hi := CT755Cell2.leafHi ⟨12, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(4152657 : Int), 319999⟩, ⟨(4152657 : Int), 319999⟩, ⟨(590176391 : Int), 39999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 63999⟩, ⟨(22912609 : Int), 39999999⟩]
  sq := ![(⟨⟨(900591927741 : Int), 249999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(463688401401 : Int), 124999999999⟩⟩), (⟨⟨(960286733709 : Int), 249999999999⟩, ⟨(3841146934837 : Int), 999999999999⟩⟩, ⟨⟨(3765845794771 : Int), 999999999999⟩, ⟨(3915000000001 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell2.leafB ⟨12, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L567
namespace L568
def p : Ps56 where
  lo := CT755Cell2.leafLo ⟨13, by decide⟩
  hi := CT755Cell2.leafHi ⟨13, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(544351173 : Int), 39999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(22912609 : Int), 39999999⟩]
  sq := ![(⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(3547584785809 : Int), 999999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩), (⟨⟨(14756031621 : Int), 3999999999⟩, ⟨(3689007905251 : Int), 999999999999⟩⟩, ⟨⟨(3610535154239 : Int), 999999999999⟩, ⟨(941461448693 : Int), 249999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell2.leafB ⟨13, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L568
namespace L572
def p : Ps56 where
  lo := CT755Cell2.leafLo ⟨17, by decide⟩
  hi := CT755Cell2.leafHi ⟨17, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(4152657 : Int), 319999⟩, ⟨(4152657 : Int), 319999⟩, ⟨(590176391 : Int), 39999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 63999⟩, ⟨(22912609 : Int), 39999999⟩]
  sq := ![(⟨⟨(900591927741 : Int), 249999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(463688401401 : Int), 124999999999⟩⟩), (⟨⟨(960286733709 : Int), 249999999999⟩, ⟨(3841146934837 : Int), 999999999999⟩⟩, ⟨⟨(3765845794771 : Int), 999999999999⟩, ⟨(3915000000001 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell2.leafB ⟨17, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L572
namespace L573
def p : Ps56 where
  lo := CT755Cell2.leafLo ⟨18, by decide⟩
  hi := CT755Cell2.leafHi ⟨18, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(544351173 : Int), 39999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(22912609 : Int), 39999999⟩]
  sq := ![(⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(3547584785809 : Int), 999999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩), (⟨⟨(14756031621 : Int), 3999999999⟩, ⟨(3689007905251 : Int), 999999999999⟩⟩, ⟨⟨(3610535154239 : Int), 999999999999⟩, ⟨(941461448693 : Int), 249999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell2.leafB ⟨18, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L573
namespace L576
def p : Ps56 where
  lo := CT755Cell2.leafLo ⟨21, by decide⟩
  hi := CT755Cell2.leafHi ⟨21, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(8555999 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(544351173 : Int), 39999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(22912609 : Int), 39999999⟩]
  sq := ![(⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(3547584785809 : Int), 999999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩), (⟨⟨(14756031621 : Int), 3999999999⟩, ⟨(3689007905251 : Int), 999999999999⟩⟩, ⟨⟨(3610535154239 : Int), 999999999999⟩, ⟨(941461448693 : Int), 249999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell2.leafB ⟨21, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L576
namespace L579
def p : Ps56 where
  lo := CT755Cell2.leafLo ⟨24, by decide⟩
  hi := CT755Cell2.leafHi ⟨24, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(4152657 : Int), 319999⟩, ⟨(4152657 : Int), 319999⟩, ⟨(590176391 : Int), 39999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 63999⟩, ⟨(22912609 : Int), 39999999⟩]
  sq := ![(⟨⟨(900591927741 : Int), 249999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(463688401401 : Int), 124999999999⟩⟩), (⟨⟨(960286733709 : Int), 249999999999⟩, ⟨(3841146934837 : Int), 999999999999⟩⟩, ⟨⟨(3765845794771 : Int), 999999999999⟩, ⟨(3915000000001 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell2.leafB ⟨24, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L579
namespace L580
def p : Ps56 where
  lo := CT755Cell2.leafLo ⟨25, by decide⟩
  hi := CT755Cell2.leafHi ⟨25, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(544351173 : Int), 39999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(22912609 : Int), 39999999⟩]
  sq := ![(⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(3547584785809 : Int), 999999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩), (⟨⟨(14756031621 : Int), 3999999999⟩, ⟨(3689007905251 : Int), 999999999999⟩⟩, ⟨⟨(3610535154239 : Int), 999999999999⟩, ⟨(941461448693 : Int), 249999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell2.leafB ⟨25, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L580
namespace L583
def p : Ps56 where
  lo := CT755Cell2.leafLo ⟨28, by decide⟩
  hi := CT755Cell2.leafHi ⟨28, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(8555999 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(544351173 : Int), 39999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(22912609 : Int), 39999999⟩]
  sq := ![(⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(3547584785809 : Int), 999999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩), (⟨⟨(14756031621 : Int), 3999999999⟩, ⟨(3689007905251 : Int), 999999999999⟩⟩, ⟨⟨(3610535154239 : Int), 999999999999⟩, ⟨(941461448693 : Int), 249999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell2.leafB ⟨28, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L583
namespace L586
def p : Ps56 where
  lo := CT755Cell2.leafLo ⟨31, by decide⟩
  hi := CT755Cell2.leafHi ⟨31, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(4152657 : Int), 319999⟩, ⟨(4152657 : Int), 319999⟩, ⟨(590176391 : Int), 39999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 63999⟩, ⟨(22912609 : Int), 39999999⟩]
  sq := ![(⟨⟨(900591927741 : Int), 249999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(463688401401 : Int), 124999999999⟩⟩), (⟨⟨(960286733709 : Int), 249999999999⟩, ⟨(3841146934837 : Int), 999999999999⟩⟩, ⟨⟨(3765845794771 : Int), 999999999999⟩, ⟨(3915000000001 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell2.leafB ⟨31, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L586
namespace L587
def p : Ps56 where
  lo := CT755Cell2.leafLo ⟨32, by decide⟩
  hi := CT755Cell2.leafHi ⟨32, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(544351173 : Int), 39999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(22912609 : Int), 39999999⟩]
  sq := ![(⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(3547584785809 : Int), 999999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩), (⟨⟨(14756031621 : Int), 3999999999⟩, ⟨(3689007905251 : Int), 999999999999⟩⟩, ⟨⟨(3610535154239 : Int), 999999999999⟩, ⟨(941461448693 : Int), 249999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell2.leafB ⟨32, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L587
namespace L596
def p : Ps56 where
  lo := CT755Cell2.leafLo ⟨41, by decide⟩
  hi := CT755Cell2.leafHi ⟨41, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(8555999 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(544351173 : Int), 39999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(22912609 : Int), 39999999⟩]
  sq := ![(⟨⟨(221724049113 : Int), 62499999999⟩, ⟨(3547584785809 : Int), 999999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩), (⟨⟨(14756031621 : Int), 3999999999⟩, ⟨(3689007905251 : Int), 999999999999⟩⟩, ⟨⟨(3610535154239 : Int), 999999999999⟩, ⟨(941461448693 : Int), 249999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell2.leafB ⟨41, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L596
namespace L606
def p : Ps56 where
  lo := CT755Cell2.leafLo ⟨51, by decide⟩
  hi := CT755Cell2.leafHi ⟨51, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(4152657 : Int), 319999⟩, ⟨(4152657 : Int), 319999⟩, ⟨(590176391 : Int), 39999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 63999⟩, ⟨(22912609 : Int), 39999999⟩]
  sq := ![(⟨⟨(900591927741 : Int), 249999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(463688401401 : Int), 124999999999⟩⟩), (⟨⟨(960286733709 : Int), 249999999999⟩, ⟨(3841146934837 : Int), 999999999999⟩⟩, ⟨⟨(3765845794771 : Int), 999999999999⟩, ⟨(3915000000001 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell2.leafB ⟨51, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L606
namespace L624
def p : Ps56 where
  lo := CT755Cell2.leafLo ⟨69, by decide⟩
  hi := CT755Cell2.leafHi ⟨69, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(4654027 : Int), 319999⟩, ⟨(4152657 : Int), 319999⟩, ⟨(590176391 : Int), 39999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 63999⟩, ⟨(22912609 : Int), 39999999⟩]
  sq := ![(⟨⟨(900591927741 : Int), 249999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(463688401401 : Int), 124999999999⟩⟩), (⟨⟨(960286733709 : Int), 249999999999⟩, ⟨(3841146934837 : Int), 999999999999⟩⟩, ⟨⟨(3765845794771 : Int), 999999999999⟩, ⟨(3915000000001 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell2.leafB ⟨69, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L624
namespace L629
def p : Ps56 where
  lo := CT755Cell2.leafLo ⟨74, by decide⟩
  hi := CT755Cell2.leafHi ⟨74, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(4654027 : Int), 319999⟩, ⟨(4152657 : Int), 319999⟩, ⟨(590176391 : Int), 39999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 63999⟩, ⟨(22912609 : Int), 39999999⟩]
  sq := ![(⟨⟨(900591927741 : Int), 249999999999⟩, ⟨(720473542193 : Int), 199999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(463688401401 : Int), 124999999999⟩⟩), (⟨⟨(960286733709 : Int), 249999999999⟩, ⟨(3841146934837 : Int), 999999999999⟩⟩, ⟨⟨(3765845794771 : Int), 999999999999⟩, ⟨(3915000000001 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell2.leafB ⟨74, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L629
namespace L756
def p : Ps56 where
  lo := CT755Cell3.leafLo ⟨120, by decide⟩
  hi := CT755Cell3.leafHi ⟨120, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(9558739 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3686458727559 : Int), 999999999999⟩, ⟨(92161468189 : Int), 24999999999⟩⟩, ⟨⟨(3607061906871 : Int), 999999999999⟩, ⟨(235261326607 : Int), 62499999999⟩⟩), (⟨⟨(3864651302187 : Int), 999999999999⟩, ⟨(966162825547 : Int), 249999999999⟩⟩, ⟨⟨(119176185779 : Int), 31249999999⟩, ⟨(3915000000001 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨120, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L756
namespace L758
def p : Ps56 where
  lo := CT755Cell3.leafLo ⟨122, by decide⟩
  hi := CT755Cell3.leafHi ⟨122, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(9558739 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3686458727559 : Int), 999999999999⟩, ⟨(92161468189 : Int), 24999999999⟩⟩, ⟨⟨(3607061906871 : Int), 999999999999⟩, ⟨(235261326607 : Int), 62499999999⟩⟩), (⟨⟨(3864651302187 : Int), 999999999999⟩, ⟨(966162825547 : Int), 249999999999⟩⟩, ⟨⟨(119176185779 : Int), 31249999999⟩, ⟨(3915000000001 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨122, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L758
namespace L761
def p : Ps56 where
  lo := CT755Cell3.leafLo ⟨125, by decide⟩
  hi := CT755Cell3.leafHi ⟨125, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(9558739 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3686458727559 : Int), 999999999999⟩, ⟨(92161468189 : Int), 24999999999⟩⟩, ⟨⟨(3607061906871 : Int), 999999999999⟩, ⟨(235261326607 : Int), 62499999999⟩⟩), (⟨⟨(3864651302187 : Int), 999999999999⟩, ⟨(966162825547 : Int), 249999999999⟩⟩, ⟨⟨(119176185779 : Int), 31249999999⟩, ⟨(3915000000001 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨125, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L761
namespace L763
def p : Ps56 where
  lo := CT755Cell3.leafLo ⟨127, by decide⟩
  hi := CT755Cell3.leafHi ⟨127, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(9558739 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3686458727559 : Int), 999999999999⟩, ⟨(92161468189 : Int), 24999999999⟩⟩, ⟨⟨(3607061906871 : Int), 999999999999⟩, ⟨(235261326607 : Int), 62499999999⟩⟩), (⟨⟨(3864651302187 : Int), 999999999999⟩, ⟨(966162825547 : Int), 249999999999⟩⟩, ⟨⟨(119176185779 : Int), 31249999999⟩, ⟨(3915000000001 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨127, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L763
namespace L894
def p : Ps56 where
  lo := CT755Cell3.leafLo ⟨258, by decide⟩
  hi := CT755Cell3.leafHi ⟨258, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(9558739 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3686458727559 : Int), 999999999999⟩, ⟨(92161468189 : Int), 24999999999⟩⟩, ⟨⟨(3607061906871 : Int), 999999999999⟩, ⟨(235261326607 : Int), 62499999999⟩⟩), (⟨⟨(3864651302187 : Int), 999999999999⟩, ⟨(966162825547 : Int), 249999999999⟩⟩, ⟨⟨(119176185779 : Int), 31249999999⟩, ⟨(3915000000001 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨258, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L894
namespace L896
def p : Ps56 where
  lo := CT755Cell3.leafLo ⟨260, by decide⟩
  hi := CT755Cell3.leafHi ⟨260, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(9558739 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3686458727559 : Int), 999999999999⟩, ⟨(92161468189 : Int), 24999999999⟩⟩, ⟨⟨(3607061906871 : Int), 999999999999⟩, ⟨(235261326607 : Int), 62499999999⟩⟩), (⟨⟨(3864651302187 : Int), 999999999999⟩, ⟨(966162825547 : Int), 249999999999⟩⟩, ⟨⟨(119176185779 : Int), 31249999999⟩, ⟨(3915000000001 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨260, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L896
namespace L899
def p : Ps56 where
  lo := CT755Cell3.leafLo ⟨263, by decide⟩
  hi := CT755Cell3.leafHi ⟨263, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(9558739 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3686458727559 : Int), 999999999999⟩, ⟨(92161468189 : Int), 24999999999⟩⟩, ⟨⟨(3607061906871 : Int), 999999999999⟩, ⟨(235261326607 : Int), 62499999999⟩⟩), (⟨⟨(3864651302187 : Int), 999999999999⟩, ⟨(966162825547 : Int), 249999999999⟩⟩, ⟨⟨(119176185779 : Int), 31249999999⟩, ⟨(3915000000001 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨263, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L899
namespace L901
def p : Ps56 where
  lo := CT755Cell3.leafLo ⟨265, by decide⟩
  hi := CT755Cell3.leafHi ⟨265, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(9558739 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3686458727559 : Int), 999999999999⟩, ⟨(92161468189 : Int), 24999999999⟩⟩, ⟨⟨(3607061906871 : Int), 999999999999⟩, ⟨(235261326607 : Int), 62499999999⟩⟩), (⟨⟨(3864651302187 : Int), 999999999999⟩, ⟨(966162825547 : Int), 249999999999⟩⟩, ⟨⟨(119176185779 : Int), 31249999999⟩, ⟨(3915000000001 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨265, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L901
namespace L906
def p : Ps56 where
  lo := CT755Cell4.leafLo ⟨3, by decide⟩
  hi := CT755Cell4.leafHi ⟨3, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(3494947839 : Int), 255999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(428821761 : Int), 1279999999⟩]
  sq := ![(⟨⟨(709993776029 : Int), 199999999999⟩, ⟨(1774984440073 : Int), 499999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(450882738359 : Int), 124999999999⟩⟩), (⟨⟨(3694880241103 : Int), 999999999999⟩, ⟨(230930015069 : Int), 62499999999⟩⟩, ⟨⟨(3649263349679 : Int), 999999999999⟩, ⟨(747988154903 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨3, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L906
namespace L909
def p : Ps56 where
  lo := CT755Cell4.leafLo ⟨6, by decide⟩
  hi := CT755Cell4.leafHi ⟨6, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(3494947839 : Int), 255999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(428821761 : Int), 1279999999⟩]
  sq := ![(⟨⟨(709993776029 : Int), 199999999999⟩, ⟨(1774984440073 : Int), 499999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(450882738359 : Int), 124999999999⟩⟩), (⟨⟨(3694880241103 : Int), 999999999999⟩, ⟨(230930015069 : Int), 62499999999⟩⟩, ⟨⟨(3649263349679 : Int), 999999999999⟩, ⟨(747988154903 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨6, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L909
namespace L914
def p : Ps56 where
  lo := CT755Cell4.leafLo ⟨11, by decide⟩
  hi := CT755Cell4.leafHi ⟨11, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(3494947839 : Int), 255999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(428821761 : Int), 1279999999⟩]
  sq := ![(⟨⟨(709993776029 : Int), 199999999999⟩, ⟨(1774984440073 : Int), 499999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(450882738359 : Int), 124999999999⟩⟩), (⟨⟨(3694880241103 : Int), 999999999999⟩, ⟨(230930015069 : Int), 62499999999⟩⟩, ⟨⟨(3649263349679 : Int), 999999999999⟩, ⟨(747988154903 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨11, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L914
namespace L919
def p : Ps56 where
  lo := CT755Cell4.leafLo ⟨16, by decide⟩
  hi := CT755Cell4.leafHi ⟨16, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(3494947839 : Int), 255999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(428821761 : Int), 1279999999⟩]
  sq := ![(⟨⟨(709993776029 : Int), 199999999999⟩, ⟨(1774984440073 : Int), 499999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(450882738359 : Int), 124999999999⟩⟩), (⟨⟨(3694880241103 : Int), 999999999999⟩, ⟨(230930015069 : Int), 62499999999⟩⟩, ⟨⟨(3649263349679 : Int), 999999999999⟩, ⟨(747988154903 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨16, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L919
namespace L922
def p : Ps56 where
  lo := CT755Cell4.leafLo ⟨19, by decide⟩
  hi := CT755Cell4.leafHi ⟨19, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(495918831 : Int), 39999999⟩, ⟨(16617095673 : Int), 1279999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 39999999⟩, ⟨(428821761 : Int), 1279999999⟩]
  sq := ![(⟨⟨(1760537614977 : Int), 499999999999⟩, ⟨(704215045991 : Int), 199999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(1774984440073 : Int), 499999999999⟩⟩), (⟨⟨(3603068968883 : Int), 999999999999⟩, ⟨(900767242221 : Int), 249999999999⟩⟩, ⟨⟨(1778137297409 : Int), 499999999999⟩, ⟨(45615791871 : Int), 12499999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨19, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L922
namespace L925
def p : Ps56 where
  lo := CT755Cell4.leafLo ⟨22, by decide⟩
  hi := CT755Cell4.leafHi ⟨22, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(3494947839 : Int), 255999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(428821761 : Int), 1279999999⟩]
  sq := ![(⟨⟨(709993776029 : Int), 199999999999⟩, ⟨(1774984440073 : Int), 499999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(450882738359 : Int), 124999999999⟩⟩), (⟨⟨(3694880241103 : Int), 999999999999⟩, ⟨(230930015069 : Int), 62499999999⟩⟩, ⟨⟨(3649263349679 : Int), 999999999999⟩, ⟨(747988154903 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨22, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L925
namespace L928
def p : Ps56 where
  lo := CT755Cell4.leafLo ⟨25, by decide⟩
  hi := CT755Cell4.leafHi ⟨25, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(495918831 : Int), 39999999⟩, ⟨(16617095673 : Int), 1279999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 39999999⟩, ⟨(428821761 : Int), 1279999999⟩]
  sq := ![(⟨⟨(1760537614977 : Int), 499999999999⟩, ⟨(704215045991 : Int), 199999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(1774984440073 : Int), 499999999999⟩⟩), (⟨⟨(3603068968883 : Int), 999999999999⟩, ⟨(900767242221 : Int), 249999999999⟩⟩, ⟨⟨(1778137297409 : Int), 499999999999⟩, ⟨(45615791871 : Int), 12499999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨25, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L928
namespace L931
def p : Ps56 where
  lo := CT755Cell4.leafLo ⟨28, by decide⟩
  hi := CT755Cell4.leafHi ⟨28, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(3494947839 : Int), 255999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(428821761 : Int), 1279999999⟩]
  sq := ![(⟨⟨(709993776029 : Int), 199999999999⟩, ⟨(1774984440073 : Int), 499999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(450882738359 : Int), 124999999999⟩⟩), (⟨⟨(3694880241103 : Int), 999999999999⟩, ⟨(230930015069 : Int), 62499999999⟩⟩, ⟨⟨(3649263349679 : Int), 999999999999⟩, ⟨(747988154903 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨28, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L931
namespace L936
def p : Ps56 where
  lo := CT755Cell4.leafLo ⟨33, by decide⟩
  hi := CT755Cell4.leafHi ⟨33, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(3494947839 : Int), 255999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(428821761 : Int), 1279999999⟩]
  sq := ![(⟨⟨(709993776029 : Int), 199999999999⟩, ⟨(1774984440073 : Int), 499999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(450882738359 : Int), 124999999999⟩⟩), (⟨⟨(3694880241103 : Int), 999999999999⟩, ⟨(230930015069 : Int), 62499999999⟩⟩, ⟨⟨(3649263349679 : Int), 999999999999⟩, ⟨(747988154903 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨33, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L936
namespace L941
def p : Ps56 where
  lo := CT755Cell4.leafLo ⟨38, by decide⟩
  hi := CT755Cell4.leafHi ⟨38, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(3494947839 : Int), 255999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(428821761 : Int), 1279999999⟩]
  sq := ![(⟨⟨(709993776029 : Int), 199999999999⟩, ⟨(1774984440073 : Int), 499999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(450882738359 : Int), 124999999999⟩⟩), (⟨⟨(3694880241103 : Int), 999999999999⟩, ⟨(230930015069 : Int), 62499999999⟩⟩, ⟨⟨(3649263349679 : Int), 999999999999⟩, ⟨(747988154903 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨38, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L941
namespace L950
def p : Ps56 where
  lo := CT755Cell4.leafLo ⟨47, by decide⟩
  hi := CT755Cell4.leafHi ⟨47, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(3494947839 : Int), 255999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(428821761 : Int), 1279999999⟩]
  sq := ![(⟨⟨(709993776029 : Int), 199999999999⟩, ⟨(1774984440073 : Int), 499999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(450882738359 : Int), 124999999999⟩⟩), (⟨⟨(3694880241103 : Int), 999999999999⟩, ⟨(230930015069 : Int), 62499999999⟩⟩, ⟨⟨(3649263349679 : Int), 999999999999⟩, ⟨(747988154903 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨47, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L950
namespace L955
def p : Ps56 where
  lo := CT755Cell4.leafLo ⟨52, by decide⟩
  hi := CT755Cell4.leafHi ⟨52, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(495918831 : Int), 39999999⟩, ⟨(16617095673 : Int), 1279999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 39999999⟩, ⟨(428821761 : Int), 1279999999⟩]
  sq := ![(⟨⟨(1760537614977 : Int), 499999999999⟩, ⟨(704215045991 : Int), 199999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(1774984440073 : Int), 499999999999⟩⟩), (⟨⟨(3603068968883 : Int), 999999999999⟩, ⟨(900767242221 : Int), 249999999999⟩⟩, ⟨⟨(1778137297409 : Int), 499999999999⟩, ⟨(45615791871 : Int), 12499999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨52, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L955
namespace L960
def p : Ps56 where
  lo := CT755Cell4.leafLo ⟨57, by decide⟩
  hi := CT755Cell4.leafHi ⟨57, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(3494947839 : Int), 255999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(428821761 : Int), 1279999999⟩]
  sq := ![(⟨⟨(709993776029 : Int), 199999999999⟩, ⟨(1774984440073 : Int), 499999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(450882738359 : Int), 124999999999⟩⟩), (⟨⟨(3694880241103 : Int), 999999999999⟩, ⟨(230930015069 : Int), 62499999999⟩⟩, ⟨⟨(3649263349679 : Int), 999999999999⟩, ⟨(747988154903 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨57, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L960
namespace L966
def p : Ps56 where
  lo := CT755Cell4.leafLo ⟨63, by decide⟩
  hi := CT755Cell4.leafHi ⟨63, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(3494947839 : Int), 255999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(428821761 : Int), 1279999999⟩]
  sq := ![(⟨⟨(709993776029 : Int), 199999999999⟩, ⟨(1774984440073 : Int), 499999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(450882738359 : Int), 124999999999⟩⟩), (⟨⟨(3694880241103 : Int), 999999999999⟩, ⟨(230930015069 : Int), 62499999999⟩⟩, ⟨⟨(3649263349679 : Int), 999999999999⟩, ⟨(747988154903 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨63, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L966
namespace L972
def p : Ps56 where
  lo := CT755Cell4.leafLo ⟨69, by decide⟩
  hi := CT755Cell4.leafHi ⟨69, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(3494947839 : Int), 255999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(428821761 : Int), 1279999999⟩]
  sq := ![(⟨⟨(709993776029 : Int), 199999999999⟩, ⟨(1774984440073 : Int), 499999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(450882738359 : Int), 124999999999⟩⟩), (⟨⟨(3694880241103 : Int), 999999999999⟩, ⟨(230930015069 : Int), 62499999999⟩⟩, ⟨⟨(3649263349679 : Int), 999999999999⟩, ⟨(747988154903 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨69, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L972
namespace L973
def p : Ps56 where
  lo := CT755Cell4.leafLo ⟨70, by decide⟩
  hi := CT755Cell4.leafHi ⟨70, by decide⟩
  cq := ![⟨(6469 : Int), 1249⟩, ⟨(6469 : Int), 1249⟩, ⟨(6469 : Int), 1249⟩, ⟨(3149917 : Int), 319999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(9380602239 : Int), 639999999⟩]
  wq := ![⟨(1469 : Int), 1249⟩, ⟨(1469 : Int), 1249⟩, ⟨(1469 : Int), 1249⟩, ⟨(50137 : Int), 63999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(428821761 : Int), 639999999⟩]
  sq := ![(⟨⟨(709993776029 : Int), 199999999999⟩, ⟨(1774984440073 : Int), 499999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(450882738359 : Int), 124999999999⟩⟩), (⟨⟨(1914235552279 : Int), 499999999999⟩, ⟨(3828471104559 : Int), 999999999999⟩⟩, ⟨⟨(1869970387257 : Int), 499999999999⟩, ⟨(3915000000001 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨70, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L973
namespace L977
def p : Ps56 where
  lo := CT755Cell4.leafLo ⟨74, by decide⟩
  hi := CT755Cell4.leafHi ⟨74, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(3494947839 : Int), 255999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(428821761 : Int), 1279999999⟩]
  sq := ![(⟨⟨(709993776029 : Int), 199999999999⟩, ⟨(1774984440073 : Int), 499999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(450882738359 : Int), 124999999999⟩⟩), (⟨⟨(3694880241103 : Int), 999999999999⟩, ⟨(230930015069 : Int), 62499999999⟩⟩, ⟨⟨(3649263349679 : Int), 999999999999⟩, ⟨(747988154903 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨74, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L977
namespace L980
def p : Ps56 where
  lo := CT755Cell4.leafLo ⟨77, by decide⟩
  hi := CT755Cell4.leafHi ⟨77, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(3494947839 : Int), 255999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(428821761 : Int), 1279999999⟩]
  sq := ![(⟨⟨(709993776029 : Int), 199999999999⟩, ⟨(1774984440073 : Int), 499999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(450882738359 : Int), 124999999999⟩⟩), (⟨⟨(3694880241103 : Int), 999999999999⟩, ⟨(230930015069 : Int), 62499999999⟩⟩, ⟨⟨(3649263349679 : Int), 999999999999⟩, ⟨(747988154903 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨77, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L980
namespace L985
def p : Ps56 where
  lo := CT755Cell4.leafLo ⟨82, by decide⟩
  hi := CT755Cell4.leafHi ⟨82, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(3494947839 : Int), 255999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(428821761 : Int), 1279999999⟩]
  sq := ![(⟨⟨(709993776029 : Int), 199999999999⟩, ⟨(1774984440073 : Int), 499999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(450882738359 : Int), 124999999999⟩⟩), (⟨⟨(3694880241103 : Int), 999999999999⟩, ⟨(230930015069 : Int), 62499999999⟩⟩, ⟨⟨(3649263349679 : Int), 999999999999⟩, ⟨(747988154903 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨82, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L985
namespace L990
def p : Ps56 where
  lo := CT755Cell4.leafLo ⟨87, by decide⟩
  hi := CT755Cell4.leafHi ⟨87, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(3494947839 : Int), 255999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(428821761 : Int), 1279999999⟩]
  sq := ![(⟨⟨(709993776029 : Int), 199999999999⟩, ⟨(1774984440073 : Int), 499999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(450882738359 : Int), 124999999999⟩⟩), (⟨⟨(3694880241103 : Int), 999999999999⟩, ⟨(230930015069 : Int), 62499999999⟩⟩, ⟨⟨(3649263349679 : Int), 999999999999⟩, ⟨(747988154903 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨87, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L990
namespace L993
def p : Ps56 where
  lo := CT755Cell4.leafLo ⟨90, by decide⟩
  hi := CT755Cell4.leafHi ⟨90, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(495918831 : Int), 39999999⟩, ⟨(16617095673 : Int), 1279999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 39999999⟩, ⟨(428821761 : Int), 1279999999⟩]
  sq := ![(⟨⟨(1760537614977 : Int), 499999999999⟩, ⟨(704215045991 : Int), 199999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(1774984440073 : Int), 499999999999⟩⟩), (⟨⟨(3603068968883 : Int), 999999999999⟩, ⟨(900767242221 : Int), 249999999999⟩⟩, ⟨⟨(1778137297409 : Int), 499999999999⟩, ⟨(45615791871 : Int), 12499999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨90, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L993
namespace L995
def p : Ps56 where
  lo := CT755Cell4.leafLo ⟨92, by decide⟩
  hi := CT755Cell4.leafHi ⟨92, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(495918831 : Int), 39999999⟩, ⟨(16617095673 : Int), 1279999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 39999999⟩, ⟨(428821761 : Int), 1279999999⟩]
  sq := ![(⟨⟨(1760537614977 : Int), 499999999999⟩, ⟨(704215045991 : Int), 199999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(1774984440073 : Int), 499999999999⟩⟩), (⟨⟨(3603068968883 : Int), 999999999999⟩, ⟨(900767242221 : Int), 249999999999⟩⟩, ⟨⟨(1778137297409 : Int), 499999999999⟩, ⟨(45615791871 : Int), 12499999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨92, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L995
namespace L998
def p : Ps56 where
  lo := CT755Cell4.leafLo ⟨95, by decide⟩
  hi := CT755Cell4.leafHi ⟨95, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(3494947839 : Int), 255999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(428821761 : Int), 1279999999⟩]
  sq := ![(⟨⟨(709993776029 : Int), 199999999999⟩, ⟨(1774984440073 : Int), 499999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(450882738359 : Int), 124999999999⟩⟩), (⟨⟨(3694880241103 : Int), 999999999999⟩, ⟨(230930015069 : Int), 62499999999⟩⟩, ⟨⟨(3649263349679 : Int), 999999999999⟩, ⟨(747988154903 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨95, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L998
namespace L1001
def p : Ps56 where
  lo := CT755Cell4.leafLo ⟨98, by decide⟩
  hi := CT755Cell4.leafHi ⟨98, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(495918831 : Int), 39999999⟩, ⟨(16617095673 : Int), 1279999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 39999999⟩, ⟨(428821761 : Int), 1279999999⟩]
  sq := ![(⟨⟨(1760537614977 : Int), 499999999999⟩, ⟨(704215045991 : Int), 199999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(1774984440073 : Int), 499999999999⟩⟩), (⟨⟨(3603068968883 : Int), 999999999999⟩, ⟨(900767242221 : Int), 249999999999⟩⟩, ⟨⟨(1778137297409 : Int), 499999999999⟩, ⟨(45615791871 : Int), 12499999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨98, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L1001
namespace L1003
def p : Ps56 where
  lo := CT755Cell4.leafLo ⟨100, by decide⟩
  hi := CT755Cell4.leafHi ⟨100, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(495918831 : Int), 39999999⟩, ⟨(16617095673 : Int), 1279999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 39999999⟩, ⟨(428821761 : Int), 1279999999⟩]
  sq := ![(⟨⟨(1760537614977 : Int), 499999999999⟩, ⟨(704215045991 : Int), 199999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(1774984440073 : Int), 499999999999⟩⟩), (⟨⟨(3603068968883 : Int), 999999999999⟩, ⟨(900767242221 : Int), 249999999999⟩⟩, ⟨⟨(1778137297409 : Int), 499999999999⟩, ⟨(45615791871 : Int), 12499999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨100, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L1003
namespace L1008
def p : Ps56 where
  lo := CT755Cell4.leafLo ⟨105, by decide⟩
  hi := CT755Cell4.leafHi ⟨105, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(3494947839 : Int), 255999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(428821761 : Int), 1279999999⟩]
  sq := ![(⟨⟨(709993776029 : Int), 199999999999⟩, ⟨(1774984440073 : Int), 499999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(450882738359 : Int), 124999999999⟩⟩), (⟨⟨(3694880241103 : Int), 999999999999⟩, ⟨(230930015069 : Int), 62499999999⟩⟩, ⟨⟨(3649263349679 : Int), 999999999999⟩, ⟨(747988154903 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨105, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L1008
namespace L1013
def p : Ps56 where
  lo := CT755Cell4.leafLo ⟨110, by decide⟩
  hi := CT755Cell4.leafHi ⟨110, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(3494947839 : Int), 255999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(428821761 : Int), 1279999999⟩]
  sq := ![(⟨⟨(709993776029 : Int), 199999999999⟩, ⟨(1774984440073 : Int), 499999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(450882738359 : Int), 124999999999⟩⟩), (⟨⟨(3694880241103 : Int), 999999999999⟩, ⟨(230930015069 : Int), 62499999999⟩⟩, ⟨⟨(3649263349679 : Int), 999999999999⟩, ⟨(747988154903 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨110, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L1013
namespace L1018
def p : Ps56 where
  lo := CT755Cell4.leafLo ⟨115, by decide⟩
  hi := CT755Cell4.leafHi ⟨115, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(3494947839 : Int), 255999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(428821761 : Int), 1279999999⟩]
  sq := ![(⟨⟨(709993776029 : Int), 199999999999⟩, ⟨(1774984440073 : Int), 499999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(450882738359 : Int), 124999999999⟩⟩), (⟨⟨(3694880241103 : Int), 999999999999⟩, ⟨(230930015069 : Int), 62499999999⟩⟩, ⟨⟨(3649263349679 : Int), 999999999999⟩, ⟨(747988154903 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨115, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L1018
namespace L1020
def p : Ps56 where
  lo := CT755Cell4.leafLo ⟨117, by decide⟩
  hi := CT755Cell4.leafHi ⟨117, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(495918831 : Int), 39999999⟩, ⟨(16617095673 : Int), 1279999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 39999999⟩, ⟨(428821761 : Int), 1279999999⟩]
  sq := ![(⟨⟨(1760537614977 : Int), 499999999999⟩, ⟨(704215045991 : Int), 199999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(1774984440073 : Int), 499999999999⟩⟩), (⟨⟨(3603068968883 : Int), 999999999999⟩, ⟨(900767242221 : Int), 249999999999⟩⟩, ⟨⟨(1778137297409 : Int), 499999999999⟩, ⟨(45615791871 : Int), 12499999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨117, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L1020
namespace L1024
def p : Ps56 where
  lo := CT755Cell4.leafLo ⟨121, by decide⟩
  hi := CT755Cell4.leafHi ⟨121, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(495918831 : Int), 39999999⟩, ⟨(16617095673 : Int), 1279999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 39999999⟩, ⟨(428821761 : Int), 1279999999⟩]
  sq := ![(⟨⟨(1760537614977 : Int), 499999999999⟩, ⟨(704215045991 : Int), 199999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(1774984440073 : Int), 499999999999⟩⟩), (⟨⟨(3603068968883 : Int), 999999999999⟩, ⟨(900767242221 : Int), 249999999999⟩⟩, ⟨⟨(1778137297409 : Int), 499999999999⟩, ⟨(45615791871 : Int), 12499999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨121, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L1024
namespace L1029
def p : Ps56 where
  lo := CT755Cell4.leafLo ⟨126, by decide⟩
  hi := CT755Cell4.leafHi ⟨126, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(3494947839 : Int), 255999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(428821761 : Int), 1279999999⟩]
  sq := ![(⟨⟨(709993776029 : Int), 199999999999⟩, ⟨(1774984440073 : Int), 499999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(450882738359 : Int), 124999999999⟩⟩), (⟨⟨(3694880241103 : Int), 999999999999⟩, ⟨(230930015069 : Int), 62499999999⟩⟩, ⟨⟨(3649263349679 : Int), 999999999999⟩, ⟨(747988154903 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨126, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L1029
namespace L1031
def p : Ps56 where
  lo := CT755Cell4.leafLo ⟨128, by decide⟩
  hi := CT755Cell4.leafHi ⟨128, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(495918831 : Int), 39999999⟩, ⟨(16617095673 : Int), 1279999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 39999999⟩, ⟨(428821761 : Int), 1279999999⟩]
  sq := ![(⟨⟨(1760537614977 : Int), 499999999999⟩, ⟨(704215045991 : Int), 199999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(1774984440073 : Int), 499999999999⟩⟩), (⟨⟨(3603068968883 : Int), 999999999999⟩, ⟨(900767242221 : Int), 249999999999⟩⟩, ⟨⟨(1778137297409 : Int), 499999999999⟩, ⟨(45615791871 : Int), 12499999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨128, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L1031
namespace L1035
def p : Ps56 where
  lo := CT755Cell4.leafLo ⟨132, by decide⟩
  hi := CT755Cell4.leafHi ⟨132, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(495918831 : Int), 39999999⟩, ⟨(16617095673 : Int), 1279999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 39999999⟩, ⟨(428821761 : Int), 1279999999⟩]
  sq := ![(⟨⟨(1760537614977 : Int), 499999999999⟩, ⟨(704215045991 : Int), 199999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(1774984440073 : Int), 499999999999⟩⟩), (⟨⟨(3603068968883 : Int), 999999999999⟩, ⟨(900767242221 : Int), 249999999999⟩⟩, ⟨⟨(1778137297409 : Int), 499999999999⟩, ⟨(45615791871 : Int), 12499999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨132, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L1035
namespace L1040
def p : Ps56 where
  lo := CT755Cell4.leafLo ⟨137, by decide⟩
  hi := CT755Cell4.leafHi ⟨137, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(3494947839 : Int), 255999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(428821761 : Int), 1279999999⟩]
  sq := ![(⟨⟨(709993776029 : Int), 199999999999⟩, ⟨(1774984440073 : Int), 499999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(450882738359 : Int), 124999999999⟩⟩), (⟨⟨(3694880241103 : Int), 999999999999⟩, ⟨(230930015069 : Int), 62499999999⟩⟩, ⟨⟨(3649263349679 : Int), 999999999999⟩, ⟨(747988154903 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨137, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L1040
namespace L1046
def p : Ps56 where
  lo := CT755Cell4.leafLo ⟨143, by decide⟩
  hi := CT755Cell4.leafHi ⟨143, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(3494947839 : Int), 255999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(428821761 : Int), 1279999999⟩]
  sq := ![(⟨⟨(709993776029 : Int), 199999999999⟩, ⟨(1774984440073 : Int), 499999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(450882738359 : Int), 124999999999⟩⟩), (⟨⟨(3694880241103 : Int), 999999999999⟩, ⟨(230930015069 : Int), 62499999999⟩⟩, ⟨⟨(3649263349679 : Int), 999999999999⟩, ⟨(747988154903 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨143, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L1046
namespace L1052
def p : Ps56 where
  lo := CT755Cell4.leafLo ⟨149, by decide⟩
  hi := CT755Cell4.leafHi ⟨149, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(3494947839 : Int), 255999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(428821761 : Int), 1279999999⟩]
  sq := ![(⟨⟨(709993776029 : Int), 199999999999⟩, ⟨(1774984440073 : Int), 499999999999⟩⟩, ⟨⟨(3491942510981 : Int), 999999999999⟩, ⟨(450882738359 : Int), 124999999999⟩⟩), (⟨⟨(3694880241103 : Int), 999999999999⟩, ⟨(230930015069 : Int), 62499999999⟩⟩, ⟨⟨(3649263349679 : Int), 999999999999⟩, ⟨(747988154903 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell4.leafB ⟨149, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx
end L1052
end

end P2Ls56B0
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
