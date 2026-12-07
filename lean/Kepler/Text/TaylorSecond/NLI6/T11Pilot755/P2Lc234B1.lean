/-
P2Lc234B1 — lane `t11-222-srccompact-w1` (2026-12-07).

Branch `c234` leaf batch 1: 100 leaves (global indices 601–4688), cells [2, 3, 5, 7, 8, 10, 16, 17, 18, 22, 26].
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Templates
import Kepler.Text.TaylorCert.PackedToNLI6LeafKitK
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT2
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT3
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT5
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT7
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT8
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT10
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT16
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT17
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT18
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT22
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT26

namespace Kepler.Text.TaylorSecond.NLI6.T11Pilot755
namespace P2Lc234B1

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

namespace L601
def p : Pc234 where
  lo := CT755Cell2.leafLo ⟨46, by decide⟩
  hi := CT755Cell2.leafHi ⟨46, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(8555999 : Int), 639999⟩, ⟨(8555999 : Int), 639999⟩, ⟨(544351173 : Int), 39999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(22912609 : Int), 39999999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell2.leafB ⟨46, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L601
namespace L620
def p : Pc234 where
  lo := CT755Cell2.leafLo ⟨65, by decide⟩
  hi := CT755Cell2.leafHi ⟨65, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(6469 : Int), 1249⟩, ⟨(4654027 : Int), 319999⟩, ⟨(4152657 : Int), 319999⟩, ⟨(283631891 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 1249⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 63999⟩, ⟨(22912609 : Int), 19999999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell2.leafB ⟨65, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L620
namespace L621
def p : Pc234 where
  lo := CT755Cell2.leafLo ⟨66, by decide⟩
  hi := CT755Cell2.leafHi ⟨66, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(4654027 : Int), 319999⟩, ⟨(4152657 : Int), 319999⟩, ⟨(283631891 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 63999⟩, ⟨(22912609 : Int), 19999999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell2.leafB ⟨66, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L621
namespace L622
def p : Pc234 where
  lo := CT755Cell2.leafLo ⟨67, by decide⟩
  hi := CT755Cell2.leafHi ⟨67, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(9057369 : Int), 639999⟩, ⟨(4152657 : Int), 319999⟩, ⟨(544351173 : Int), 39999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 63999⟩, ⟨(22912609 : Int), 39999999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell2.leafB ⟨67, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L622
namespace L625
def p : Pc234 where
  lo := CT755Cell2.leafLo ⟨70, by decide⟩
  hi := CT755Cell2.leafHi ⟨70, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(6469 : Int), 1249⟩, ⟨(4654027 : Int), 319999⟩, ⟨(4152657 : Int), 319999⟩, ⟨(283631891 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 1249⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 63999⟩, ⟨(22912609 : Int), 19999999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell2.leafB ⟨70, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L625
namespace L626
def p : Pc234 where
  lo := CT755Cell2.leafLo ⟨71, by decide⟩
  hi := CT755Cell2.leafHi ⟨71, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(4654027 : Int), 319999⟩, ⟨(4152657 : Int), 319999⟩, ⟨(283631891 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 63999⟩, ⟨(22912609 : Int), 19999999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell2.leafB ⟨71, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L626
namespace L627
def p : Pc234 where
  lo := CT755Cell2.leafLo ⟨72, by decide⟩
  hi := CT755Cell2.leafHi ⟨72, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(9057369 : Int), 639999⟩, ⟨(4152657 : Int), 319999⟩, ⟨(544351173 : Int), 39999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 63999⟩, ⟨(22912609 : Int), 39999999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell2.leafB ⟨72, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L627
namespace L631
def p : Pc234 where
  lo := CT755Cell2.leafLo ⟨76, by decide⟩
  hi := CT755Cell2.leafHi ⟨76, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(6469 : Int), 1249⟩, ⟨(4654027 : Int), 319999⟩, ⟨(4654027 : Int), 319999⟩, ⟨(283631891 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 1249⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 63999⟩, ⟨(22912609 : Int), 19999999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell2.leafB ⟨76, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L631
namespace L632
def p : Pc234 where
  lo := CT755Cell2.leafLo ⟨77, by decide⟩
  hi := CT755Cell2.leafHi ⟨77, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(4654027 : Int), 319999⟩, ⟨(4654027 : Int), 319999⟩, ⟨(283631891 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 63999⟩, ⟨(22912609 : Int), 19999999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell2.leafB ⟨77, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L632
namespace L633
def p : Pc234 where
  lo := CT755Cell2.leafLo ⟨78, by decide⟩
  hi := CT755Cell2.leafHi ⟨78, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(9057369 : Int), 639999⟩, ⟨(4654027 : Int), 319999⟩, ⟨(544351173 : Int), 39999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 63999⟩, ⟨(22912609 : Int), 39999999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell2.leafB ⟨78, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L633
namespace L797
def p : Pc234 where
  lo := CT755Cell3.leafLo ⟨161, by decide⟩
  hi := CT755Cell3.leafHi ⟨161, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨161, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L797
namespace L1167
def p : Pc234 where
  lo := CT755Cell5.leafLo ⟨113, by decide⟩
  hi := CT755Cell5.leafHi ⟨113, by decide⟩
  cq := ![⟨(12407 : Int), 1999⟩, ⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(495918831 : Int), 39999999⟩, ⟨(3974520239 : Int), 319999999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(8172331 : Int), 39999999⟩, ⟨(72548239 : Int), 319999999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨113, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L1167
namespace L1169
def p : Pc234 where
  lo := CT755Cell5.leafLo ⟨115, by decide⟩
  hi := CT755Cell5.leafHi ⟨115, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(495918831 : Int), 39999999⟩, ⟨(3974520239 : Int), 319999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(8172331 : Int), 39999999⟩, ⟨(72548239 : Int), 319999999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨115, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L1169
namespace L1191
def p : Pc234 where
  lo := CT755Cell5.leafLo ⟨137, by decide⟩
  hi := CT755Cell5.leafHi ⟨137, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(252045581 : Int), 19999999⟩, ⟨(3974520239 : Int), 319999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(8172331 : Int), 19999999⟩, ⟨(72548239 : Int), 319999999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨137, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L1191
namespace L1194
def p : Pc234 where
  lo := CT755Cell5.leafLo ⟨140, by decide⟩
  hi := CT755Cell5.leafHi ⟨140, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(495918831 : Int), 39999999⟩, ⟨(3974520239 : Int), 319999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(8172331 : Int), 39999999⟩, ⟨(72548239 : Int), 319999999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨140, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L1194
namespace L1197
def p : Pc234 where
  lo := CT755Cell5.leafLo ⟨143, by decide⟩
  hi := CT755Cell5.leafHi ⟨143, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(512263493 : Int), 39999999⟩, ⟨(3974520239 : Int), 319999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(8172331 : Int), 39999999⟩, ⟨(72548239 : Int), 319999999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨143, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L1197
namespace L1200
def p : Pc234 where
  lo := CT755Cell5.leafLo ⟨146, by decide⟩
  hi := CT755Cell5.leafHi ⟨146, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(495918831 : Int), 39999999⟩, ⟨(3974520239 : Int), 319999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(8172331 : Int), 39999999⟩, ⟨(72548239 : Int), 319999999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell5.leafB ⟨146, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L1200
namespace L1489
def p : Pc234 where
  lo := CT755Cell7.leafLo ⟨72, by decide⟩
  hi := CT755Cell7.leafHi ⟨72, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(276510353 : Int), 25599999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(6367399 : Int), 25599999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨72, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L1489
namespace L1557
def p : Pc234 where
  lo := CT755Cell8.leafLo ⟨7, by decide⟩
  hi := CT755Cell8.leafHi ⟨7, by decide⟩
  cq := ![⟨(124762933 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(74379439 : Int), 6399999⟩]
  wq := ![⟨(8254311 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 6399999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨7, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L1557
namespace L1743
def p : Pc234 where
  lo := CT755Cell10.leafLo ⟨1, by decide⟩
  hi := CT755Cell10.leafHi ⟨1, by decide⟩
  cq := ![⟨(152324311 : Int), 24999999⟩, ⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(15810391343 : Int), 1279999999⟩, ⟨(145098877 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 1279999999⟩, ⟨(3660001 : Int), 12799999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨1, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L1743
namespace L1746
def p : Pc234 where
  lo := CT755Cell10.leafLo ⟨4, by decide⟩
  hi := CT755Cell10.leafHi ⟨4, by decide⟩
  cq := ![⟨(152324311 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(145098877 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨4, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L1746
namespace L1748
def p : Pc234 where
  lo := CT755Cell10.leafLo ⟨6, by decide⟩
  hi := CT755Cell10.leafHi ⟨6, by decide⟩
  cq := ![⟨(152324311 : Int), 24999999⟩, ⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(15810391343 : Int), 1279999999⟩, ⟨(152418879 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 1279999999⟩, ⟨(3660001 : Int), 12799999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨6, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L1748
namespace L1751
def p : Pc234 where
  lo := CT755Cell10.leafLo ⟨9, by decide⟩
  hi := CT755Cell10.leafHi ⟨9, by decide⟩
  cq := ![⟨(152324311 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(152418879 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨9, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L1751
namespace L1794
def p : Pc234 where
  lo := CT755Cell10.leafLo ⟨52, by decide⟩
  hi := CT755Cell10.leafHi ⟨52, by decide⟩
  cq := ![⟨(72944311 : Int), 12499999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(74379439 : Int), 6399999⟩]
  wq := ![⟨(6435689 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 6399999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨52, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L1794
namespace L1795
def p : Pc234 where
  lo := CT755Cell10.leafLo ⟨53, by decide⟩
  hi := CT755Cell10.leafHi ⟨53, by decide⟩
  cq := ![⟨(139452933 : Int), 24999999⟩, ⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15810391343 : Int), 1279999999⟩, ⟨(145098877 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 1279999999⟩, ⟨(3660001 : Int), 12799999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨53, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L1795
namespace L1802
def p : Pc234 where
  lo := CT755Cell10.leafLo ⟨60, by decide⟩
  hi := CT755Cell10.leafHi ⟨60, by decide⟩
  cq := ![⟨(139452933 : Int), 24999999⟩, ⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15810391343 : Int), 1279999999⟩, ⟨(152418879 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 1279999999⟩, ⟨(3660001 : Int), 12799999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨60, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L1802
namespace L1805
def p : Pc234 where
  lo := CT755Cell10.leafLo ⟨63, by decide⟩
  hi := CT755Cell10.leafHi ⟨63, by decide⟩
  cq := ![⟨(139452933 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(152418879 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨63, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L1805
namespace L1807
def p : Pc234 where
  lo := CT755Cell10.leafLo ⟨65, by decide⟩
  hi := CT755Cell10.leafHi ⟨65, by decide⟩
  cq := ![⟨(152324311 : Int), 24999999⟩, ⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(16215398029 : Int), 1279999999⟩, ⟨(152418879 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 1279999999⟩, ⟨(3660001 : Int), 12799999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨65, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L1807
namespace L1809
def p : Pc234 where
  lo := CT755Cell10.leafLo ⟨67, by decide⟩
  hi := CT755Cell10.leafHi ⟨67, by decide⟩
  cq := ![⟨(152324311 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(152418879 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨67, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L1809
namespace L1815
def p : Pc234 where
  lo := CT755Cell10.leafLo ⟨73, by decide⟩
  hi := CT755Cell10.leafHi ⟨73, by decide⟩
  cq := ![⟨(152324311 : Int), 24999999⟩, ⟨(9469 : Int), 1999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15810391343 : Int), 1279999999⟩, ⟨(152418879 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 1279999999⟩, ⟨(3660001 : Int), 12799999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨73, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L1815
namespace L1818
def p : Pc234 where
  lo := CT755Cell10.leafLo ⟨76, by decide⟩
  hi := CT755Cell10.leafHi ⟨76, by decide⟩
  cq := ![⟨(152324311 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(152418879 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨76, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L1818
namespace L1826
def p : Pc234 where
  lo := CT755Cell10.leafLo ⟨84, by decide⟩
  hi := CT755Cell10.leafHi ⟨84, by decide⟩
  cq := ![⟨(72944311 : Int), 12499999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(74379439 : Int), 6399999⟩]
  wq := ![⟨(6435689 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 6399999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨84, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L1826
namespace L1828
def p : Pc234 where
  lo := CT755Cell10.leafLo ⟨86, by decide⟩
  hi := CT755Cell10.leafHi ⟨86, by decide⟩
  cq := ![⟨(152324311 : Int), 24999999⟩, ⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(3324080943 : Int), 255999999⟩, ⟨(145098877 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 1279999999⟩, ⟨(3660001 : Int), 12799999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨86, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L1828
namespace L1833
def p : Pc234 where
  lo := CT755Cell10.leafLo ⟨91, by decide⟩
  hi := CT755Cell10.leafHi ⟨91, by decide⟩
  cq := ![⟨(152324311 : Int), 24999999⟩, ⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(3324080943 : Int), 255999999⟩, ⟨(152418879 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 1279999999⟩, ⟨(3660001 : Int), 12799999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨91, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L1833
namespace L1836
def p : Pc234 where
  lo := CT755Cell10.leafLo ⟨94, by decide⟩
  hi := CT755Cell10.leafHi ⟨94, by decide⟩
  cq := ![⟨(152324311 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(152418879 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨94, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L1836
namespace L1876
def p : Pc234 where
  lo := CT755Cell10.leafLo ⟨134, by decide⟩
  hi := CT755Cell10.leafHi ⟨134, by decide⟩
  cq := ![⟨(139452933 : Int), 24999999⟩, ⟨(41469 : Int), 9999⟩, ⟨(5469 : Int), 999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(16215398029 : Int), 1279999999⟩, ⟨(152418879 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 1279999999⟩, ⟨(3660001 : Int), 12799999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨134, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L1876
namespace L1895
def p : Pc234 where
  lo := CT755Cell10.leafLo ⟨153, by decide⟩
  hi := CT755Cell10.leafHi ⟨153, by decide⟩
  cq := ![⟨(139452933 : Int), 24999999⟩, ⟨(41469 : Int), 9999⟩, ⟨(5469 : Int), 999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(3324080943 : Int), 255999999⟩, ⟨(152418879 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 1279999999⟩, ⟨(3660001 : Int), 12799999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨153, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L1895
namespace L2966
def p : Pc234 where
  lo := CT755Cell16.leafLo ⟨261, by decide⟩
  hi := CT755Cell16.leafHi ⟨261, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(15737181 : Int), 1249999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(1955343 : Int), 4999999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨261, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L2966
namespace L2981
def p : Pc234 where
  lo := CT755Cell16.leafLo ⟨276, by decide⟩
  hi := CT755Cell16.leafHi ⟨276, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(15737181 : Int), 1249999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(1955343 : Int), 4999999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨276, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L2981
namespace L2986
def p : Pc234 where
  lo := CT755Cell16.leafLo ⟨281, by decide⟩
  hi := CT755Cell16.leafHi ⟨281, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(15737181 : Int), 1249999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(1955343 : Int), 4999999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨281, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L2986
namespace L2989
def p : Pc234 where
  lo := CT755Cell16.leafLo ⟨284, by decide⟩
  hi := CT755Cell16.leafHi ⟨284, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(15737181 : Int), 1249999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(1955343 : Int), 4999999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨284, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L2989
namespace L2992
def p : Pc234 where
  lo := CT755Cell16.leafLo ⟨287, by decide⟩
  hi := CT755Cell16.leafHi ⟨287, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(15737181 : Int), 1249999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(1955343 : Int), 4999999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨287, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L2992
namespace L3221
def p : Pc234 where
  lo := CT755Cell17.leafLo ⟨158, by decide⟩
  hi := CT755Cell17.leafHi ⟨158, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(243923387 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 19999999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell17.leafB ⟨158, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L3221
namespace L3232
def p : Pc234 where
  lo := CT755Cell17.leafLo ⟨169, by decide⟩
  hi := CT755Cell17.leafHi ⟨169, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(243923387 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 19999999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell17.leafB ⟨169, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L3232
namespace L3236
def p : Pc234 where
  lo := CT755Cell17.leafLo ⟨173, by decide⟩
  hi := CT755Cell17.leafHi ⟨173, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(243923387 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 19999999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell17.leafB ⟨173, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L3236
namespace L3239
def p : Pc234 where
  lo := CT755Cell17.leafLo ⟨176, by decide⟩
  hi := CT755Cell17.leafHi ⟨176, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(243923387 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 19999999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell17.leafB ⟨176, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L3239
namespace L3242
def p : Pc234 where
  lo := CT755Cell17.leafLo ⟨179, by decide⟩
  hi := CT755Cell17.leafHi ⟨179, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(243923387 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 19999999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell17.leafB ⟨179, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L3242
namespace L3288
def p : Pc234 where
  lo := CT755Cell18.leafLo ⟨3, by decide⟩
  hi := CT755Cell18.leafHi ⟨3, by decide⟩
  cq := ![⟨(44407 : Int), 9999⟩, ⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨3, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L3288
namespace L3314
def p : Pc234 where
  lo := CT755Cell18.leafLo ⟨29, by decide⟩
  hi := CT755Cell18.leafHi ⟨29, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨29, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L3314
namespace L3318
def p : Pc234 where
  lo := CT755Cell18.leafLo ⟨33, by decide⟩
  hi := CT755Cell18.leafHi ⟨33, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨33, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L3318
namespace L3320
def p : Pc234 where
  lo := CT755Cell18.leafLo ⟨35, by decide⟩
  hi := CT755Cell18.leafHi ⟨35, by decide⟩
  cq := ![⟨(50283 : Int), 9999⟩, ⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨35, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L3320
namespace L3352
def p : Pc234 where
  lo := CT755Cell18.leafLo ⟨67, by decide⟩
  hi := CT755Cell18.leafHi ⟨67, by decide⟩
  cq := ![⟨(50283 : Int), 9999⟩, ⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨67, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L3352
namespace L3729
def p : Pc234 where
  lo := CT755Cell22.leafLo ⟨6, by decide⟩
  hi := CT755Cell22.leafHi ⟨6, by decide⟩
  cq := ![⟨(53221 : Int), 9999⟩, ⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨6, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L3729
namespace L3732
def p : Pc234 where
  lo := CT755Cell22.leafLo ⟨9, by decide⟩
  hi := CT755Cell22.leafHi ⟨9, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨9, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L3732
namespace L3747
def p : Pc234 where
  lo := CT755Cell22.leafLo ⟨24, by decide⟩
  hi := CT755Cell22.leafHi ⟨24, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨24, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L3747
namespace L3752
def p : Pc234 where
  lo := CT755Cell22.leafLo ⟨29, by decide⟩
  hi := CT755Cell22.leafHi ⟨29, by decide⟩
  cq := ![⟨(53221 : Int), 9999⟩, ⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨29, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L3752
namespace L3756
def p : Pc234 where
  lo := CT755Cell22.leafLo ⟨33, by decide⟩
  hi := CT755Cell22.leafHi ⟨33, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨33, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L3756
namespace L3776
def p : Pc234 where
  lo := CT755Cell22.leafLo ⟨53, by decide⟩
  hi := CT755Cell22.leafHi ⟨53, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨53, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L3776
namespace L3782
def p : Pc234 where
  lo := CT755Cell22.leafLo ⟨59, by decide⟩
  hi := CT755Cell22.leafHi ⟨59, by decide⟩
  cq := ![⟨(53221 : Int), 9999⟩, ⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨59, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L3782
namespace L3785
def p : Pc234 where
  lo := CT755Cell22.leafLo ⟨62, by decide⟩
  hi := CT755Cell22.leafHi ⟨62, by decide⟩
  cq := ![⟨(53221 : Int), 9999⟩, ⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨62, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L3785
namespace L3791
def p : Pc234 where
  lo := CT755Cell22.leafLo ⟨68, by decide⟩
  hi := CT755Cell22.leafHi ⟨68, by decide⟩
  cq := ![⟨(56159 : Int), 9999⟩, ⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨68, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L3791
namespace L3793
def p : Pc234 where
  lo := CT755Cell22.leafLo ⟨70, by decide⟩
  hi := CT755Cell22.leafHi ⟨70, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨70, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L3793
namespace L3825
def p : Pc234 where
  lo := CT755Cell22.leafLo ⟨102, by decide⟩
  hi := CT755Cell22.leafHi ⟨102, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨102, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L3825
namespace L3831
def p : Pc234 where
  lo := CT755Cell22.leafLo ⟨108, by decide⟩
  hi := CT755Cell22.leafHi ⟨108, by decide⟩
  cq := ![⟨(53221 : Int), 9999⟩, ⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨108, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L3831
namespace L3833
def p : Pc234 where
  lo := CT755Cell22.leafLo ⟨110, by decide⟩
  hi := CT755Cell22.leafHi ⟨110, by decide⟩
  cq := ![⟨(56159 : Int), 9999⟩, ⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨110, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L3833
namespace L3836
def p : Pc234 where
  lo := CT755Cell22.leafLo ⟨113, by decide⟩
  hi := CT755Cell22.leafHi ⟨113, by decide⟩
  cq := ![⟨(56159 : Int), 9999⟩, ⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨113, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L3836
namespace L3839
def p : Pc234 where
  lo := CT755Cell22.leafLo ⟨116, by decide⟩
  hi := CT755Cell22.leafHi ⟨116, by decide⟩
  cq := ![⟨(56159 : Int), 9999⟩, ⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨116, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L3839
namespace L3842
def p : Pc234 where
  lo := CT755Cell22.leafLo ⟨119, by decide⟩
  hi := CT755Cell22.leafHi ⟨119, by decide⟩
  cq := ![⟨(56159 : Int), 9999⟩, ⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨119, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L3842
namespace L3844
def p : Pc234 where
  lo := CT755Cell22.leafLo ⟨121, by decide⟩
  hi := CT755Cell22.leafHi ⟨121, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨121, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L3844
namespace L3885
def p : Pc234 where
  lo := CT755Cell22.leafLo ⟨162, by decide⟩
  hi := CT755Cell22.leafHi ⟨162, by decide⟩
  cq := ![⟨(59097 : Int), 9999⟩, ⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨162, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L3885
namespace L3888
def p : Pc234 where
  lo := CT755Cell22.leafLo ⟨165, by decide⟩
  hi := CT755Cell22.leafHi ⟨165, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨165, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L3888
namespace L3896
def p : Pc234 where
  lo := CT755Cell22.leafLo ⟨173, by decide⟩
  hi := CT755Cell22.leafHi ⟨173, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨173, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L3896
namespace L3910
def p : Pc234 where
  lo := CT755Cell22.leafLo ⟨187, by decide⟩
  hi := CT755Cell22.leafHi ⟨187, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨187, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L3910
namespace L3916
def p : Pc234 where
  lo := CT755Cell22.leafLo ⟨193, by decide⟩
  hi := CT755Cell22.leafHi ⟨193, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨193, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L3916
namespace L3921
def p : Pc234 where
  lo := CT755Cell22.leafLo ⟨198, by decide⟩
  hi := CT755Cell22.leafHi ⟨198, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨198, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L3921
namespace L3926
def p : Pc234 where
  lo := CT755Cell22.leafLo ⟨203, by decide⟩
  hi := CT755Cell22.leafHi ⟨203, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨203, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L3926
namespace L3930
def p : Pc234 where
  lo := CT755Cell22.leafLo ⟨207, by decide⟩
  hi := CT755Cell22.leafHi ⟨207, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨207, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L3930
namespace L3933
def p : Pc234 where
  lo := CT755Cell22.leafLo ⟨210, by decide⟩
  hi := CT755Cell22.leafHi ⟨210, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨210, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L3933
namespace L3936
def p : Pc234 where
  lo := CT755Cell22.leafLo ⟨213, by decide⟩
  hi := CT755Cell22.leafHi ⟨213, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨213, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L3936
namespace L3938
def p : Pc234 where
  lo := CT755Cell22.leafLo ⟨215, by decide⟩
  hi := CT755Cell22.leafHi ⟨215, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨215, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L3938
namespace L3955
def p : Pc234 where
  lo := CT755Cell22.leafLo ⟨232, by decide⟩
  hi := CT755Cell22.leafHi ⟨232, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨232, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L3955
namespace L3963
def p : Pc234 where
  lo := CT755Cell22.leafLo ⟨240, by decide⟩
  hi := CT755Cell22.leafHi ⟨240, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨240, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L3963
namespace L3968
def p : Pc234 where
  lo := CT755Cell22.leafLo ⟨245, by decide⟩
  hi := CT755Cell22.leafHi ⟨245, by decide⟩
  cq := ![⟨(53221 : Int), 9999⟩, ⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨245, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L3968
namespace L3973
def p : Pc234 where
  lo := CT755Cell22.leafLo ⟨250, by decide⟩
  hi := CT755Cell22.leafHi ⟨250, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨250, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L3973
namespace L3976
def p : Pc234 where
  lo := CT755Cell22.leafLo ⟨253, by decide⟩
  hi := CT755Cell22.leafHi ⟨253, by decide⟩
  cq := ![⟨(53221 : Int), 9999⟩, ⟨(9469 : Int), 1999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨253, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L3976
namespace L3983
def p : Pc234 where
  lo := CT755Cell22.leafLo ⟨260, by decide⟩
  hi := CT755Cell22.leafHi ⟨260, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨260, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L3983
namespace L3991
def p : Pc234 where
  lo := CT755Cell22.leafLo ⟨268, by decide⟩
  hi := CT755Cell22.leafHi ⟨268, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨268, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L3991
namespace L3997
def p : Pc234 where
  lo := CT755Cell22.leafLo ⟨274, by decide⟩
  hi := CT755Cell22.leafHi ⟨274, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨274, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L3997
namespace L4003
def p : Pc234 where
  lo := CT755Cell22.leafLo ⟨280, by decide⟩
  hi := CT755Cell22.leafHi ⟨280, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell22.leafB ⟨280, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L4003
namespace L4620
def p : Pc234 where
  lo := CT755Cell26.leafLo ⟨1, by decide⟩
  hi := CT755Cell26.leafHi ⟨1, by decide⟩
  cq := ![⟨(44407 : Int), 9999⟩, ⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨1, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L4620
namespace L4624
def p : Pc234 where
  lo := CT755Cell26.leafLo ⟨5, by decide⟩
  hi := CT755Cell26.leafHi ⟨5, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨5, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L4624
namespace L4672
def p : Pc234 where
  lo := CT755Cell26.leafLo ⟨53, by decide⟩
  hi := CT755Cell26.leafHi ⟨53, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨53, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L4672
namespace L4674
def p : Pc234 where
  lo := CT755Cell26.leafLo ⟨55, by decide⟩
  hi := CT755Cell26.leafHi ⟨55, by decide⟩
  cq := ![⟨(50283 : Int), 9999⟩, ⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨55, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L4674
namespace L4676
def p : Pc234 where
  lo := CT755Cell26.leafLo ⟨57, by decide⟩
  hi := CT755Cell26.leafHi ⟨57, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨57, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L4676
namespace L4678
def p : Pc234 where
  lo := CT755Cell26.leafLo ⟨59, by decide⟩
  hi := CT755Cell26.leafHi ⟨59, by decide⟩
  cq := ![⟨(50283 : Int), 9999⟩, ⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨59, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L4678
namespace L4680
def p : Pc234 where
  lo := CT755Cell26.leafLo ⟨61, by decide⟩
  hi := CT755Cell26.leafHi ⟨61, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨61, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L4680
namespace L4682
def p : Pc234 where
  lo := CT755Cell26.leafLo ⟨63, by decide⟩
  hi := CT755Cell26.leafHi ⟨63, by decide⟩
  cq := ![⟨(50283 : Int), 9999⟩, ⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨63, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L4682
namespace L4684
def p : Pc234 where
  lo := CT755Cell26.leafLo ⟨65, by decide⟩
  hi := CT755Cell26.leafHi ⟨65, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨65, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L4684
namespace L4686
def p : Pc234 where
  lo := CT755Cell26.leafLo ⟨67, by decide⟩
  hi := CT755Cell26.leafHi ⟨67, by decide⟩
  cq := ![⟨(50283 : Int), 9999⟩, ⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨67, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L4686
namespace L4688
def p : Pc234 where
  lo := CT755Cell26.leafLo ⟨69, by decide⟩
  hi := CT755Cell26.leafHi ⟨69, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc234 p)) (certc234 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc234 p) = true := checkNLI6_of_packed755K (certc234 p) (by intro i; fin_cases i <;> norm_num [certc234, p, Pc234.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).lo i) ((certc234 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc234 p).cq i) ((certc234 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).cq i) ((certc234 p).lo i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc234 p).cq i).toQ : ℝ) - (((certc234 p).lo i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc234 p).hi i) ((certc234 p).cq i)) ((certc234 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc234 p).hi i).toQ : ℝ) - (((certc234 p).cq i).toQ : ℝ) ≤ (((certc234 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc234 p) := mkCtx (certc234 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc234 p).nodes.map nodeShape = templateShapesc234 := shapec234 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨69, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L4688
end

end P2Lc234B1
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
