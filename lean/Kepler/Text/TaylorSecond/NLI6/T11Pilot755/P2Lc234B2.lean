/-
P2Lc234B2 — lane `t11-222-srccompact-w1` (2026-12-07).

Branch `c234` leaf batch 2: 55 leaves (global indices 4743–8335), cells [26, 27, 28, 42, 52].
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Templates
import Kepler.Text.TaylorCert.PackedToNLI6LeafKitK
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT26
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT27
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT28
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT42
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT52

namespace Kepler.Text.TaylorSecond.NLI6.T11Pilot755
namespace P2Lc234B2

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

namespace L4743
def p : Pc234 where
  lo := CT755Cell26.leafLo ⟨124, by decide⟩
  hi := CT755Cell26.leafHi ⟨124, by decide⟩
  cq := ![⟨(50283 : Int), 9999⟩, ⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨124, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L4743
namespace L4746
def p : Pc234 where
  lo := CT755Cell26.leafLo ⟨127, by decide⟩
  hi := CT755Cell26.leafHi ⟨127, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨127, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L4746
namespace L4794
def p : Pc234 where
  lo := CT755Cell26.leafLo ⟨175, by decide⟩
  hi := CT755Cell26.leafHi ⟨175, by decide⟩
  cq := ![⟨(50283 : Int), 9999⟩, ⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨175, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L4794
namespace L4797
def p : Pc234 where
  lo := CT755Cell26.leafLo ⟨178, by decide⟩
  hi := CT755Cell26.leafHi ⟨178, by decide⟩
  cq := ![⟨(50283 : Int), 9999⟩, ⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨178, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L4797
namespace L4800
def p : Pc234 where
  lo := CT755Cell26.leafLo ⟨181, by decide⟩
  hi := CT755Cell26.leafHi ⟨181, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨181, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L4800
namespace L4851
def p : Pc234 where
  lo := CT755Cell26.leafLo ⟨232, by decide⟩
  hi := CT755Cell26.leafHi ⟨232, by decide⟩
  cq := ![⟨(50283 : Int), 9999⟩, ⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨232, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L4851
namespace L4855
def p : Pc234 where
  lo := CT755Cell26.leafLo ⟨236, by decide⟩
  hi := CT755Cell26.leafHi ⟨236, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨236, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L4855
namespace L4899
def p : Pc234 where
  lo := CT755Cell26.leafLo ⟨280, by decide⟩
  hi := CT755Cell26.leafHi ⟨280, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨280, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L4899
namespace L4907
def p : Pc234 where
  lo := CT755Cell26.leafLo ⟨288, by decide⟩
  hi := CT755Cell26.leafHi ⟨288, by decide⟩
  cq := ![⟨(44407 : Int), 9999⟩, ⟨(9469 : Int), 1999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨288, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L4907
namespace L4920
def p : Pc234 where
  lo := CT755Cell26.leafLo ⟨301, by decide⟩
  hi := CT755Cell26.leafHi ⟨301, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨301, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L4920
namespace L4922
def p : Pc234 where
  lo := CT755Cell26.leafLo ⟨303, by decide⟩
  hi := CT755Cell26.leafHi ⟨303, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨303, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L4922
namespace L4926
def p : Pc234 where
  lo := CT755Cell26.leafLo ⟨307, by decide⟩
  hi := CT755Cell26.leafHi ⟨307, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨307, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L4926
namespace L4931
def p : Pc234 where
  lo := CT755Cell26.leafLo ⟨312, by decide⟩
  hi := CT755Cell26.leafHi ⟨312, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(9469 : Int), 1999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨312, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L4931
namespace L4935
def p : Pc234 where
  lo := CT755Cell26.leafLo ⟨316, by decide⟩
  hi := CT755Cell26.leafHi ⟨316, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(9469 : Int), 1999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨316, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L4935
namespace L4946
def p : Pc234 where
  lo := CT755Cell26.leafLo ⟨327, by decide⟩
  hi := CT755Cell26.leafHi ⟨327, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨327, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L4946
namespace L4954
def p : Pc234 where
  lo := CT755Cell26.leafLo ⟨335, by decide⟩
  hi := CT755Cell26.leafHi ⟨335, by decide⟩
  cq := ![⟨(44407 : Int), 9999⟩, ⟨(9469 : Int), 1999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨335, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L4954
namespace L4957
def p : Pc234 where
  lo := CT755Cell26.leafLo ⟨338, by decide⟩
  hi := CT755Cell26.leafHi ⟨338, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨338, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L4957
namespace L4960
def p : Pc234 where
  lo := CT755Cell26.leafLo ⟨341, by decide⟩
  hi := CT755Cell26.leafHi ⟨341, by decide⟩
  cq := ![⟨(50283 : Int), 9999⟩, ⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨341, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L4960
namespace L4963
def p : Pc234 where
  lo := CT755Cell26.leafLo ⟨344, by decide⟩
  hi := CT755Cell26.leafHi ⟨344, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨344, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L4963
namespace L4965
def p : Pc234 where
  lo := CT755Cell26.leafLo ⟨346, by decide⟩
  hi := CT755Cell26.leafHi ⟨346, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(9469 : Int), 1999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨346, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L4965
namespace L4967
def p : Pc234 where
  lo := CT755Cell26.leafLo ⟨348, by decide⟩
  hi := CT755Cell26.leafHi ⟨348, by decide⟩
  cq := ![⟨(50283 : Int), 9999⟩, ⟨(9469 : Int), 1999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨348, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L4967
namespace L4970
def p : Pc234 where
  lo := CT755Cell26.leafLo ⟨351, by decide⟩
  hi := CT755Cell26.leafHi ⟨351, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨351, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L4970
namespace L4979
def p : Pc234 where
  lo := CT755Cell26.leafLo ⟨360, by decide⟩
  hi := CT755Cell26.leafHi ⟨360, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨360, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L4979
namespace L4991
def p : Pc234 where
  lo := CT755Cell26.leafLo ⟨372, by decide⟩
  hi := CT755Cell26.leafHi ⟨372, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨372, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L4991
namespace L4993
def p : Pc234 where
  lo := CT755Cell26.leafLo ⟨374, by decide⟩
  hi := CT755Cell26.leafHi ⟨374, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨374, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L4993
namespace L4995
def p : Pc234 where
  lo := CT755Cell26.leafLo ⟨376, by decide⟩
  hi := CT755Cell26.leafHi ⟨376, by decide⟩
  cq := ![⟨(50283 : Int), 9999⟩, ⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨376, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L4995
namespace L4999
def p : Pc234 where
  lo := CT755Cell26.leafLo ⟨380, by decide⟩
  hi := CT755Cell26.leafHi ⟨380, by decide⟩
  cq := ![⟨(50283 : Int), 9999⟩, ⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨380, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L4999
namespace L5004
def p : Pc234 where
  lo := CT755Cell26.leafLo ⟨385, by decide⟩
  hi := CT755Cell26.leafHi ⟨385, by decide⟩
  cq := ![⟨(50283 : Int), 9999⟩, ⟨(9469 : Int), 1999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨385, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L5004
namespace L5023
def p : Pc234 where
  lo := CT755Cell26.leafLo ⟨404, by decide⟩
  hi := CT755Cell26.leafHi ⟨404, by decide⟩
  cq := ![⟨(44407 : Int), 9999⟩, ⟨(9469 : Int), 1999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨404, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L5023
namespace L5027
def p : Pc234 where
  lo := CT755Cell26.leafLo ⟨408, by decide⟩
  hi := CT755Cell26.leafHi ⟨408, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨408, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L5027
namespace L5029
def p : Pc234 where
  lo := CT755Cell26.leafLo ⟨410, by decide⟩
  hi := CT755Cell26.leafHi ⟨410, by decide⟩
  cq := ![⟨(50283 : Int), 9999⟩, ⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨410, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L5029
namespace L5033
def p : Pc234 where
  lo := CT755Cell26.leafLo ⟨414, by decide⟩
  hi := CT755Cell26.leafHi ⟨414, by decide⟩
  cq := ![⟨(50283 : Int), 9999⟩, ⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨414, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L5033
namespace L5036
def p : Pc234 where
  lo := CT755Cell26.leafLo ⟨417, by decide⟩
  hi := CT755Cell26.leafHi ⟨417, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨417, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L5036
namespace L5038
def p : Pc234 where
  lo := CT755Cell26.leafLo ⟨419, by decide⟩
  hi := CT755Cell26.leafHi ⟨419, by decide⟩
  cq := ![⟨(50283 : Int), 9999⟩, ⟨(9469 : Int), 1999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨419, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L5038
namespace L5041
def p : Pc234 where
  lo := CT755Cell26.leafLo ⟨422, by decide⟩
  hi := CT755Cell26.leafHi ⟨422, by decide⟩
  cq := ![⟨(50283 : Int), 9999⟩, ⟨(9469 : Int), 1999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨422, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L5041
namespace L5044
def p : Pc234 where
  lo := CT755Cell26.leafLo ⟨425, by decide⟩
  hi := CT755Cell26.leafHi ⟨425, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨425, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L5044
namespace L5064
def p : Pc234 where
  lo := CT755Cell27.leafLo ⟨3, by decide⟩
  hi := CT755Cell27.leafHi ⟨3, by decide⟩
  cq := ![⟨(44407 : Int), 9999⟩, ⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨3, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L5064
namespace L5067
def p : Pc234 where
  lo := CT755Cell27.leafLo ⟨6, by decide⟩
  hi := CT755Cell27.leafHi ⟨6, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨6, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L5067
namespace L5096
def p : Pc234 where
  lo := CT755Cell27.leafLo ⟨35, by decide⟩
  hi := CT755Cell27.leafHi ⟨35, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨35, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L5096
namespace L5100
def p : Pc234 where
  lo := CT755Cell27.leafLo ⟨39, by decide⟩
  hi := CT755Cell27.leafHi ⟨39, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨39, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L5100
namespace L5118
def p : Pc234 where
  lo := CT755Cell27.leafLo ⟨57, by decide⟩
  hi := CT755Cell27.leafHi ⟨57, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨57, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L5118
namespace L5131
def p : Pc234 where
  lo := CT755Cell27.leafLo ⟨70, by decide⟩
  hi := CT755Cell27.leafHi ⟨70, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨70, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L5131
namespace L5245
def p : Pc234 where
  lo := CT755Cell27.leafLo ⟨184, by decide⟩
  hi := CT755Cell27.leafHi ⟨184, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨184, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L5245
namespace L5252
def p : Pc234 where
  lo := CT755Cell27.leafLo ⟨191, by decide⟩
  hi := CT755Cell27.leafHi ⟨191, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨191, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L5252
namespace L5258
def p : Pc234 where
  lo := CT755Cell27.leafLo ⟨197, by decide⟩
  hi := CT755Cell27.leafHi ⟨197, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨197, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L5258
namespace L5266
def p : Pc234 where
  lo := CT755Cell27.leafLo ⟨205, by decide⟩
  hi := CT755Cell27.leafHi ⟨205, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨205, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L5266
namespace L5347
def p : Pc234 where
  lo := CT755Cell28.leafLo ⟨26, by decide⟩
  hi := CT755Cell28.leafHi ⟨26, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell28.leafB ⟨26, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L5347
namespace L5349
def p : Pc234 where
  lo := CT755Cell28.leafLo ⟨28, by decide⟩
  hi := CT755Cell28.leafHi ⟨28, by decide⟩
  cq := ![⟨(44407 : Int), 9999⟩, ⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell28.leafB ⟨28, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L5349
namespace L5352
def p : Pc234 where
  lo := CT755Cell28.leafLo ⟨31, by decide⟩
  hi := CT755Cell28.leafHi ⟨31, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell28.leafB ⟨31, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L5352
namespace L5353
def p : Pc234 where
  lo := CT755Cell28.leafLo ⟨32, by decide⟩
  hi := CT755Cell28.leafHi ⟨32, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(44407 : Int), 9999⟩, ⟨(41469 : Int), 9999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell28.leafB ⟨32, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L5353
namespace L5355
def p : Pc234 where
  lo := CT755Cell28.leafLo ⟨34, by decide⟩
  hi := CT755Cell28.leafHi ⟨34, by decide⟩
  cq := ![⟨(44407 : Int), 9999⟩, ⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell28.leafB ⟨34, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L5355
namespace L5378
def p : Pc234 where
  lo := CT755Cell28.leafLo ⟨57, by decide⟩
  hi := CT755Cell28.leafHi ⟨57, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell28.leafB ⟨57, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L5378
namespace L5382
def p : Pc234 where
  lo := CT755Cell28.leafLo ⟨61, by decide⟩
  hi := CT755Cell28.leafHi ⟨61, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell28.leafB ⟨61, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L5382
namespace L7327
def p : Pc234 where
  lo := CT755Cell42.leafLo ⟨43, by decide⟩
  hi := CT755Cell42.leafHi ⟨43, by decide⟩
  cq := ![⟨(44407 : Int), 9999⟩, ⟨(41469 : Int), 9999⟩, ⟨(41469 : Int), 9999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨43, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L7327
namespace L8335
def p : Pc234 where
  lo := CT755Cell52.leafLo ⟨98, by decide⟩
  hi := CT755Cell52.leafHi ⟨98, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(41469 : Int), 9999⟩, ⟨(41469 : Int), 9999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell52.leafB ⟨98, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L8335
end

end P2Lc234B2
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
