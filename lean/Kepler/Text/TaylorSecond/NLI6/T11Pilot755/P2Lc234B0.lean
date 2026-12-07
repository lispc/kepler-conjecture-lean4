/-
P2Lc234B0 — lane `t11-222-srccompact-w1` (2026-12-07).

Branch `c234` leaf batch 0: 100 leaves (global indices 35–571), cells [0, 1, 2].
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Templates
import Kepler.Text.TaylorCert.PackedToNLI6LeafKitK
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT0
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT1
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT2

namespace Kepler.Text.TaylorSecond.NLI6.T11Pilot755
namespace P2Lc234B0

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

namespace L35
def p : Pc234 where
  lo := CT755Cell0.leafLo ⟨35, by decide⟩
  hi := CT755Cell0.leafHi ⟨35, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨35, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L35
namespace L36
def p : Pc234 where
  lo := CT755Cell0.leafLo ⟨36, by decide⟩
  hi := CT755Cell0.leafHi ⟨36, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨36, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L36
namespace L37
def p : Pc234 where
  lo := CT755Cell0.leafLo ⟨37, by decide⟩
  hi := CT755Cell0.leafHi ⟨37, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨37, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L37
namespace L38
def p : Pc234 where
  lo := CT755Cell0.leafLo ⟨38, by decide⟩
  hi := CT755Cell0.leafHi ⟨38, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨38, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L38
namespace L40
def p : Pc234 where
  lo := CT755Cell0.leafLo ⟨40, by decide⟩
  hi := CT755Cell0.leafHi ⟨40, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨40, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L40
namespace L41
def p : Pc234 where
  lo := CT755Cell0.leafLo ⟨41, by decide⟩
  hi := CT755Cell0.leafHi ⟨41, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨41, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L41
namespace L42
def p : Pc234 where
  lo := CT755Cell0.leafLo ⟨42, by decide⟩
  hi := CT755Cell0.leafHi ⟨42, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨42, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L42
namespace L43
def p : Pc234 where
  lo := CT755Cell0.leafLo ⟨43, by decide⟩
  hi := CT755Cell0.leafHi ⟨43, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨43, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L43
namespace L55
def p : Pc234 where
  lo := CT755Cell0.leafLo ⟨55, by decide⟩
  hi := CT755Cell0.leafHi ⟨55, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨55, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L55
namespace L77
def p : Pc234 where
  lo := CT755Cell0.leafLo ⟨77, by decide⟩
  hi := CT755Cell0.leafHi ⟨77, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨77, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L77
namespace L94
def p : Pc234 where
  lo := CT755Cell0.leafLo ⟨94, by decide⟩
  hi := CT755Cell0.leafHi ⟨94, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨94, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L94
namespace L106
def p : Pc234 where
  lo := CT755Cell0.leafLo ⟨106, by decide⟩
  hi := CT755Cell0.leafHi ⟨106, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨106, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L106
namespace L116
def p : Pc234 where
  lo := CT755Cell0.leafLo ⟨116, by decide⟩
  hi := CT755Cell0.leafHi ⟨116, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨116, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L116
namespace L128
def p : Pc234 where
  lo := CT755Cell0.leafLo ⟨128, by decide⟩
  hi := CT755Cell0.leafHi ⟨128, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨128, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L128
namespace L174
def p : Pc234 where
  lo := CT755Cell0.leafLo ⟨174, by decide⟩
  hi := CT755Cell0.leafHi ⟨174, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨174, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L174
namespace L175
def p : Pc234 where
  lo := CT755Cell0.leafLo ⟨175, by decide⟩
  hi := CT755Cell0.leafHi ⟨175, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨175, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L175
namespace L176
def p : Pc234 where
  lo := CT755Cell0.leafLo ⟨176, by decide⟩
  hi := CT755Cell0.leafHi ⟨176, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨176, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L176
namespace L177
def p : Pc234 where
  lo := CT755Cell0.leafLo ⟨177, by decide⟩
  hi := CT755Cell0.leafHi ⟨177, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨177, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L177
namespace L179
def p : Pc234 where
  lo := CT755Cell0.leafLo ⟨179, by decide⟩
  hi := CT755Cell0.leafHi ⟨179, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨179, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L179
namespace L180
def p : Pc234 where
  lo := CT755Cell0.leafLo ⟨180, by decide⟩
  hi := CT755Cell0.leafHi ⟨180, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨180, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L180
namespace L181
def p : Pc234 where
  lo := CT755Cell0.leafLo ⟨181, by decide⟩
  hi := CT755Cell0.leafHi ⟨181, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨181, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L181
namespace L182
def p : Pc234 where
  lo := CT755Cell0.leafLo ⟨182, by decide⟩
  hi := CT755Cell0.leafHi ⟨182, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨182, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L182
namespace L185
def p : Pc234 where
  lo := CT755Cell0.leafLo ⟨185, by decide⟩
  hi := CT755Cell0.leafHi ⟨185, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨185, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L185
namespace L190
def p : Pc234 where
  lo := CT755Cell0.leafLo ⟨190, by decide⟩
  hi := CT755Cell0.leafHi ⟨190, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨190, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L190
namespace L195
def p : Pc234 where
  lo := CT755Cell0.leafLo ⟨195, by decide⟩
  hi := CT755Cell0.leafHi ⟨195, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨195, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L195
namespace L201
def p : Pc234 where
  lo := CT755Cell0.leafLo ⟨201, by decide⟩
  hi := CT755Cell0.leafHi ⟨201, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨201, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L201
namespace L207
def p : Pc234 where
  lo := CT755Cell0.leafLo ⟨207, by decide⟩
  hi := CT755Cell0.leafHi ⟨207, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨207, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L207
namespace L211
def p : Pc234 where
  lo := CT755Cell0.leafLo ⟨211, by decide⟩
  hi := CT755Cell0.leafHi ⟨211, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨211, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L211
namespace L216
def p : Pc234 where
  lo := CT755Cell0.leafLo ⟨216, by decide⟩
  hi := CT755Cell0.leafHi ⟨216, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨216, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L216
namespace L222
def p : Pc234 where
  lo := CT755Cell0.leafLo ⟨222, by decide⟩
  hi := CT755Cell0.leafHi ⟨222, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨222, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L222
namespace L245
def p : Pc234 where
  lo := CT755Cell0.leafLo ⟨245, by decide⟩
  hi := CT755Cell0.leafHi ⟨245, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(8555999 : Int), 639999⟩, ⟨(3651287 : Int), 319999⟩, ⟨(4152657 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 63999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨245, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L245
namespace L261
def p : Pc234 where
  lo := CT755Cell0.leafLo ⟨261, by decide⟩
  hi := CT755Cell0.leafHi ⟨261, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨261, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L261
namespace L266
def p : Pc234 where
  lo := CT755Cell0.leafLo ⟨266, by decide⟩
  hi := CT755Cell0.leafHi ⟨266, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(16359943 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨266, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L266
namespace L269
def p : Pc234 where
  lo := CT755Cell0.leafLo ⟨269, by decide⟩
  hi := CT755Cell0.leafHi ⟨269, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(16359943 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨269, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L269
namespace L277
def p : Pc234 where
  lo := CT755Cell0.leafLo ⟨277, by decide⟩
  hi := CT755Cell0.leafHi ⟨277, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(11469 : Int), 2499⟩, ⟨(8555999 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨277, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L277
namespace L278
def p : Pc234 where
  lo := CT755Cell0.leafLo ⟨278, by decide⟩
  hi := CT755Cell0.leafHi ⟨278, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(8555999 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨278, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L278
namespace L279
def p : Pc234 where
  lo := CT755Cell0.leafLo ⟨279, by decide⟩
  hi := CT755Cell0.leafHi ⟨279, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(11469 : Int), 2499⟩, ⟨(8555999 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨279, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L279
namespace L280
def p : Pc234 where
  lo := CT755Cell0.leafLo ⟨280, by decide⟩
  hi := CT755Cell0.leafHi ⟨280, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(8555999 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨280, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L280
namespace L308
def p : Pc234 where
  lo := CT755Cell0.leafLo ⟨308, by decide⟩
  hi := CT755Cell0.leafHi ⟨308, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(8555999 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨308, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L308
namespace L314
def p : Pc234 where
  lo := CT755Cell0.leafLo ⟨314, by decide⟩
  hi := CT755Cell0.leafHi ⟨314, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨314, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L314
namespace L315
def p : Pc234 where
  lo := CT755Cell0.leafLo ⟨315, by decide⟩
  hi := CT755Cell0.leafHi ⟨315, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨315, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L315
namespace L316
def p : Pc234 where
  lo := CT755Cell0.leafLo ⟨316, by decide⟩
  hi := CT755Cell0.leafHi ⟨316, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨316, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L316
namespace L317
def p : Pc234 where
  lo := CT755Cell0.leafLo ⟨317, by decide⟩
  hi := CT755Cell0.leafHi ⟨317, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨317, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L317
namespace L319
def p : Pc234 where
  lo := CT755Cell0.leafLo ⟨319, by decide⟩
  hi := CT755Cell0.leafHi ⟨319, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(8555999 : Int), 639999⟩, ⟨(3651287 : Int), 319999⟩, ⟨(4152657 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 63999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨319, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L319
namespace L324
def p : Pc234 where
  lo := CT755Cell0.leafLo ⟨324, by decide⟩
  hi := CT755Cell0.leafHi ⟨324, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(16359943 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨324, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L324
namespace L326
def p : Pc234 where
  lo := CT755Cell0.leafLo ⟨326, by decide⟩
  hi := CT755Cell0.leafHi ⟨326, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨326, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L326
namespace L328
def p : Pc234 where
  lo := CT755Cell0.leafLo ⟨328, by decide⟩
  hi := CT755Cell0.leafHi ⟨328, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(16359943 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨328, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L328
namespace L333
def p : Pc234 where
  lo := CT755Cell0.leafLo ⟨333, by decide⟩
  hi := CT755Cell0.leafHi ⟨333, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(8555999 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨333, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L333
namespace L334
def p : Pc234 where
  lo := CT755Cell0.leafLo ⟨334, by decide⟩
  hi := CT755Cell0.leafHi ⟨334, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(8555999 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨334, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L334
namespace L335
def p : Pc234 where
  lo := CT755Cell0.leafLo ⟨335, by decide⟩
  hi := CT755Cell0.leafHi ⟨335, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(8555999 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨335, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L335
namespace L336
def p : Pc234 where
  lo := CT755Cell0.leafLo ⟨336, by decide⟩
  hi := CT755Cell0.leafHi ⟨336, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(8555999 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨336, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L336
namespace L339
def p : Pc234 where
  lo := CT755Cell0.leafLo ⟨339, by decide⟩
  hi := CT755Cell0.leafHi ⟨339, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨339, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L339
namespace L342
def p : Pc234 where
  lo := CT755Cell0.leafLo ⟨342, by decide⟩
  hi := CT755Cell0.leafHi ⟨342, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(16359943 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨342, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L342
namespace L346
def p : Pc234 where
  lo := CT755Cell0.leafLo ⟨346, by decide⟩
  hi := CT755Cell0.leafHi ⟨346, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(16359943 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨346, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L346
namespace L348
def p : Pc234 where
  lo := CT755Cell0.leafLo ⟨348, by decide⟩
  hi := CT755Cell0.leafHi ⟨348, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨348, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L348
namespace L354
def p : Pc234 where
  lo := CT755Cell0.leafLo ⟨354, by decide⟩
  hi := CT755Cell0.leafHi ⟨354, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(11469 : Int), 2499⟩, ⟨(8555999 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨354, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L354
namespace L355
def p : Pc234 where
  lo := CT755Cell0.leafLo ⟨355, by decide⟩
  hi := CT755Cell0.leafHi ⟨355, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(30283 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(8555999 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨355, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L355
namespace L356
def p : Pc234 where
  lo := CT755Cell0.leafLo ⟨356, by decide⟩
  hi := CT755Cell0.leafHi ⟨356, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(11469 : Int), 2499⟩, ⟨(8555999 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨356, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L356
namespace L357
def p : Pc234 where
  lo := CT755Cell0.leafLo ⟨357, by decide⟩
  hi := CT755Cell0.leafHi ⟨357, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(8555999 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨357, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L357
namespace L367
def p : Pc234 where
  lo := CT755Cell0.leafLo ⟨367, by decide⟩
  hi := CT755Cell0.leafHi ⟨367, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(8555999 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨367, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L367
namespace L371
def p : Pc234 where
  lo := CT755Cell0.leafLo ⟨371, by decide⟩
  hi := CT755Cell0.leafHi ⟨371, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(8555999 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨371, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L371
namespace L377
def p : Pc234 where
  lo := CT755Cell0.leafLo ⟨377, by decide⟩
  hi := CT755Cell0.leafHi ⟨377, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(6469 : Int), 1249⟩, ⟨(4654027 : Int), 319999⟩, ⟨(3651287 : Int), 319999⟩, ⟨(4152657 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 1249⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 63999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨377, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L377
namespace L378
def p : Pc234 where
  lo := CT755Cell0.leafLo ⟨378, by decide⟩
  hi := CT755Cell0.leafHi ⟨378, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(4654027 : Int), 319999⟩, ⟨(3651287 : Int), 319999⟩, ⟨(4152657 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 63999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨378, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L378
namespace L379
def p : Pc234 where
  lo := CT755Cell0.leafLo ⟨379, by decide⟩
  hi := CT755Cell0.leafHi ⟨379, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(9057369 : Int), 639999⟩, ⟨(3651287 : Int), 319999⟩, ⟨(4152657 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 63999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨379, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L379
namespace L381
def p : Pc234 where
  lo := CT755Cell0.leafLo ⟨381, by decide⟩
  hi := CT755Cell0.leafHi ⟨381, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(6469 : Int), 1249⟩, ⟨(4654027 : Int), 319999⟩, ⟨(3651287 : Int), 319999⟩, ⟨(4152657 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 1249⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 63999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨381, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L381
namespace L382
def p : Pc234 where
  lo := CT755Cell0.leafLo ⟨382, by decide⟩
  hi := CT755Cell0.leafHi ⟨382, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(4654027 : Int), 319999⟩, ⟨(3651287 : Int), 319999⟩, ⟨(4152657 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 63999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨382, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L382
namespace L383
def p : Pc234 where
  lo := CT755Cell0.leafLo ⟨383, by decide⟩
  hi := CT755Cell0.leafHi ⟨383, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(9057369 : Int), 639999⟩, ⟨(3651287 : Int), 319999⟩, ⟨(4152657 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 63999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨383, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L383
namespace L391
def p : Pc234 where
  lo := CT755Cell1.leafLo ⟨5, by decide⟩
  hi := CT755Cell1.leafHi ⟨5, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(8555999 : Int), 639999⟩, ⟨(4152657 : Int), 319999⟩, ⟨(1003118487 : Int), 79999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 63999⟩, ⟨(39758641 : Int), 79999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨5, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L391
namespace L402
def p : Pc234 where
  lo := CT755Cell1.leafLo ⟨16, by decide⟩
  hi := CT755Cell1.leafHi ⟨16, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(8555999 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(1003118487 : Int), 79999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(39758641 : Int), 79999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨16, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L402
namespace L403
def p : Pc234 where
  lo := CT755Cell1.leafLo ⟨17, by decide⟩
  hi := CT755Cell1.leafHi ⟨17, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(8555999 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(1003118487 : Int), 79999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(39758641 : Int), 79999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨17, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L403
namespace L433
def p : Pc234 where
  lo := CT755Cell1.leafLo ⟨47, by decide⟩
  hi := CT755Cell1.leafHi ⟨47, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(8555999 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(1003118487 : Int), 79999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(39758641 : Int), 79999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨47, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L433
namespace L443
def p : Pc234 where
  lo := CT755Cell1.leafLo ⟨57, by decide⟩
  hi := CT755Cell1.leafHi ⟨57, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(1003118487 : Int), 79999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(39758641 : Int), 79999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨57, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L443
namespace L444
def p : Pc234 where
  lo := CT755Cell1.leafLo ⟨58, by decide⟩
  hi := CT755Cell1.leafHi ⟨58, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(1003118487 : Int), 79999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(39758641 : Int), 79999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨58, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L444
namespace L445
def p : Pc234 where
  lo := CT755Cell1.leafLo ⟨59, by decide⟩
  hi := CT755Cell1.leafHi ⟨59, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(1003118487 : Int), 79999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(39758641 : Int), 79999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨59, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L445
namespace L446
def p : Pc234 where
  lo := CT755Cell1.leafLo ⟨60, by decide⟩
  hi := CT755Cell1.leafHi ⟨60, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(1003118487 : Int), 79999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(39758641 : Int), 79999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨60, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L446
namespace L449
def p : Pc234 where
  lo := CT755Cell1.leafLo ⟨63, by decide⟩
  hi := CT755Cell1.leafHi ⟨63, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(8555999 : Int), 639999⟩, ⟨(4152657 : Int), 319999⟩, ⟨(1003118487 : Int), 79999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 63999⟩, ⟨(39758641 : Int), 79999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨63, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L449
namespace L458
def p : Pc234 where
  lo := CT755Cell1.leafLo ⟨72, by decide⟩
  hi := CT755Cell1.leafHi ⟨72, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(1003118487 : Int), 79999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(39758641 : Int), 79999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨72, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L458
namespace L468
def p : Pc234 where
  lo := CT755Cell1.leafLo ⟨82, by decide⟩
  hi := CT755Cell1.leafHi ⟨82, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(8555999 : Int), 639999⟩, ⟨(1003118487 : Int), 79999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(39758641 : Int), 79999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨82, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L468
namespace L475
def p : Pc234 where
  lo := CT755Cell1.leafLo ⟨89, by decide⟩
  hi := CT755Cell1.leafHi ⟨89, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(16359943 : Int), 1279999⟩, ⟨(8555999 : Int), 639999⟩, ⟨(409199123 : Int), 31999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(39758641 : Int), 159999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨89, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L475
namespace L477
def p : Pc234 where
  lo := CT755Cell1.leafLo ⟨91, by decide⟩
  hi := CT755Cell1.leafHi ⟨91, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(8555999 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(1003118487 : Int), 79999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(39758641 : Int), 79999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨91, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L477
namespace L478
def p : Pc234 where
  lo := CT755Cell1.leafLo ⟨92, by decide⟩
  hi := CT755Cell1.leafHi ⟨92, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(8555999 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(1003118487 : Int), 79999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(39758641 : Int), 79999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨92, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L478
namespace L479
def p : Pc234 where
  lo := CT755Cell1.leafLo ⟨93, by decide⟩
  hi := CT755Cell1.leafHi ⟨93, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(8555999 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(1003118487 : Int), 79999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(39758641 : Int), 79999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨93, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L479
namespace L480
def p : Pc234 where
  lo := CT755Cell1.leafLo ⟨94, by decide⟩
  hi := CT755Cell1.leafHi ⟨94, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(8555999 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(1003118487 : Int), 79999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(39758641 : Int), 79999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨94, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L480
namespace L481
def p : Pc234 where
  lo := CT755Cell1.leafLo ⟨95, by decide⟩
  hi := CT755Cell1.leafHi ⟨95, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(8555999 : Int), 639999⟩, ⟨(8555999 : Int), 639999⟩, ⟨(1003118487 : Int), 79999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(39758641 : Int), 79999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨95, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L481
namespace L482
def p : Pc234 where
  lo := CT755Cell1.leafLo ⟨96, by decide⟩
  hi := CT755Cell1.leafHi ⟨96, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(8555999 : Int), 639999⟩, ⟨(8555999 : Int), 639999⟩, ⟨(1003118487 : Int), 79999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(39758641 : Int), 79999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨96, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L482
namespace L483
def p : Pc234 where
  lo := CT755Cell1.leafLo ⟨97, by decide⟩
  hi := CT755Cell1.leafHi ⟨97, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(8555999 : Int), 639999⟩, ⟨(8555999 : Int), 639999⟩, ⟨(1003118487 : Int), 79999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(39758641 : Int), 79999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨97, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L483
namespace L484
def p : Pc234 where
  lo := CT755Cell1.leafLo ⟨98, by decide⟩
  hi := CT755Cell1.leafHi ⟨98, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(8555999 : Int), 639999⟩, ⟨(8555999 : Int), 639999⟩, ⟨(1003118487 : Int), 79999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(39758641 : Int), 79999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨98, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L484
namespace L486
def p : Pc234 where
  lo := CT755Cell1.leafLo ⟨100, by decide⟩
  hi := CT755Cell1.leafHi ⟨100, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(1003118487 : Int), 79999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(39758641 : Int), 79999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨100, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L486
namespace L492
def p : Pc234 where
  lo := CT755Cell1.leafLo ⟨106, by decide⟩
  hi := CT755Cell1.leafHi ⟨106, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(16359943 : Int), 1279999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(409199123 : Int), 31999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(39758641 : Int), 159999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨106, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L492
namespace L496
def p : Pc234 where
  lo := CT755Cell1.leafLo ⟨110, by decide⟩
  hi := CT755Cell1.leafHi ⟨110, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(1003118487 : Int), 79999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(39758641 : Int), 79999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨110, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L496
namespace L501
def p : Pc234 where
  lo := CT755Cell1.leafLo ⟨115, by decide⟩
  hi := CT755Cell1.leafHi ⟨115, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(16359943 : Int), 1279999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(409199123 : Int), 31999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(39758641 : Int), 159999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨115, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L501
namespace L505
def p : Pc234 where
  lo := CT755Cell1.leafLo ⟨119, by decide⟩
  hi := CT755Cell1.leafHi ⟨119, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(11469 : Int), 2499⟩, ⟨(8555999 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(1003118487 : Int), 79999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(39758641 : Int), 79999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨119, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L505
namespace L506
def p : Pc234 where
  lo := CT755Cell1.leafLo ⟨120, by decide⟩
  hi := CT755Cell1.leafHi ⟨120, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(30283 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(8555999 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(1003118487 : Int), 79999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(39758641 : Int), 79999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨120, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L506
namespace L507
def p : Pc234 where
  lo := CT755Cell1.leafLo ⟨121, by decide⟩
  hi := CT755Cell1.leafHi ⟨121, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(11469 : Int), 2499⟩, ⟨(8555999 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(1003118487 : Int), 79999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(39758641 : Int), 79999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨121, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L507
namespace L508
def p : Pc234 where
  lo := CT755Cell1.leafLo ⟨122, by decide⟩
  hi := CT755Cell1.leafHi ⟨122, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(8555999 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(1003118487 : Int), 79999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(39758641 : Int), 79999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨122, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L508
namespace L526
def p : Pc234 where
  lo := CT755Cell1.leafLo ⟨140, by decide⟩
  hi := CT755Cell1.leafHi ⟨140, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(8555999 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(1003118487 : Int), 79999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(39758641 : Int), 79999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨140, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L526
namespace L530
def p : Pc234 where
  lo := CT755Cell1.leafLo ⟨144, by decide⟩
  hi := CT755Cell1.leafHi ⟨144, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(8555999 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(1003118487 : Int), 79999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(39758641 : Int), 79999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨144, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L530
namespace L533
def p : Pc234 where
  lo := CT755Cell1.leafLo ⟨147, by decide⟩
  hi := CT755Cell1.leafHi ⟨147, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(8555999 : Int), 639999⟩, ⟨(8555999 : Int), 639999⟩, ⟨(1003118487 : Int), 79999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(39758641 : Int), 79999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨147, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L533
namespace L537
def p : Pc234 where
  lo := CT755Cell1.leafLo ⟨151, by decide⟩
  hi := CT755Cell1.leafHi ⟨151, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(8555999 : Int), 639999⟩, ⟨(8555999 : Int), 639999⟩, ⟨(1003118487 : Int), 79999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(39758641 : Int), 79999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨151, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L537
namespace L571
def p : Pc234 where
  lo := CT755Cell2.leafLo ⟨16, by decide⟩
  hi := CT755Cell2.leafHi ⟨16, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(8555999 : Int), 639999⟩, ⟨(4152657 : Int), 319999⟩, ⟨(544351173 : Int), 39999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell2.leafB ⟨16, by decide⟩).mem x) :
    0 < Fc234.Fcert x :=
  p2_leaf_target_pos_c234 (certc234 p) ctxC leafCheck leafShape x hx
end L571
end

end P2Lc234B0
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
