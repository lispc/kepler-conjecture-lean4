/-
P2Lc126B2 — lane `t11-222-srccompact-w1` (2026-12-07).

Branch `c126` leaf batch 2: 100 leaves (global indices 1929–3715), cells [11, 16, 17, 18, 21].
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Templates
import Kepler.Text.TaylorCert.PackedToNLI6LeafKitK
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT11
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT16
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT17
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT18
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT21

namespace Kepler.Text.TaylorSecond.NLI6.T11Pilot755
namespace P2Lc126B2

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

namespace L1929
def p : Pc126 where
  lo := CT755Cell11.leafLo ⟨19, by decide⟩
  hi := CT755Cell11.leafHi ⟨19, by decide⟩
  cq := ![⟨(48768461 : Int), 9999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨19, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L1929
namespace L1931
def p : Pc126 where
  lo := CT755Cell11.leafLo ⟨21, by decide⟩
  hi := CT755Cell11.leafHi ⟨21, by decide⟩
  cq := ![⟨(126305383 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨21, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L1931
namespace L1932
def p : Pc126 where
  lo := CT755Cell11.leafLo ⟨22, by decide⟩
  hi := CT755Cell11.leafHi ⟨22, by decide⟩
  cq := ![⟨(48768461 : Int), 9999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨22, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L1932
namespace L1934
def p : Pc126 where
  lo := CT755Cell11.leafLo ⟨24, by decide⟩
  hi := CT755Cell11.leafHi ⟨24, by decide⟩
  cq := ![⟨(126305383 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨24, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L1934
namespace L1967
def p : Pc126 where
  lo := CT755Cell11.leafLo ⟨57, by decide⟩
  hi := CT755Cell11.leafHi ⟨57, by decide⟩
  cq := ![⟨(48768461 : Int), 9999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨57, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L1967
namespace L1969
def p : Pc126 where
  lo := CT755Cell11.leafLo ⟨59, by decide⟩
  hi := CT755Cell11.leafHi ⟨59, by decide⟩
  cq := ![⟨(126305383 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨59, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L1969
namespace L1970
def p : Pc126 where
  lo := CT755Cell11.leafLo ⟨60, by decide⟩
  hi := CT755Cell11.leafHi ⟨60, by decide⟩
  cq := ![⟨(48768461 : Int), 9999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨60, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L1970
namespace L1972
def p : Pc126 where
  lo := CT755Cell11.leafLo ⟨62, by decide⟩
  hi := CT755Cell11.leafHi ⟨62, by decide⟩
  cq := ![⟨(126305383 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨62, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L1972
namespace L1984
def p : Pc126 where
  lo := CT755Cell11.leafLo ⟨74, by decide⟩
  hi := CT755Cell11.leafHi ⟨74, by decide⟩
  cq := ![⟨(208768461 : Int), 49999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨74, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L1984
namespace L1986
def p : Pc126 where
  lo := CT755Cell11.leafLo ⟨76, by decide⟩
  hi := CT755Cell11.leafHi ⟨76, by decide⟩
  cq := ![⟨(108768461 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨76, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L1986
namespace L1987
def p : Pc126 where
  lo := CT755Cell11.leafLo ⟨77, by decide⟩
  hi := CT755Cell11.leafHi ⟨77, by decide⟩
  cq := ![⟨(208768461 : Int), 49999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨77, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L1987
namespace L1989
def p : Pc126 where
  lo := CT755Cell11.leafLo ⟨79, by decide⟩
  hi := CT755Cell11.leafHi ⟨79, by decide⟩
  cq := ![⟨(108768461 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨79, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L1989
namespace L2009
def p : Pc126 where
  lo := CT755Cell11.leafLo ⟨99, by decide⟩
  hi := CT755Cell11.leafHi ⟨99, by decide⟩
  cq := ![⟨(108768461 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨99, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L2009
namespace L2012
def p : Pc126 where
  lo := CT755Cell11.leafLo ⟨102, by decide⟩
  hi := CT755Cell11.leafHi ⟨102, by decide⟩
  cq := ![⟨(108768461 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨102, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L2012
namespace L2014
def p : Pc126 where
  lo := CT755Cell11.leafLo ⟨104, by decide⟩
  hi := CT755Cell11.leafHi ⟨104, by decide⟩
  cq := ![⟨(108768461 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨104, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L2014
namespace L2016
def p : Pc126 where
  lo := CT755Cell11.leafLo ⟨106, by decide⟩
  hi := CT755Cell11.leafHi ⟨106, by decide⟩
  cq := ![⟨(48768461 : Int), 9999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨106, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L2016
namespace L2018
def p : Pc126 where
  lo := CT755Cell11.leafLo ⟨108, by decide⟩
  hi := CT755Cell11.leafHi ⟨108, by decide⟩
  cq := ![⟨(126305383 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨108, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L2018
namespace L2019
def p : Pc126 where
  lo := CT755Cell11.leafLo ⟨109, by decide⟩
  hi := CT755Cell11.leafHi ⟨109, by decide⟩
  cq := ![⟨(48768461 : Int), 9999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨109, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L2019
namespace L2021
def p : Pc126 where
  lo := CT755Cell11.leafLo ⟨111, by decide⟩
  hi := CT755Cell11.leafHi ⟨111, by decide⟩
  cq := ![⟨(126305383 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨111, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L2021
namespace L2023
def p : Pc126 where
  lo := CT755Cell11.leafLo ⟨113, by decide⟩
  hi := CT755Cell11.leafHi ⟨113, by decide⟩
  cq := ![⟨(126305383 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨113, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L2023
namespace L2025
def p : Pc126 where
  lo := CT755Cell11.leafLo ⟨115, by decide⟩
  hi := CT755Cell11.leafHi ⟨115, by decide⟩
  cq := ![⟨(126305383 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨115, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L2025
namespace L2031
def p : Pc126 where
  lo := CT755Cell11.leafLo ⟨121, by decide⟩
  hi := CT755Cell11.leafHi ⟨121, by decide⟩
  cq := ![⟨(126305383 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨121, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L2031
namespace L2033
def p : Pc126 where
  lo := CT755Cell11.leafLo ⟨123, by decide⟩
  hi := CT755Cell11.leafHi ⟨123, by decide⟩
  cq := ![⟨(126305383 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨123, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L2033
namespace L2037
def p : Pc126 where
  lo := CT755Cell11.leafLo ⟨127, by decide⟩
  hi := CT755Cell11.leafHi ⟨127, by decide⟩
  cq := ![⟨(208768461 : Int), 49999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨127, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L2037
namespace L2039
def p : Pc126 where
  lo := CT755Cell11.leafLo ⟨129, by decide⟩
  hi := CT755Cell11.leafHi ⟨129, by decide⟩
  cq := ![⟨(108768461 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨129, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L2039
namespace L2040
def p : Pc126 where
  lo := CT755Cell11.leafLo ⟨130, by decide⟩
  hi := CT755Cell11.leafHi ⟨130, by decide⟩
  cq := ![⟨(208768461 : Int), 49999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨130, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L2040
namespace L2042
def p : Pc126 where
  lo := CT755Cell11.leafLo ⟨132, by decide⟩
  hi := CT755Cell11.leafHi ⟨132, by decide⟩
  cq := ![⟨(108768461 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨132, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L2042
namespace L2065
def p : Pc126 where
  lo := CT755Cell11.leafLo ⟨155, by decide⟩
  hi := CT755Cell11.leafHi ⟨155, by decide⟩
  cq := ![⟨(108768461 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨155, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L2065
namespace L2067
def p : Pc126 where
  lo := CT755Cell11.leafLo ⟨157, by decide⟩
  hi := CT755Cell11.leafHi ⟨157, by decide⟩
  cq := ![⟨(208768461 : Int), 49999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨157, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L2067
namespace L2069
def p : Pc126 where
  lo := CT755Cell11.leafLo ⟨159, by decide⟩
  hi := CT755Cell11.leafHi ⟨159, by decide⟩
  cq := ![⟨(108768461 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨159, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L2069
namespace L2070
def p : Pc126 where
  lo := CT755Cell11.leafLo ⟨160, by decide⟩
  hi := CT755Cell11.leafHi ⟨160, by decide⟩
  cq := ![⟨(208768461 : Int), 49999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨160, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L2070
namespace L2072
def p : Pc126 where
  lo := CT755Cell11.leafLo ⟨162, by decide⟩
  hi := CT755Cell11.leafHi ⟨162, by decide⟩
  cq := ![⟨(108768461 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨162, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L2072
namespace L2074
def p : Pc126 where
  lo := CT755Cell11.leafLo ⟨164, by decide⟩
  hi := CT755Cell11.leafHi ⟨164, by decide⟩
  cq := ![⟨(48768461 : Int), 9999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨164, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L2074
namespace L2076
def p : Pc126 where
  lo := CT755Cell11.leafLo ⟨166, by decide⟩
  hi := CT755Cell11.leafHi ⟨166, by decide⟩
  cq := ![⟨(126305383 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨166, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L2076
namespace L2077
def p : Pc126 where
  lo := CT755Cell11.leafLo ⟨167, by decide⟩
  hi := CT755Cell11.leafHi ⟨167, by decide⟩
  cq := ![⟨(48768461 : Int), 9999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨167, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L2077
namespace L2079
def p : Pc126 where
  lo := CT755Cell11.leafLo ⟨169, by decide⟩
  hi := CT755Cell11.leafHi ⟨169, by decide⟩
  cq := ![⟨(126305383 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨169, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L2079
namespace L2081
def p : Pc126 where
  lo := CT755Cell11.leafLo ⟨171, by decide⟩
  hi := CT755Cell11.leafHi ⟨171, by decide⟩
  cq := ![⟨(126305383 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨171, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L2081
namespace L2083
def p : Pc126 where
  lo := CT755Cell11.leafLo ⟨173, by decide⟩
  hi := CT755Cell11.leafHi ⟨173, by decide⟩
  cq := ![⟨(126305383 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨173, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L2083
namespace L2090
def p : Pc126 where
  lo := CT755Cell11.leafLo ⟨180, by decide⟩
  hi := CT755Cell11.leafHi ⟨180, by decide⟩
  cq := ![⟨(126305383 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨180, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L2090
namespace L2091
def p : Pc126 where
  lo := CT755Cell11.leafLo ⟨181, by decide⟩
  hi := CT755Cell11.leafHi ⟨181, by decide⟩
  cq := ![⟨(48768461 : Int), 9999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨181, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L2091
namespace L2093
def p : Pc126 where
  lo := CT755Cell11.leafLo ⟨183, by decide⟩
  hi := CT755Cell11.leafHi ⟨183, by decide⟩
  cq := ![⟨(126305383 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨183, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L2093
namespace L2707
def p : Pc126 where
  lo := CT755Cell16.leafLo ⟨2, by decide⟩
  hi := CT755Cell16.leafHi ⟨2, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(15737181 : Int), 1249999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(1955343 : Int), 4999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨2, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L2707
namespace L2708
def p : Pc126 where
  lo := CT755Cell16.leafLo ⟨3, by decide⟩
  hi := CT755Cell16.leafHi ⟨3, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(15737181 : Int), 1249999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(1955343 : Int), 4999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨3, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L2708
namespace L2711
def p : Pc126 where
  lo := CT755Cell16.leafLo ⟨6, by decide⟩
  hi := CT755Cell16.leafHi ⟨6, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(15737181 : Int), 1249999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(1955343 : Int), 4999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨6, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L2711
namespace L2712
def p : Pc126 where
  lo := CT755Cell16.leafLo ⟨7, by decide⟩
  hi := CT755Cell16.leafHi ⟨7, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(15737181 : Int), 1249999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(1955343 : Int), 4999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨7, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L2712
namespace L2715
def p : Pc126 where
  lo := CT755Cell16.leafLo ⟨10, by decide⟩
  hi := CT755Cell16.leafHi ⟨10, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(15737181 : Int), 1249999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(1955343 : Int), 4999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨10, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L2715
namespace L2716
def p : Pc126 where
  lo := CT755Cell16.leafLo ⟨11, by decide⟩
  hi := CT755Cell16.leafHi ⟨11, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(15737181 : Int), 1249999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(1955343 : Int), 4999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨11, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L2716
namespace L2719
def p : Pc126 where
  lo := CT755Cell16.leafLo ⟨14, by decide⟩
  hi := CT755Cell16.leafHi ⟨14, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(15737181 : Int), 1249999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(1955343 : Int), 4999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨14, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L2719
namespace L2720
def p : Pc126 where
  lo := CT755Cell16.leafLo ⟨15, by decide⟩
  hi := CT755Cell16.leafHi ⟨15, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(15737181 : Int), 1249999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(1955343 : Int), 4999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨15, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L2720
namespace L2723
def p : Pc126 where
  lo := CT755Cell16.leafLo ⟨18, by decide⟩
  hi := CT755Cell16.leafHi ⟨18, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(11469 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(15737181 : Int), 1249999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(1955343 : Int), 4999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨18, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L2723
namespace L2742
def p : Pc126 where
  lo := CT755Cell16.leafLo ⟨37, by decide⟩
  hi := CT755Cell16.leafHi ⟨37, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(11469 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(15737181 : Int), 1249999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(1955343 : Int), 4999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨37, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L2742
namespace L2763
def p : Pc126 where
  lo := CT755Cell16.leafLo ⟨58, by decide⟩
  hi := CT755Cell16.leafHi ⟨58, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14407 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(15737181 : Int), 1249999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(1955343 : Int), 4999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨58, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L2763
namespace L2773
def p : Pc126 where
  lo := CT755Cell16.leafLo ⟨68, by decide⟩
  hi := CT755Cell16.leafHi ⟨68, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14407 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(15737181 : Int), 1249999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(1955343 : Int), 4999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨68, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L2773
namespace L2783
def p : Pc126 where
  lo := CT755Cell16.leafLo ⟨78, by decide⟩
  hi := CT755Cell16.leafHi ⟨78, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(15737181 : Int), 1249999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(1955343 : Int), 4999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨78, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L2783
namespace L2799
def p : Pc126 where
  lo := CT755Cell16.leafLo ⟨94, by decide⟩
  hi := CT755Cell16.leafHi ⟨94, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(15737181 : Int), 1249999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(1955343 : Int), 4999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨94, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L2799
namespace L2820
def p : Pc126 where
  lo := CT755Cell16.leafLo ⟨115, by decide⟩
  hi := CT755Cell16.leafHi ⟨115, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(15737181 : Int), 1249999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(1955343 : Int), 4999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨115, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L2820
namespace L2828
def p : Pc126 where
  lo := CT755Cell16.leafLo ⟨123, by decide⟩
  hi := CT755Cell16.leafHi ⟨123, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(15737181 : Int), 1249999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(1955343 : Int), 4999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨123, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L2828
namespace L2873
def p : Pc126 where
  lo := CT755Cell16.leafLo ⟨168, by decide⟩
  hi := CT755Cell16.leafHi ⟨168, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(15737181 : Int), 1249999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(1955343 : Int), 4999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨168, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L2873
namespace L2874
def p : Pc126 where
  lo := CT755Cell16.leafLo ⟨169, by decide⟩
  hi := CT755Cell16.leafHi ⟨169, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(15737181 : Int), 1249999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(1955343 : Int), 4999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨169, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L2874
namespace L2877
def p : Pc126 where
  lo := CT755Cell16.leafLo ⟨172, by decide⟩
  hi := CT755Cell16.leafHi ⟨172, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(15737181 : Int), 1249999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(1955343 : Int), 4999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨172, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L2877
namespace L2878
def p : Pc126 where
  lo := CT755Cell16.leafLo ⟨173, by decide⟩
  hi := CT755Cell16.leafHi ⟨173, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(15737181 : Int), 1249999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(1955343 : Int), 4999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨173, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L2878
namespace L2881
def p : Pc126 where
  lo := CT755Cell16.leafLo ⟨176, by decide⟩
  hi := CT755Cell16.leafHi ⟨176, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(15737181 : Int), 1249999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(1955343 : Int), 4999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨176, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L2881
namespace L2882
def p : Pc126 where
  lo := CT755Cell16.leafLo ⟨177, by decide⟩
  hi := CT755Cell16.leafHi ⟨177, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(15737181 : Int), 1249999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(1955343 : Int), 4999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨177, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L2882
namespace L2885
def p : Pc126 where
  lo := CT755Cell16.leafLo ⟨180, by decide⟩
  hi := CT755Cell16.leafHi ⟨180, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(15737181 : Int), 1249999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(1955343 : Int), 4999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨180, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L2885
namespace L2886
def p : Pc126 where
  lo := CT755Cell16.leafLo ⟨181, by decide⟩
  hi := CT755Cell16.leafHi ⟨181, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(15737181 : Int), 1249999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(1955343 : Int), 4999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨181, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L2886
namespace L2889
def p : Pc126 where
  lo := CT755Cell16.leafLo ⟨184, by decide⟩
  hi := CT755Cell16.leafHi ⟨184, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(11469 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(15737181 : Int), 1249999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(1955343 : Int), 4999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨184, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L2889
namespace L2910
def p : Pc126 where
  lo := CT755Cell16.leafLo ⟨205, by decide⟩
  hi := CT755Cell16.leafHi ⟨205, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(11469 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(15737181 : Int), 1249999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(1955343 : Int), 4999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨205, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L2910
namespace L2932
def p : Pc126 where
  lo := CT755Cell16.leafLo ⟨227, by decide⟩
  hi := CT755Cell16.leafHi ⟨227, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14407 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(15737181 : Int), 1249999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(1955343 : Int), 4999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨227, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L2932
namespace L2942
def p : Pc126 where
  lo := CT755Cell16.leafLo ⟨237, by decide⟩
  hi := CT755Cell16.leafHi ⟨237, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14407 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(15737181 : Int), 1249999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(1955343 : Int), 4999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨237, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L2942
namespace L2955
def p : Pc126 where
  lo := CT755Cell16.leafLo ⟨250, by decide⟩
  hi := CT755Cell16.leafHi ⟨250, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(15737181 : Int), 1249999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(1955343 : Int), 4999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨250, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L2955
namespace L2978
def p : Pc126 where
  lo := CT755Cell16.leafLo ⟨273, by decide⟩
  hi := CT755Cell16.leafHi ⟨273, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(15737181 : Int), 1249999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(1955343 : Int), 4999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨273, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L2978
namespace L2997
def p : Pc126 where
  lo := CT755Cell16.leafLo ⟨292, by decide⟩
  hi := CT755Cell16.leafHi ⟨292, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(15737181 : Int), 1249999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(1955343 : Int), 4999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨292, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L2997
namespace L3006
def p : Pc126 where
  lo := CT755Cell16.leafLo ⟨301, by decide⟩
  hi := CT755Cell16.leafHi ⟨301, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(15737181 : Int), 1249999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(1955343 : Int), 4999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell16.leafB ⟨301, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L3006
namespace L3064
def p : Pc126 where
  lo := CT755Cell17.leafLo ⟨1, by decide⟩
  hi := CT755Cell17.leafHi ⟨1, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(6469 : Int), 1249⟩, ⟨(3149917 : Int), 319999⟩, ⟨(3651287 : Int), 319999⟩, ⟨(243923387 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 1249⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 19999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell17.leafB ⟨1, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L3064
namespace L3066
def p : Pc126 where
  lo := CT755Cell17.leafLo ⟨3, by decide⟩
  hi := CT755Cell17.leafHi ⟨3, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(11469 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(243923387 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 19999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell17.leafB ⟨3, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L3066
namespace L3077
def p : Pc126 where
  lo := CT755Cell17.leafLo ⟨14, by decide⟩
  hi := CT755Cell17.leafHi ⟨14, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(11469 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(243923387 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 19999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell17.leafB ⟨14, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L3077
namespace L3089
def p : Pc126 where
  lo := CT755Cell17.leafLo ⟨26, by decide⟩
  hi := CT755Cell17.leafHi ⟨26, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14407 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(243923387 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 19999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell17.leafB ⟨26, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L3089
namespace L3095
def p : Pc126 where
  lo := CT755Cell17.leafLo ⟨32, by decide⟩
  hi := CT755Cell17.leafHi ⟨32, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14407 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(243923387 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 19999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell17.leafB ⟨32, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L3095
namespace L3101
def p : Pc126 where
  lo := CT755Cell17.leafLo ⟨38, by decide⟩
  hi := CT755Cell17.leafHi ⟨38, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(243923387 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 19999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell17.leafB ⟨38, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L3101
namespace L3111
def p : Pc126 where
  lo := CT755Cell17.leafLo ⟨48, by decide⟩
  hi := CT755Cell17.leafHi ⟨48, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(243923387 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 19999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell17.leafB ⟨48, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L3111
namespace L3115
def p : Pc126 where
  lo := CT755Cell17.leafLo ⟨52, by decide⟩
  hi := CT755Cell17.leafHi ⟨52, by decide⟩
  cq := ![⟨(53221 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(243923387 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 19999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell17.leafB ⟨52, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L3115
namespace L3121
def p : Pc126 where
  lo := CT755Cell17.leafLo ⟨58, by decide⟩
  hi := CT755Cell17.leafHi ⟨58, by decide⟩
  cq := ![⟨(59097 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(243923387 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 19999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell17.leafB ⟨58, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L3121
namespace L3127
def p : Pc126 where
  lo := CT755Cell17.leafLo ⟨64, by decide⟩
  hi := CT755Cell17.leafHi ⟨64, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(243923387 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 19999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell17.leafB ⟨64, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L3127
namespace L3132
def p : Pc126 where
  lo := CT755Cell17.leafLo ⟨69, by decide⟩
  hi := CT755Cell17.leafHi ⟨69, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(243923387 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 19999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell17.leafB ⟨69, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L3132
namespace L3160
def p : Pc126 where
  lo := CT755Cell17.leafLo ⟨97, by decide⟩
  hi := CT755Cell17.leafHi ⟨97, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(6469 : Int), 1249⟩, ⟨(3651287 : Int), 319999⟩, ⟨(3651287 : Int), 319999⟩, ⟨(243923387 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 1249⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 19999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell17.leafB ⟨97, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L3160
namespace L3162
def p : Pc126 where
  lo := CT755Cell17.leafLo ⟨99, by decide⟩
  hi := CT755Cell17.leafHi ⟨99, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(11469 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(243923387 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 19999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell17.leafB ⟨99, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L3162
namespace L3177
def p : Pc126 where
  lo := CT755Cell17.leafLo ⟨114, by decide⟩
  hi := CT755Cell17.leafHi ⟨114, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(11469 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(243923387 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 19999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell17.leafB ⟨114, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L3177
namespace L3196
def p : Pc126 where
  lo := CT755Cell17.leafLo ⟨133, by decide⟩
  hi := CT755Cell17.leafHi ⟨133, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14407 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(243923387 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 19999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell17.leafB ⟨133, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L3196
namespace L3203
def p : Pc126 where
  lo := CT755Cell17.leafLo ⟨140, by decide⟩
  hi := CT755Cell17.leafHi ⟨140, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14407 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(243923387 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 19999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell17.leafB ⟨140, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L3203
namespace L3210
def p : Pc126 where
  lo := CT755Cell17.leafLo ⟨147, by decide⟩
  hi := CT755Cell17.leafHi ⟨147, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(243923387 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 19999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell17.leafB ⟨147, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L3210
namespace L3212
def p : Pc126 where
  lo := CT755Cell17.leafLo ⟨149, by decide⟩
  hi := CT755Cell17.leafHi ⟨149, by decide⟩
  cq := ![⟨(53221 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(243923387 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 19999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell17.leafB ⟨149, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L3212
namespace L3215
def p : Pc126 where
  lo := CT755Cell17.leafLo ⟨152, by decide⟩
  hi := CT755Cell17.leafHi ⟨152, by decide⟩
  cq := ![⟨(53221 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(243923387 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 19999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell17.leafB ⟨152, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L3215
namespace L3219
def p : Pc126 where
  lo := CT755Cell17.leafLo ⟨156, by decide⟩
  hi := CT755Cell17.leafHi ⟨156, by decide⟩
  cq := ![⟨(59097 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(243923387 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 19999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell17.leafB ⟨156, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L3219
namespace L3228
def p : Pc126 where
  lo := CT755Cell17.leafLo ⟨165, by decide⟩
  hi := CT755Cell17.leafHi ⟨165, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(243923387 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 19999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell17.leafB ⟨165, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L3228
namespace L3230
def p : Pc126 where
  lo := CT755Cell17.leafLo ⟨167, by decide⟩
  hi := CT755Cell17.leafHi ⟨167, by decide⟩
  cq := ![⟨(53221 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(243923387 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 19999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell17.leafB ⟨167, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L3230
namespace L3245
def p : Pc126 where
  lo := CT755Cell17.leafLo ⟨182, by decide⟩
  hi := CT755Cell17.leafHi ⟨182, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(243923387 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 19999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell17.leafB ⟨182, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L3245
namespace L3252
def p : Pc126 where
  lo := CT755Cell17.leafLo ⟨189, by decide⟩
  hi := CT755Cell17.leafHi ⟨189, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(243923387 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 19999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell17.leafB ⟨189, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L3252
namespace L3293
def p : Pc126 where
  lo := CT755Cell18.leafLo ⟨8, by decide⟩
  hi := CT755Cell18.leafHi ⟨8, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨8, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L3293
namespace L3297
def p : Pc126 where
  lo := CT755Cell18.leafLo ⟨12, by decide⟩
  hi := CT755Cell18.leafHi ⟨12, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell18.leafB ⟨12, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L3297
namespace L3715
def p : Pc126 where
  lo := CT755Cell21.leafLo ⟨63, by decide⟩
  hi := CT755Cell21.leafHi ⟨63, by decide⟩
  cq := ![⟨(53221 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell21.leafB ⟨63, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L3715
end

end P2Lc126B2
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
