/-
P2Lc126B0 — lane `t11-222-srccompact-w1` (2026-12-07).

Branch `c126` leaf batch 0: 100 leaves (global indices 46–770), cells [0, 1, 2, 3].
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Templates
import Kepler.Text.TaylorCert.PackedToNLI6LeafKitK
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT0
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT1
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT2
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT3

namespace Kepler.Text.TaylorSecond.NLI6.T11Pilot755
namespace P2Lc126B0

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

namespace L46
def p : Pc126 where
  lo := CT755Cell0.leafLo ⟨46, by decide⟩
  hi := CT755Cell0.leafHi ⟨46, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨46, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L46
namespace L66
def p : Pc126 where
  lo := CT755Cell0.leafLo ⟨66, by decide⟩
  hi := CT755Cell0.leafHi ⟨66, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨66, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L66
namespace L68
def p : Pc126 where
  lo := CT755Cell0.leafLo ⟨68, by decide⟩
  hi := CT755Cell0.leafHi ⟨68, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(15858573 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨68, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L68
namespace L70
def p : Pc126 where
  lo := CT755Cell0.leafLo ⟨70, by decide⟩
  hi := CT755Cell0.leafHi ⟨70, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(15858573 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨70, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L70
namespace L73
def p : Pc126 where
  lo := CT755Cell0.leafLo ⟨73, by decide⟩
  hi := CT755Cell0.leafHi ⟨73, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(15858573 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨73, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L73
namespace L75
def p : Pc126 where
  lo := CT755Cell0.leafLo ⟨75, by decide⟩
  hi := CT755Cell0.leafHi ⟨75, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(15858573 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨75, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L75
namespace L79
def p : Pc126 where
  lo := CT755Cell0.leafLo ⟨79, by decide⟩
  hi := CT755Cell0.leafHi ⟨79, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(15858573 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨79, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L79
namespace L81
def p : Pc126 where
  lo := CT755Cell0.leafLo ⟨81, by decide⟩
  hi := CT755Cell0.leafHi ⟨81, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(15858573 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨81, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L81
namespace L84
def p : Pc126 where
  lo := CT755Cell0.leafLo ⟨84, by decide⟩
  hi := CT755Cell0.leafHi ⟨84, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(15858573 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨84, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L84
namespace L87
def p : Pc126 where
  lo := CT755Cell0.leafLo ⟨87, by decide⟩
  hi := CT755Cell0.leafHi ⟨87, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(15858573 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨87, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L87
namespace L118
def p : Pc126 where
  lo := CT755Cell0.leafLo ⟨118, by decide⟩
  hi := CT755Cell0.leafHi ⟨118, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15858573 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨118, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L118
namespace L156
def p : Pc126 where
  lo := CT755Cell0.leafLo ⟨156, by decide⟩
  hi := CT755Cell0.leafHi ⟨156, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(15858573 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨156, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L156
namespace L159
def p : Pc126 where
  lo := CT755Cell0.leafLo ⟨159, by decide⟩
  hi := CT755Cell0.leafHi ⟨159, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(15858573 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨159, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L159
namespace L242
def p : Pc126 where
  lo := CT755Cell0.leafLo ⟨242, by decide⟩
  hi := CT755Cell0.leafHi ⟨242, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨242, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L242
namespace L243
def p : Pc126 where
  lo := CT755Cell0.leafLo ⟨243, by decide⟩
  hi := CT755Cell0.leafHi ⟨243, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨243, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L243
namespace L247
def p : Pc126 where
  lo := CT755Cell0.leafLo ⟨247, by decide⟩
  hi := CT755Cell0.leafHi ⟨247, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨247, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L247
namespace L248
def p : Pc126 where
  lo := CT755Cell0.leafLo ⟨248, by decide⟩
  hi := CT755Cell0.leafHi ⟨248, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨248, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L248
namespace L251
def p : Pc126 where
  lo := CT755Cell0.leafLo ⟨251, by decide⟩
  hi := CT755Cell0.leafHi ⟨251, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(8555999 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨251, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L251
namespace L252
def p : Pc126 where
  lo := CT755Cell0.leafLo ⟨252, by decide⟩
  hi := CT755Cell0.leafHi ⟨252, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(8555999 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨252, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L252
namespace L255
def p : Pc126 where
  lo := CT755Cell0.leafLo ⟨255, by decide⟩
  hi := CT755Cell0.leafHi ⟨255, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(11469 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨255, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L255
namespace L263
def p : Pc126 where
  lo := CT755Cell0.leafLo ⟨263, by decide⟩
  hi := CT755Cell0.leafHi ⟨263, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15858573 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15858573 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨263, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L263
namespace L283
def p : Pc126 where
  lo := CT755Cell0.leafLo ⟨283, by decide⟩
  hi := CT755Cell0.leafHi ⟨283, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14407 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨283, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L283
namespace L301
def p : Pc126 where
  lo := CT755Cell0.leafLo ⟨301, by decide⟩
  hi := CT755Cell0.leafHi ⟨301, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14407 : Int), 2499⟩, ⟨(8555999 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨301, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L301
namespace L321
def p : Pc126 where
  lo := CT755Cell0.leafLo ⟨321, by decide⟩
  hi := CT755Cell0.leafHi ⟨321, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell0.leafB ⟨321, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L321
namespace L388
def p : Pc126 where
  lo := CT755Cell1.leafLo ⟨2, by decide⟩
  hi := CT755Cell1.leafHi ⟨2, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(1003118487 : Int), 79999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(39758641 : Int), 79999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨2, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L388
namespace L393
def p : Pc126 where
  lo := CT755Cell1.leafLo ⟨7, by decide⟩
  hi := CT755Cell1.leafHi ⟨7, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(1003118487 : Int), 79999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(39758641 : Int), 79999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨7, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L393
namespace L394
def p : Pc126 where
  lo := CT755Cell1.leafLo ⟨8, by decide⟩
  hi := CT755Cell1.leafHi ⟨8, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(1003118487 : Int), 79999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(39758641 : Int), 79999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨8, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L394
namespace L395
def p : Pc126 where
  lo := CT755Cell1.leafLo ⟨9, by decide⟩
  hi := CT755Cell1.leafHi ⟨9, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(1966478333 : Int), 159999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(39758641 : Int), 159999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨9, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L395
namespace L396
def p : Pc126 where
  lo := CT755Cell1.leafLo ⟨10, by decide⟩
  hi := CT755Cell1.leafHi ⟨10, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(409199123 : Int), 31999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(39758641 : Int), 159999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨10, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L396
namespace L397
def p : Pc126 where
  lo := CT755Cell1.leafLo ⟨11, by decide⟩
  hi := CT755Cell1.leafHi ⟨11, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(1966478333 : Int), 159999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(39758641 : Int), 159999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨11, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L397
namespace L398
def p : Pc126 where
  lo := CT755Cell1.leafLo ⟨12, by decide⟩
  hi := CT755Cell1.leafHi ⟨12, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(409199123 : Int), 31999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(39758641 : Int), 159999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨12, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L398
namespace L399
def p : Pc126 where
  lo := CT755Cell1.leafLo ⟨13, by decide⟩
  hi := CT755Cell1.leafHi ⟨13, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(8555999 : Int), 639999⟩, ⟨(1003118487 : Int), 79999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(39758641 : Int), 79999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨13, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L399
namespace L401
def p : Pc126 where
  lo := CT755Cell1.leafLo ⟨15, by decide⟩
  hi := CT755Cell1.leafHi ⟨15, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(8555999 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(1003118487 : Int), 79999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(39758641 : Int), 79999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨15, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L401
namespace L404
def p : Pc126 where
  lo := CT755Cell1.leafLo ⟨18, by decide⟩
  hi := CT755Cell1.leafHi ⟨18, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(8555999 : Int), 639999⟩, ⟨(8555999 : Int), 639999⟩, ⟨(1003118487 : Int), 79999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(39758641 : Int), 79999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨18, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L404
namespace L414
def p : Pc126 where
  lo := CT755Cell1.leafLo ⟨28, by decide⟩
  hi := CT755Cell1.leafHi ⟨28, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14407 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(1003118487 : Int), 79999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(39758641 : Int), 79999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨28, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L414
namespace L417
def p : Pc126 where
  lo := CT755Cell1.leafLo ⟨31, by decide⟩
  hi := CT755Cell1.leafHi ⟨31, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(409199123 : Int), 31999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(39758641 : Int), 159999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨31, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L417
namespace L421
def p : Pc126 where
  lo := CT755Cell1.leafLo ⟨35, by decide⟩
  hi := CT755Cell1.leafHi ⟨35, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(409199123 : Int), 31999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(39758641 : Int), 159999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨35, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L421
namespace L423
def p : Pc126 where
  lo := CT755Cell1.leafLo ⟨37, by decide⟩
  hi := CT755Cell1.leafHi ⟨37, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(30283 : Int), 4999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(409199123 : Int), 31999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(39758641 : Int), 159999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨37, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L423
namespace L429
def p : Pc126 where
  lo := CT755Cell1.leafLo ⟨43, by decide⟩
  hi := CT755Cell1.leafHi ⟨43, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14407 : Int), 2499⟩, ⟨(8555999 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(1003118487 : Int), 79999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(39758641 : Int), 79999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨43, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L429
namespace L432
def p : Pc126 where
  lo := CT755Cell1.leafLo ⟨46, by decide⟩
  hi := CT755Cell1.leafHi ⟨46, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(8555999 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(409199123 : Int), 31999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(39758641 : Int), 159999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨46, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L432
namespace L435
def p : Pc126 where
  lo := CT755Cell1.leafLo ⟨49, by decide⟩
  hi := CT755Cell1.leafHi ⟨49, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(30283 : Int), 4999⟩, ⟨(8555999 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(409199123 : Int), 31999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(39758641 : Int), 159999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨49, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L435
namespace L451
def p : Pc126 where
  lo := CT755Cell1.leafLo ⟨65, by decide⟩
  hi := CT755Cell1.leafHi ⟨65, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(1003118487 : Int), 79999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(39758641 : Int), 79999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨65, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L451
namespace L455
def p : Pc126 where
  lo := CT755Cell1.leafLo ⟨69, by decide⟩
  hi := CT755Cell1.leafHi ⟨69, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(409199123 : Int), 31999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(39758641 : Int), 159999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨69, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L455
namespace L457
def p : Pc126 where
  lo := CT755Cell1.leafLo ⟨71, by decide⟩
  hi := CT755Cell1.leafHi ⟨71, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(409199123 : Int), 31999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(39758641 : Int), 159999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨71, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L457
namespace L460
def p : Pc126 where
  lo := CT755Cell1.leafLo ⟨74, by decide⟩
  hi := CT755Cell1.leafHi ⟨74, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(409199123 : Int), 31999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(39758641 : Int), 159999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨74, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L460
namespace L464
def p : Pc126 where
  lo := CT755Cell1.leafLo ⟨78, by decide⟩
  hi := CT755Cell1.leafHi ⟨78, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(8555999 : Int), 639999⟩, ⟨(1003118487 : Int), 79999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(39758641 : Int), 79999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨78, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L464
namespace L467
def p : Pc126 where
  lo := CT755Cell1.leafLo ⟨81, by decide⟩
  hi := CT755Cell1.leafHi ⟨81, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(8555999 : Int), 639999⟩, ⟨(409199123 : Int), 31999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(39758641 : Int), 159999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨81, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L467
namespace L471
def p : Pc126 where
  lo := CT755Cell1.leafLo ⟨85, by decide⟩
  hi := CT755Cell1.leafHi ⟨85, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(8555999 : Int), 639999⟩, ⟨(409199123 : Int), 31999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(39758641 : Int), 159999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell1.leafB ⟨85, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L471
namespace L555
def p : Pc126 where
  lo := CT755Cell2.leafLo ⟨0, by decide⟩
  hi := CT755Cell2.leafHi ⟨0, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(6469 : Int), 1249⟩, ⟨(4152657 : Int), 319999⟩, ⟨(4152657 : Int), 319999⟩, ⟨(283631891 : Int), 19999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 1249⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 63999⟩, ⟨(22912609 : Int), 19999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell2.leafB ⟨0, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L555
namespace L562
def p : Pc126 where
  lo := CT755Cell2.leafLo ⟨7, by decide⟩
  hi := CT755Cell2.leafHi ⟨7, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(8555999 : Int), 639999⟩, ⟨(544351173 : Int), 39999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(22912609 : Int), 39999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell2.leafB ⟨7, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L562
namespace L563
def p : Pc126 where
  lo := CT755Cell2.leafLo ⟨8, by decide⟩
  hi := CT755Cell2.leafHi ⟨8, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(8555999 : Int), 639999⟩, ⟨(544351173 : Int), 39999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(22912609 : Int), 39999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell2.leafB ⟨8, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L563
namespace L565
def p : Pc126 where
  lo := CT755Cell2.leafLo ⟨10, by decide⟩
  hi := CT755Cell2.leafHi ⟨10, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(8555999 : Int), 639999⟩, ⟨(8555999 : Int), 639999⟩, ⟨(544351173 : Int), 39999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(22912609 : Int), 39999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell2.leafB ⟨10, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L565
namespace L566
def p : Pc126 where
  lo := CT755Cell2.leafLo ⟨11, by decide⟩
  hi := CT755Cell2.leafHi ⟨11, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(8555999 : Int), 639999⟩, ⟨(8555999 : Int), 639999⟩, ⟨(544351173 : Int), 39999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(22912609 : Int), 39999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell2.leafB ⟨11, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L566
namespace L569
def p : Pc126 where
  lo := CT755Cell2.leafLo ⟨14, by decide⟩
  hi := CT755Cell2.leafHi ⟨14, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(8555999 : Int), 639999⟩, ⟨(544351173 : Int), 39999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(22912609 : Int), 39999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell2.leafB ⟨14, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L569
namespace L570
def p : Pc126 where
  lo := CT755Cell2.leafLo ⟨15, by decide⟩
  hi := CT755Cell2.leafHi ⟨15, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(8555999 : Int), 639999⟩, ⟨(544351173 : Int), 39999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(22912609 : Int), 39999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell2.leafB ⟨15, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L570
namespace L574
def p : Pc126 where
  lo := CT755Cell2.leafLo ⟨19, by decide⟩
  hi := CT755Cell2.leafHi ⟨19, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(8555999 : Int), 639999⟩, ⟨(544351173 : Int), 39999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(22912609 : Int), 39999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell2.leafB ⟨19, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L574
namespace L575
def p : Pc126 where
  lo := CT755Cell2.leafLo ⟨20, by decide⟩
  hi := CT755Cell2.leafHi ⟨20, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(8555999 : Int), 639999⟩, ⟨(544351173 : Int), 39999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(22912609 : Int), 39999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell2.leafB ⟨20, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L575
namespace L577
def p : Pc126 where
  lo := CT755Cell2.leafLo ⟨22, by decide⟩
  hi := CT755Cell2.leafHi ⟨22, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(8555999 : Int), 639999⟩, ⟨(8555999 : Int), 639999⟩, ⟨(544351173 : Int), 39999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(22912609 : Int), 39999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell2.leafB ⟨22, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L577
namespace L578
def p : Pc126 where
  lo := CT755Cell2.leafLo ⟨23, by decide⟩
  hi := CT755Cell2.leafHi ⟨23, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(8555999 : Int), 639999⟩, ⟨(8555999 : Int), 639999⟩, ⟨(544351173 : Int), 39999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(22912609 : Int), 39999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell2.leafB ⟨23, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L578
namespace L588
def p : Pc126 where
  lo := CT755Cell2.leafLo ⟨33, by decide⟩
  hi := CT755Cell2.leafHi ⟨33, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(14407 : Int), 2499⟩, ⟨(8054629 : Int), 639999⟩, ⟨(8555999 : Int), 639999⟩, ⟨(544351173 : Int), 39999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(22912609 : Int), 39999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell2.leafB ⟨33, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L588
namespace L592
def p : Pc126 where
  lo := CT755Cell2.leafLo ⟨37, by decide⟩
  hi := CT755Cell2.leafHi ⟨37, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(8054629 : Int), 639999⟩, ⟨(8555999 : Int), 639999⟩, ⟨(222322991 : Int), 15999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(22912609 : Int), 79999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell2.leafB ⟨37, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L592
namespace L597
def p : Pc126 where
  lo := CT755Cell2.leafLo ⟨42, by decide⟩
  hi := CT755Cell2.leafHi ⟨42, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(14407 : Int), 2499⟩, ⟨(8555999 : Int), 639999⟩, ⟨(8555999 : Int), 639999⟩, ⟨(544351173 : Int), 39999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(22912609 : Int), 39999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell2.leafB ⟨42, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L597
namespace L600
def p : Pc126 where
  lo := CT755Cell2.leafLo ⟨45, by decide⟩
  hi := CT755Cell2.leafHi ⟨45, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(30283 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(8555999 : Int), 639999⟩, ⟨(8555999 : Int), 639999⟩, ⟨(222322991 : Int), 15999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(22912609 : Int), 79999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell2.leafB ⟨45, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L600
namespace L603
def p : Pc126 where
  lo := CT755Cell2.leafLo ⟨48, by decide⟩
  hi := CT755Cell2.leafHi ⟨48, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(30283 : Int), 4999⟩, ⟨(8555999 : Int), 639999⟩, ⟨(8555999 : Int), 639999⟩, ⟨(222322991 : Int), 15999999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(22912609 : Int), 79999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell2.leafB ⟨48, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L603
namespace L613
def p : Pc126 where
  lo := CT755Cell2.leafLo ⟨58, by decide⟩
  hi := CT755Cell2.leafHi ⟨58, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(4152657 : Int), 319999⟩, ⟨(4654027 : Int), 319999⟩, ⟨(590176391 : Int), 39999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 63999⟩, ⟨(22912609 : Int), 39999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell2.leafB ⟨58, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L613
namespace L619
def p : Pc126 where
  lo := CT755Cell2.leafLo ⟨64, by decide⟩
  hi := CT755Cell2.leafHi ⟨64, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(4152657 : Int), 319999⟩, ⟨(4654027 : Int), 319999⟩, ⟨(590176391 : Int), 39999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 63999⟩, ⟨(22912609 : Int), 39999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell2.leafB ⟨64, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L619
namespace L635
def p : Pc126 where
  lo := CT755Cell2.leafLo ⟨80, by decide⟩
  hi := CT755Cell2.leafHi ⟨80, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(4654027 : Int), 319999⟩, ⟨(4654027 : Int), 319999⟩, ⟨(590176391 : Int), 39999999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 63999⟩, ⟨(22912609 : Int), 39999999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell2.leafB ⟨80, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L635
namespace L637
def p : Pc126 where
  lo := CT755Cell3.leafLo ⟨1, by decide⟩
  hi := CT755Cell3.leafHi ⟨1, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8054629 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨1, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L637
namespace L638
def p : Pc126 where
  lo := CT755Cell3.leafLo ⟨2, by decide⟩
  hi := CT755Cell3.leafHi ⟨2, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8054629 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨2, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L638
namespace L639
def p : Pc126 where
  lo := CT755Cell3.leafLo ⟨3, by decide⟩
  hi := CT755Cell3.leafHi ⟨3, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8555999 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨3, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L639
namespace L640
def p : Pc126 where
  lo := CT755Cell3.leafLo ⟨4, by decide⟩
  hi := CT755Cell3.leafHi ⟨4, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8054629 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨4, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L640
namespace L641
def p : Pc126 where
  lo := CT755Cell3.leafLo ⟨5, by decide⟩
  hi := CT755Cell3.leafHi ⟨5, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8054629 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨5, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L641
namespace L642
def p : Pc126 where
  lo := CT755Cell3.leafLo ⟨6, by decide⟩
  hi := CT755Cell3.leafHi ⟨6, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8555999 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨6, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L642
namespace L650
def p : Pc126 where
  lo := CT755Cell3.leafLo ⟨14, by decide⟩
  hi := CT755Cell3.leafHi ⟨14, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8555999 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨14, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L650
namespace L651
def p : Pc126 where
  lo := CT755Cell3.leafLo ⟨15, by decide⟩
  hi := CT755Cell3.leafHi ⟨15, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8555999 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨15, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L651
namespace L657
def p : Pc126 where
  lo := CT755Cell3.leafLo ⟨21, by decide⟩
  hi := CT755Cell3.leafHi ⟨21, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8555999 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨21, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L657
namespace L658
def p : Pc126 where
  lo := CT755Cell3.leafLo ⟨22, by decide⟩
  hi := CT755Cell3.leafHi ⟨22, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8555999 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨22, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L658
namespace L665
def p : Pc126 where
  lo := CT755Cell3.leafLo ⟨29, by decide⟩
  hi := CT755Cell3.leafHi ⟨29, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8555999 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨29, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L665
namespace L666
def p : Pc126 where
  lo := CT755Cell3.leafLo ⟨30, by decide⟩
  hi := CT755Cell3.leafHi ⟨30, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8555999 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨30, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L666
namespace L672
def p : Pc126 where
  lo := CT755Cell3.leafLo ⟨36, by decide⟩
  hi := CT755Cell3.leafHi ⟨36, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8555999 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨36, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L672
namespace L673
def p : Pc126 where
  lo := CT755Cell3.leafLo ⟨37, by decide⟩
  hi := CT755Cell3.leafHi ⟨37, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8555999 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨37, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L673
namespace L675
def p : Pc126 where
  lo := CT755Cell3.leafLo ⟨39, by decide⟩
  hi := CT755Cell3.leafHi ⟨39, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8054629 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨39, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L675
namespace L685
def p : Pc126 where
  lo := CT755Cell3.leafLo ⟨49, by decide⟩
  hi := CT755Cell3.leafHi ⟨49, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8555999 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨49, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L685
namespace L686
def p : Pc126 where
  lo := CT755Cell3.leafLo ⟨50, by decide⟩
  hi := CT755Cell3.leafHi ⟨50, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8555999 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨50, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L686
namespace L687
def p : Pc126 where
  lo := CT755Cell3.leafLo ⟨51, by decide⟩
  hi := CT755Cell3.leafHi ⟨51, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8054629 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨51, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L687
namespace L698
def p : Pc126 where
  lo := CT755Cell3.leafLo ⟨62, by decide⟩
  hi := CT755Cell3.leafHi ⟨62, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8555999 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨62, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L698
namespace L699
def p : Pc126 where
  lo := CT755Cell3.leafLo ⟨63, by decide⟩
  hi := CT755Cell3.leafHi ⟨63, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8555999 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨63, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L699
namespace L730
def p : Pc126 where
  lo := CT755Cell3.leafLo ⟨94, by decide⟩
  hi := CT755Cell3.leafHi ⟨94, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(14407 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8555999 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨94, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L730
namespace L745
def p : Pc126 where
  lo := CT755Cell3.leafLo ⟨109, by decide⟩
  hi := CT755Cell3.leafHi ⟨109, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(14407 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8555999 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨109, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L745
namespace L753
def p : Pc126 where
  lo := CT755Cell3.leafLo ⟨117, by decide⟩
  hi := CT755Cell3.leafHi ⟨117, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(6469 : Int), 1249⟩, ⟨(6469 : Int), 1249⟩, ⟨(3149917 : Int), 319999⟩, ⟨(141690603 : Int), 9999999⟩, ⟨(4654027 : Int), 319999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨117, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L753
namespace L754
def p : Pc126 where
  lo := CT755Cell3.leafLo ⟨118, by decide⟩
  hi := CT755Cell3.leafHi ⟨118, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(6469 : Int), 1249⟩, ⟨(3149917 : Int), 319999⟩, ⟨(141690603 : Int), 9999999⟩, ⟨(4654027 : Int), 319999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨118, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L754
namespace L755
def p : Pc126 where
  lo := CT755Cell3.leafLo ⟨119, by decide⟩
  hi := CT755Cell3.leafHi ⟨119, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(9057369 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨119, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L755
namespace L757
def p : Pc126 where
  lo := CT755Cell3.leafLo ⟨121, by decide⟩
  hi := CT755Cell3.leafHi ⟨121, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(9057369 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨121, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L757
namespace L760
def p : Pc126 where
  lo := CT755Cell3.leafLo ⟨124, by decide⟩
  hi := CT755Cell3.leafHi ⟨124, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(9057369 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨124, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L760
namespace L762
def p : Pc126 where
  lo := CT755Cell3.leafLo ⟨126, by decide⟩
  hi := CT755Cell3.leafHi ⟨126, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(9057369 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨126, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L762
namespace L766
def p : Pc126 where
  lo := CT755Cell3.leafLo ⟨130, by decide⟩
  hi := CT755Cell3.leafHi ⟨130, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8054629 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨130, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L766
namespace L767
def p : Pc126 where
  lo := CT755Cell3.leafLo ⟨131, by decide⟩
  hi := CT755Cell3.leafHi ⟨131, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8054629 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨131, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L767
namespace L768
def p : Pc126 where
  lo := CT755Cell3.leafLo ⟨132, by decide⟩
  hi := CT755Cell3.leafHi ⟨132, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8555999 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨132, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L768
namespace L769
def p : Pc126 where
  lo := CT755Cell3.leafLo ⟨133, by decide⟩
  hi := CT755Cell3.leafHi ⟨133, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8054629 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨133, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L769
namespace L770
def p : Pc126 where
  lo := CT755Cell3.leafLo ⟨134, by decide⟩
  hi := CT755Cell3.leafHi ⟨134, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8054629 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨134, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx
end L770
end

end P2Lc126B0
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
