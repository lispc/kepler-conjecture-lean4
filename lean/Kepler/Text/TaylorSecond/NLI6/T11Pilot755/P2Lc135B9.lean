/-
P2Lc135B9 — lane `t11-222-srccompact-w1` (2026-12-07).

Branch `c135` leaf batch 9: 100 leaves (global indices 4181–5026), cells [24, 25, 26].
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Templates
import Kepler.Text.TaylorCert.PackedToNLI6LeafKitK
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT24
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT25
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT26

namespace Kepler.Text.TaylorSecond.NLI6.T11Pilot755
namespace P2Lc135B9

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

namespace L4181
def p : Pc135 where
  lo := CT755Cell24.leafLo ⟨105, by decide⟩
  hi := CT755Cell24.leafHi ⟨105, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨105, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4181
namespace L4183
def p : Pc135 where
  lo := CT755Cell24.leafLo ⟨107, by decide⟩
  hi := CT755Cell24.leafHi ⟨107, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨107, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4183
namespace L4188
def p : Pc135 where
  lo := CT755Cell24.leafLo ⟨112, by decide⟩
  hi := CT755Cell24.leafHi ⟨112, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨112, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4188
namespace L4190
def p : Pc135 where
  lo := CT755Cell24.leafLo ⟨114, by decide⟩
  hi := CT755Cell24.leafHi ⟨114, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨114, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4190
namespace L4193
def p : Pc135 where
  lo := CT755Cell24.leafLo ⟨117, by decide⟩
  hi := CT755Cell24.leafHi ⟨117, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨117, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4193
namespace L4195
def p : Pc135 where
  lo := CT755Cell24.leafLo ⟨119, by decide⟩
  hi := CT755Cell24.leafHi ⟨119, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨119, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4195
namespace L4204
def p : Pc135 where
  lo := CT755Cell24.leafLo ⟨128, by decide⟩
  hi := CT755Cell24.leafHi ⟨128, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨128, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4204
namespace L4206
def p : Pc135 where
  lo := CT755Cell24.leafLo ⟨130, by decide⟩
  hi := CT755Cell24.leafHi ⟨130, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨130, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4206
namespace L4221
def p : Pc135 where
  lo := CT755Cell24.leafLo ⟨145, by decide⟩
  hi := CT755Cell24.leafHi ⟨145, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨145, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4221
namespace L4223
def p : Pc135 where
  lo := CT755Cell24.leafLo ⟨147, by decide⟩
  hi := CT755Cell24.leafHi ⟨147, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨147, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4223
namespace L4233
def p : Pc135 where
  lo := CT755Cell24.leafLo ⟨157, by decide⟩
  hi := CT755Cell24.leafHi ⟨157, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨157, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4233
namespace L4235
def p : Pc135 where
  lo := CT755Cell24.leafLo ⟨159, by decide⟩
  hi := CT755Cell24.leafHi ⟨159, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨159, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4235
namespace L4255
def p : Pc135 where
  lo := CT755Cell24.leafLo ⟨179, by decide⟩
  hi := CT755Cell24.leafHi ⟨179, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨179, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4255
namespace L4257
def p : Pc135 where
  lo := CT755Cell24.leafLo ⟨181, by decide⟩
  hi := CT755Cell24.leafHi ⟨181, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨181, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4257
namespace L4259
def p : Pc135 where
  lo := CT755Cell24.leafLo ⟨183, by decide⟩
  hi := CT755Cell24.leafHi ⟨183, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨183, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4259
namespace L4261
def p : Pc135 where
  lo := CT755Cell24.leafLo ⟨185, by decide⟩
  hi := CT755Cell24.leafHi ⟨185, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨185, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4261
namespace L4263
def p : Pc135 where
  lo := CT755Cell24.leafLo ⟨187, by decide⟩
  hi := CT755Cell24.leafHi ⟨187, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨187, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4263
namespace L4266
def p : Pc135 where
  lo := CT755Cell24.leafLo ⟨190, by decide⟩
  hi := CT755Cell24.leafHi ⟨190, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨190, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4266
namespace L4268
def p : Pc135 where
  lo := CT755Cell24.leafLo ⟨192, by decide⟩
  hi := CT755Cell24.leafHi ⟨192, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨192, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4268
namespace L4273
def p : Pc135 where
  lo := CT755Cell24.leafLo ⟨197, by decide⟩
  hi := CT755Cell24.leafHi ⟨197, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨197, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4273
namespace L4276
def p : Pc135 where
  lo := CT755Cell24.leafLo ⟨200, by decide⟩
  hi := CT755Cell24.leafHi ⟨200, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨200, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4276
namespace L4277
def p : Pc135 where
  lo := CT755Cell24.leafLo ⟨201, by decide⟩
  hi := CT755Cell24.leafHi ⟨201, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨201, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4277
namespace L4281
def p : Pc135 where
  lo := CT755Cell24.leafLo ⟨205, by decide⟩
  hi := CT755Cell24.leafHi ⟨205, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨205, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4281
namespace L4282
def p : Pc135 where
  lo := CT755Cell24.leafLo ⟨206, by decide⟩
  hi := CT755Cell24.leafHi ⟨206, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨206, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4282
namespace L4286
def p : Pc135 where
  lo := CT755Cell24.leafLo ⟨210, by decide⟩
  hi := CT755Cell24.leafHi ⟨210, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨210, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4286
namespace L4287
def p : Pc135 where
  lo := CT755Cell24.leafLo ⟨211, by decide⟩
  hi := CT755Cell24.leafHi ⟨211, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨211, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4287
namespace L4290
def p : Pc135 where
  lo := CT755Cell24.leafLo ⟨214, by decide⟩
  hi := CT755Cell24.leafHi ⟨214, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨214, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4290
namespace L4292
def p : Pc135 where
  lo := CT755Cell24.leafLo ⟨216, by decide⟩
  hi := CT755Cell24.leafHi ⟨216, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨216, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4292
namespace L4294
def p : Pc135 where
  lo := CT755Cell24.leafLo ⟨218, by decide⟩
  hi := CT755Cell24.leafHi ⟨218, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨218, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4294
namespace L4295
def p : Pc135 where
  lo := CT755Cell24.leafLo ⟨219, by decide⟩
  hi := CT755Cell24.leafHi ⟨219, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨219, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4295
namespace L4297
def p : Pc135 where
  lo := CT755Cell24.leafLo ⟨221, by decide⟩
  hi := CT755Cell24.leafHi ⟨221, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨221, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4297
namespace L4299
def p : Pc135 where
  lo := CT755Cell24.leafLo ⟨223, by decide⟩
  hi := CT755Cell24.leafHi ⟨223, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨223, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4299
namespace L4300
def p : Pc135 where
  lo := CT755Cell24.leafLo ⟨224, by decide⟩
  hi := CT755Cell24.leafHi ⟨224, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨224, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4300
namespace L4302
def p : Pc135 where
  lo := CT755Cell24.leafLo ⟨226, by decide⟩
  hi := CT755Cell24.leafHi ⟨226, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨226, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4302
namespace L4304
def p : Pc135 where
  lo := CT755Cell24.leafLo ⟨228, by decide⟩
  hi := CT755Cell24.leafHi ⟨228, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨228, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4304
namespace L4310
def p : Pc135 where
  lo := CT755Cell24.leafLo ⟨234, by decide⟩
  hi := CT755Cell24.leafHi ⟨234, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨234, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4310
namespace L4314
def p : Pc135 where
  lo := CT755Cell24.leafLo ⟨238, by decide⟩
  hi := CT755Cell24.leafHi ⟨238, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨238, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4314
namespace L4316
def p : Pc135 where
  lo := CT755Cell24.leafLo ⟨240, by decide⟩
  hi := CT755Cell24.leafHi ⟨240, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨240, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4316
namespace L4318
def p : Pc135 where
  lo := CT755Cell24.leafLo ⟨242, by decide⟩
  hi := CT755Cell24.leafHi ⟨242, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨242, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4318
namespace L4404
def p : Pc135 where
  lo := CT755Cell25.leafLo ⟨84, by decide⟩
  hi := CT755Cell25.leafHi ⟨84, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨84, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4404
namespace L4409
def p : Pc135 where
  lo := CT755Cell25.leafLo ⟨89, by decide⟩
  hi := CT755Cell25.leafHi ⟨89, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨89, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4409
namespace L4411
def p : Pc135 where
  lo := CT755Cell25.leafLo ⟨91, by decide⟩
  hi := CT755Cell25.leafHi ⟨91, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨91, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4411
namespace L4548
def p : Pc135 where
  lo := CT755Cell25.leafLo ⟨228, by decide⟩
  hi := CT755Cell25.leafHi ⟨228, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨228, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4548
namespace L4623
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨4, by decide⟩
  hi := CT755Cell26.leafHi ⟨4, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨4, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4623
namespace L4641
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨22, by decide⟩
  hi := CT755Cell26.leafHi ⟨22, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨22, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4641
namespace L4644
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨25, by decide⟩
  hi := CT755Cell26.leafHi ⟨25, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨25, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4644
namespace L4647
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨28, by decide⟩
  hi := CT755Cell26.leafHi ⟨28, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨28, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4647
namespace L4648
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨29, by decide⟩
  hi := CT755Cell26.leafHi ⟨29, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨29, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4648
namespace L4651
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨32, by decide⟩
  hi := CT755Cell26.leafHi ⟨32, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨32, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4651
namespace L4654
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨35, by decide⟩
  hi := CT755Cell26.leafHi ⟨35, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨35, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4654
namespace L4730
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨111, by decide⟩
  hi := CT755Cell26.leafHi ⟨111, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨111, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4730
namespace L4732
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨113, by decide⟩
  hi := CT755Cell26.leafHi ⟨113, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨113, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4732
namespace L4771
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨152, by decide⟩
  hi := CT755Cell26.leafHi ⟨152, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨152, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4771
namespace L4776
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨157, by decide⟩
  hi := CT755Cell26.leafHi ⟨157, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨157, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4776
namespace L4781
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨162, by decide⟩
  hi := CT755Cell26.leafHi ⟨162, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨162, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4781
namespace L4782
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨163, by decide⟩
  hi := CT755Cell26.leafHi ⟨163, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨163, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4782
namespace L4783
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨164, by decide⟩
  hi := CT755Cell26.leafHi ⟨164, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨164, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4783
namespace L4785
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨166, by decide⟩
  hi := CT755Cell26.leafHi ⟨166, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨166, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4785
namespace L4787
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨168, by decide⟩
  hi := CT755Cell26.leafHi ⟨168, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨168, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4787
namespace L4788
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨169, by decide⟩
  hi := CT755Cell26.leafHi ⟨169, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨169, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4788
namespace L4790
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨171, by decide⟩
  hi := CT755Cell26.leafHi ⟨171, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨171, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4790
namespace L4792
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨173, by decide⟩
  hi := CT755Cell26.leafHi ⟨173, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨173, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4792
namespace L4793
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨174, by decide⟩
  hi := CT755Cell26.leafHi ⟨174, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨174, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4793
namespace L4796
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨177, by decide⟩
  hi := CT755Cell26.leafHi ⟨177, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨177, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4796
namespace L4799
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨180, by decide⟩
  hi := CT755Cell26.leafHi ⟨180, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨180, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4799
namespace L4806
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨187, by decide⟩
  hi := CT755Cell26.leafHi ⟨187, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨187, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4806
namespace L4808
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨189, by decide⟩
  hi := CT755Cell26.leafHi ⟨189, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨189, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4808
namespace L4816
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨197, by decide⟩
  hi := CT755Cell26.leafHi ⟨197, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨197, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4816
namespace L4818
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨199, by decide⟩
  hi := CT755Cell26.leafHi ⟨199, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨199, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4818
namespace L4821
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨202, by decide⟩
  hi := CT755Cell26.leafHi ⟨202, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨202, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4821
namespace L4823
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨204, by decide⟩
  hi := CT755Cell26.leafHi ⟨204, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨204, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4823
namespace L4825
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨206, by decide⟩
  hi := CT755Cell26.leafHi ⟨206, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨206, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4825
namespace L4826
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨207, by decide⟩
  hi := CT755Cell26.leafHi ⟨207, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨207, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4826
namespace L4828
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨209, by decide⟩
  hi := CT755Cell26.leafHi ⟨209, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨209, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4828
namespace L4830
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨211, by decide⟩
  hi := CT755Cell26.leafHi ⟨211, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨211, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4830
namespace L4837
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨218, by decide⟩
  hi := CT755Cell26.leafHi ⟨218, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨218, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4837
namespace L4840
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨221, by decide⟩
  hi := CT755Cell26.leafHi ⟨221, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨221, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4840
namespace L4844
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨225, by decide⟩
  hi := CT755Cell26.leafHi ⟨225, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨225, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4844
namespace L4849
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨230, by decide⟩
  hi := CT755Cell26.leafHi ⟨230, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨230, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4849
namespace L4854
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨235, by decide⟩
  hi := CT755Cell26.leafHi ⟨235, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨235, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4854
namespace L4871
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨252, by decide⟩
  hi := CT755Cell26.leafHi ⟨252, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨252, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4871
namespace L4876
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨257, by decide⟩
  hi := CT755Cell26.leafHi ⟨257, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨257, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4876
namespace L4877
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨258, by decide⟩
  hi := CT755Cell26.leafHi ⟨258, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨258, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4877
namespace L4883
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨264, by decide⟩
  hi := CT755Cell26.leafHi ⟨264, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨264, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4883
namespace L4887
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨268, by decide⟩
  hi := CT755Cell26.leafHi ⟨268, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨268, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4887
namespace L4895
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨276, by decide⟩
  hi := CT755Cell26.leafHi ⟨276, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨276, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4895
namespace L4906
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨287, by decide⟩
  hi := CT755Cell26.leafHi ⟨287, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨287, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4906
namespace L4909
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨290, by decide⟩
  hi := CT755Cell26.leafHi ⟨290, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨290, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4909
namespace L4945
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨326, by decide⟩
  hi := CT755Cell26.leafHi ⟨326, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨326, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4945
namespace L4982
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨363, by decide⟩
  hi := CT755Cell26.leafHi ⟨363, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨363, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4982
namespace L4984
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨365, by decide⟩
  hi := CT755Cell26.leafHi ⟨365, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨365, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4984
namespace L4986
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨367, by decide⟩
  hi := CT755Cell26.leafHi ⟨367, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨367, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4986
namespace L4989
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨370, by decide⟩
  hi := CT755Cell26.leafHi ⟨370, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨370, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4989
namespace L4998
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨379, by decide⟩
  hi := CT755Cell26.leafHi ⟨379, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨379, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L4998
namespace L5003
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨384, by decide⟩
  hi := CT755Cell26.leafHi ⟨384, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨384, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L5003
namespace L5006
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨387, by decide⟩
  hi := CT755Cell26.leafHi ⟨387, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨387, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L5006
namespace L5012
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨393, by decide⟩
  hi := CT755Cell26.leafHi ⟨393, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨393, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L5012
namespace L5016
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨397, by decide⟩
  hi := CT755Cell26.leafHi ⟨397, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨397, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L5016
namespace L5021
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨402, by decide⟩
  hi := CT755Cell26.leafHi ⟨402, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨402, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L5021
namespace L5026
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨407, by decide⟩
  hi := CT755Cell26.leafHi ⟨407, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certc135 p) = true := checkNLI6_of_packed755K (certc135 p) (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).lo i) ((certc135 p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certc135 p).cq i) ((certc135 p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).cq i) ((certc135 p).lo i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certc135 p).hi i) ((certc135 p).cq i)) ((certc135 p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certc135 p) := mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 := shapec135 p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨407, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx
end L5026
end

end P2Lc135B9
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
