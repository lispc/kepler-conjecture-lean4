/-
P2LmainB37 — lane `t11-222-srccompact-w1` (2026-12-07).

Branch `main` leaf batch 37: 25 leaves (global indices 2300–2326), cells [13].
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Templates
import Kepler.Text.TaylorCert.PackedToNLI6LeafKitK
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT13

namespace Kepler.Text.TaylorSecond.NLI6.T11Pilot755
namespace P2LmainB37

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

namespace L2300
def p : Pmain where
  lo := CT755Cell13.leafLo ⟨40, by decide⟩
  hi := CT755Cell13.leafHi ⟨40, by decide⟩
  cq := ![⟨(152838461 : Int), 24999999⟩, ⟨(115869607 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(5289869 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(26169032268139 : Int), 249999999999⟩, ⟨(104676129072557 : Int), 999999999999⟩⟩, ⟨⟨(21217234968541 : Int), 249999999999⟩, ⟨(121290754140061 : Int), 999999999999⟩⟩), (⟨⟨(91141483453947 : Int), 999999999999⟩, ⟨(22785370863487 : Int), 249999999999⟩⟩, ⟨⟨(573225010921 : Int), 7812499999⟩, ⟨(3311611323511 : Int), 31249999999⟩⟩), (⟨⟨(87724769595847 : Int), 999999999999⟩, ⟨(10965596199481 : Int), 124999999999⟩⟩, ⟨⟨(69164839295007 : Int), 999999999999⟩, ⟨(10299269588949 : Int), 99999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2152854913829 : Int), 999999999999⟩, ⟨(215285491383 : Int), 99999999999⟩⟩, ⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩),
    (⟨⟨(2152854913829 : Int), 999999999999⟩, ⟨(215285491383 : Int), 99999999999⟩⟩, ⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(10387289922649 : Int), 999999999999⟩, ⟨(207745798453 : Int), 19999999999⟩⟩, ⟨⟨(8694340718557 : Int), 999999999999⟩, ⟨(11840609078253 : Int), 999999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2152854913829 : Int), 999999999999⟩, ⟨(215285491383 : Int), 99999999999⟩⟩, ⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(428037955363 : Int), 39999999999⟩, ⟨(2675237221019 : Int), 249999999999⟩⟩, ⟨⟨(4597703471873 : Int), 499999999999⟩, ⟨(12019363759289 : Int), 999999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(1719600626939 : Int), 199999999999⟩, ⟨(1074750391837 : Int), 124999999999⟩⟩, ⟨⟨(6304709191047 : Int), 999999999999⟩, ⟨(10397209136339 : Int), 999999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certmain p)) (certmain p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certmain p) = true := checkNLI6_of_packed755K (certmain p) (by intro i; fin_cases i <;> norm_num [certmain, p, Pmain.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certmain p).lo i) ((certmain p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certmain p).lo i).toQ : ℝ) ≤ (((certmain p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certmain p).cq i) ((certmain p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certmain p).cq i).toQ : ℝ) ≤ (((certmain p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certmain p).cq i) ((certmain p).lo i)) ((certmain p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certmain p).cq i).toQ : ℝ) - (((certmain p).lo i).toQ : ℝ) ≤ (((certmain p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certmain p).hi i) ((certmain p).cq i)) ((certmain p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certmain p).hi i).toQ : ℝ) - (((certmain p).cq i).toQ : ℝ) ≤ (((certmain p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certmain p) := mkCtx (certmain p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certmain p).nodes.map nodeShape = templateShapesmain := shapemain p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨40, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2300
namespace L2301
def p : Pmain where
  lo := CT755Cell13.leafLo ⟨41, by decide⟩
  hi := CT755Cell13.leafHi ⟨41, by decide⟩
  cq := ![⟨(140995383 : Int), 24999999⟩, ⟨(105289869 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(5289869 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(97319424240069 : Int), 999999999999⟩, ⟨(9731942424007 : Int), 99999999999⟩⟩, ⟨⟨(78587478095009 : Int), 999999999999⟩, ⟨(7061711503413 : Int), 62499999999⟩⟩), (⟨⟨(84098912091851 : Int), 999999999999⟩, ⟨(21024728022963 : Int), 249999999999⟩⟩, ⟨⟨(33646069713817 : Int), 499999999999⟩, ⟨(9806641627651 : Int), 99999999999⟩⟩), (⟨⟨(45269874673571 : Int), 499999999999⟩, ⟨(90539749347143 : Int), 999999999999⟩⟩, ⟨⟨(17948854106929 : Int), 249999999999⟩, ⟨(106020331086343 : Int), 999999999999⟩⟩),
    (⟨⟨(474965906987 : Int), 199999999999⟩, ⟨(296853691867 : Int), 124999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩), (⟨⟨(410443407061 : Int), 199999999999⟩, ⟨(1026108517653 : Int), 499999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(410443407061 : Int), 199999999999⟩, ⟨(1026108517653 : Int), 499999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(5453436359587 : Int), 499999999999⟩, ⟨(436274908767 : Int), 39999999999⟩⟩, ⟨⟨(974187538127 : Int), 99999999999⟩, ⟨(11958913373729 : Int), 999999999999⟩⟩),
    (⟨⟨(474965906987 : Int), 199999999999⟩, ⟨(296853691867 : Int), 124999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩), (⟨⟨(410443407061 : Int), 199999999999⟩, ⟨(1026108517653 : Int), 499999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩), (⟨⟨(9192147298487 : Int), 999999999999⟩, ⟨(1149018412311 : Int), 124999999999⟩⟩, ⟨⟨(1786588551743 : Int), 249999999999⟩, ⟨(10859132813567 : Int), 999999999999⟩⟩),
    (⟨⟨(474965906987 : Int), 199999999999⟩, ⟨(296853691867 : Int), 124999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(4479288652763 : Int), 499999999999⟩, ⟨(8958577305527 : Int), 999999999999⟩⟩, ⟨⟨(6815169402067 : Int), 999999999999⟩, ⟨(10680153589689 : Int), 999999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certmain p)) (certmain p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certmain p) = true := checkNLI6_of_packed755K (certmain p) (by intro i; fin_cases i <;> norm_num [certmain, p, Pmain.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certmain p).lo i) ((certmain p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certmain p).lo i).toQ : ℝ) ≤ (((certmain p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certmain p).cq i) ((certmain p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certmain p).cq i).toQ : ℝ) ≤ (((certmain p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certmain p).cq i) ((certmain p).lo i)) ((certmain p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certmain p).cq i).toQ : ℝ) - (((certmain p).lo i).toQ : ℝ) ≤ (((certmain p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certmain p).hi i) ((certmain p).cq i)) ((certmain p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certmain p).hi i).toQ : ℝ) - (((certmain p).cq i).toQ : ℝ) ≤ (((certmain p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certmain p) := mkCtx (certmain p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certmain p).nodes.map nodeShape = templateShapesmain := shapemain p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨41, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2301
namespace L2302
def p : Pmain where
  lo := CT755Cell13.leafLo ⟨42, by decide⟩
  hi := CT755Cell13.leafHi ⟨42, by decide⟩
  cq := ![⟨(140995383 : Int), 24999999⟩, ⟨(105289869 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(5289869 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(96555411918563 : Int), 999999999999⟩, ⟨(24138852979641 : Int), 249999999999⟩⟩, ⟨⟨(15407356144099 : Int), 199999999999⟩, ⟨(112744088792937 : Int), 999999999999⟩⟩), (⟨⟨(41719344120351 : Int), 499999999999⟩, ⟨(83438688240703 : Int), 999999999999⟩⟩, ⟨⟨(16488766623329 : Int), 249999999999⟩, ⟨(97846607475787 : Int), 999999999999⟩⟩), (⟨⟨(44914480647007 : Int), 499999999999⟩, ⟨(17965792258803 : Int), 199999999999⟩⟩, ⟨⟨(70347876961087 : Int), 999999999999⟩, ⟨(52890596473737 : Int), 499999999999⟩⟩),
    (⟨⟨(474965906987 : Int), 199999999999⟩, ⟨(296853691867 : Int), 124999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩), (⟨⟨(410443407061 : Int), 199999999999⟩, ⟨(1026108517653 : Int), 499999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(410443407061 : Int), 199999999999⟩, ⟨(1026108517653 : Int), 499999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(10359926898719 : Int), 999999999999⟩, ⟨(64749543117 : Int), 6249999999⟩⟩, ⟨⟨(9052063626659 : Int), 999999999999⟩, ⟨(5760128357783 : Int), 499999999999⟩⟩),
    (⟨⟨(474965906987 : Int), 199999999999⟩, ⟨(296853691867 : Int), 124999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩), (⟨⟨(410443407061 : Int), 199999999999⟩, ⟨(1026108517653 : Int), 499999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩), (⟨⟨(9192147298487 : Int), 999999999999⟩, ⟨(1149018412311 : Int), 124999999999⟩⟩, ⟨⟨(1786588551743 : Int), 249999999999⟩, ⟨(10859132813567 : Int), 999999999999⟩⟩),
    (⟨⟨(474965906987 : Int), 199999999999⟩, ⟨(296853691867 : Int), 124999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(4479288652763 : Int), 499999999999⟩, ⟨(8958577305527 : Int), 999999999999⟩⟩, ⟨⟨(6815169402067 : Int), 999999999999⟩, ⟨(10680153589689 : Int), 999999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certmain p)) (certmain p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certmain p) = true := checkNLI6_of_packed755K (certmain p) (by intro i; fin_cases i <;> norm_num [certmain, p, Pmain.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certmain p).lo i) ((certmain p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certmain p).lo i).toQ : ℝ) ≤ (((certmain p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certmain p).cq i) ((certmain p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certmain p).cq i).toQ : ℝ) ≤ (((certmain p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certmain p).cq i) ((certmain p).lo i)) ((certmain p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certmain p).cq i).toQ : ℝ) - (((certmain p).lo i).toQ : ℝ) ≤ (((certmain p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certmain p).hi i) ((certmain p).cq i)) ((certmain p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certmain p).hi i).toQ : ℝ) - (((certmain p).cq i).toQ : ℝ) ≤ (((certmain p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certmain p) := mkCtx (certmain p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certmain p).nodes.map nodeShape = templateShapesmain := shapemain p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨42, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2302
namespace L2303
def p : Pmain where
  lo := CT755Cell13.leafLo ⟨43, by decide⟩
  hi := CT755Cell13.leafHi ⟨43, by decide⟩
  cq := ![⟨(140995383 : Int), 24999999⟩, ⟨(115869607 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(5289869 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(51789016028323 : Int), 499999999999⟩, ⟨(103578032056647 : Int), 999999999999⟩⟩, ⟨⟨(85224989757399 : Int), 999999999999⟩, ⟨(59568277149643 : Int), 499999999999⟩⟩), (⟨⟨(93896623735581 : Int), 999999999999⟩, ⟨(46948311867791 : Int), 499999999999⟩⟩, ⟨⟨(19230786337249 : Int), 249999999999⟩, ⟨(27060097015139 : Int), 249999999999⟩⟩), (⟨⟨(48181178287417 : Int), 499999999999⟩, ⟨(19272471314967 : Int), 199999999999⟩⟩, ⟨⟨(77943228823691 : Int), 999999999999⟩, ⟨(3493333580093 : Int), 31249999999⟩⟩),
    (⟨⟨(474965906987 : Int), 199999999999⟩, ⟨(296853691867 : Int), 124999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩), (⟨⟨(2152854913829 : Int), 999999999999⟩, ⟨(215285491383 : Int), 99999999999⟩⟩, ⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(2152854913829 : Int), 999999999999⟩, ⟨(215285491383 : Int), 99999999999⟩⟩, ⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(5664729919029 : Int), 499999999999⟩, ⟨(11329459838059 : Int), 999999999999⟩⟩, ⟨⟨(4963231575849 : Int), 499999999999⟩, ⟨(12576909387539 : Int), 999999999999⟩⟩),
    (⟨⟨(474965906987 : Int), 199999999999⟩, ⟨(296853691867 : Int), 124999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩), (⟨⟨(2152854913829 : Int), 999999999999⟩, ⟨(215285491383 : Int), 99999999999⟩⟩, ⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(2505024289789 : Int), 249999999999⟩, ⟨(10020097159157 : Int), 999999999999⟩⟩, ⟨⟨(2069195193577 : Int), 249999999999⟩, ⟨(1150215606623 : Int), 99999999999⟩⟩),
    (⟨⟨(474965906987 : Int), 199999999999⟩, ⟨(296853691867 : Int), 124999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(4479288652763 : Int), 499999999999⟩, ⟨(8958577305527 : Int), 999999999999⟩⟩, ⟨⟨(6815169402067 : Int), 999999999999⟩, ⟨(10680153589689 : Int), 999999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certmain p)) (certmain p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certmain p) = true := checkNLI6_of_packed755K (certmain p) (by intro i; fin_cases i <;> norm_num [certmain, p, Pmain.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certmain p).lo i) ((certmain p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certmain p).lo i).toQ : ℝ) ≤ (((certmain p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certmain p).cq i) ((certmain p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certmain p).cq i).toQ : ℝ) ≤ (((certmain p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certmain p).cq i) ((certmain p).lo i)) ((certmain p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certmain p).cq i).toQ : ℝ) - (((certmain p).lo i).toQ : ℝ) ≤ (((certmain p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certmain p).hi i) ((certmain p).cq i)) ((certmain p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certmain p).hi i).toQ : ℝ) - (((certmain p).cq i).toQ : ℝ) ≤ (((certmain p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certmain p) := mkCtx (certmain p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certmain p).nodes.map nodeShape = templateShapesmain := shapemain p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨43, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2303
namespace L2304
def p : Pmain where
  lo := CT755Cell13.leafLo ⟨44, by decide⟩
  hi := CT755Cell13.leafHi ⟨44, by decide⟩
  cq := ![⟨(152838461 : Int), 24999999⟩, ⟨(105289869 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(5289869 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(10742330185307 : Int), 99999999999⟩, ⟨(107423301853071 : Int), 999999999999⟩⟩, ⟨⟨(3541013335303 : Int), 39999999999⟩, ⟨(3086543061373 : Int), 24999999999⟩⟩), (⟨⟨(8916110902619 : Int), 99999999999⟩, ⟨(89161109026191 : Int), 999999999999⟩⟩, ⟨⟨(72669500432157 : Int), 999999999999⟩, ⟨(103046350893669 : Int), 999999999999⟩⟩), (⟨⟨(95989641981667 : Int), 999999999999⟩, ⟨(23997410495417 : Int), 249999999999⟩⟩, ⟨⟨(77568386562933 : Int), 999999999999⟩, ⟨(22281084481291 : Int), 199999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(410443407061 : Int), 199999999999⟩, ⟨(1026108517653 : Int), 499999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(410443407061 : Int), 199999999999⟩, ⟨(1026108517653 : Int), 499999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(332628916719 : Int), 31249999999⟩, ⟨(10644125335009 : Int), 999999999999⟩⟩, ⟨⟨(14481149617 : Int), 1599999999⟩, ⟨(1503533872333 : Int), 124999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(410443407061 : Int), 199999999999⟩, ⟨(1026108517653 : Int), 499999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩), (⟨⟨(1246029506423 : Int), 124999999999⟩, ⟨(1993647210277 : Int), 199999999999⟩⟩, ⟨⟨(1030484643183 : Int), 124999999999⟩, ⟨(2858867231557 : Int), 249999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(974505086327 : Int), 99999999999⟩, ⟨(9745050863271 : Int), 999999999999⟩⟩, ⟨⟨(496838828453 : Int), 62499999999⟩, ⟨(2251565982707 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certmain p)) (certmain p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certmain p) = true := checkNLI6_of_packed755K (certmain p) (by intro i; fin_cases i <;> norm_num [certmain, p, Pmain.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certmain p).lo i) ((certmain p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certmain p).lo i).toQ : ℝ) ≤ (((certmain p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certmain p).cq i) ((certmain p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certmain p).cq i).toQ : ℝ) ≤ (((certmain p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certmain p).cq i) ((certmain p).lo i)) ((certmain p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certmain p).cq i).toQ : ℝ) - (((certmain p).lo i).toQ : ℝ) ≤ (((certmain p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certmain p).hi i) ((certmain p).cq i)) ((certmain p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certmain p).hi i).toQ : ℝ) - (((certmain p).cq i).toQ : ℝ) ≤ (((certmain p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certmain p) := mkCtx (certmain p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certmain p).nodes.map nodeShape = templateShapesmain := shapemain p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨44, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2304
namespace L2305
def p : Pmain where
  lo := CT755Cell13.leafLo ⟨45, by decide⟩
  hi := CT755Cell13.leafHi ⟨45, by decide⟩
  cq := ![⟨(152838461 : Int), 24999999⟩, ⟨(115869607 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(5289869 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(114154968891673 : Int), 999999999999⟩, ⟨(57077484445837 : Int), 499999999999⟩⟩, ⟨⟨(48364196777629 : Int), 499999999999⟩, ⟨(129252975693161 : Int), 999999999999⟩⟩), (⟨⟨(49697353640267 : Int), 499999999999⟩, ⟨(19878941456107 : Int), 199999999999⟩⟩, ⟨⟨(41838131845207 : Int), 499999999999⟩, ⟨(14118305142161 : Int), 124999999999⟩⟩), (⟨⟨(20400964046567 : Int), 199999999999⟩, ⟨(25501205058209 : Int), 249999999999⟩⟩, ⟨⟨(10608596520123 : Int), 124999999999⟩, ⟨(116650153078997 : Int), 999999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2152854913829 : Int), 999999999999⟩, ⟨(215285491383 : Int), 99999999999⟩⟩, ⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(2152854913829 : Int), 999999999999⟩, ⟨(215285491383 : Int), 99999999999⟩⟩, ⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(5664729919029 : Int), 499999999999⟩, ⟨(11329459838059 : Int), 999999999999⟩⟩, ⟨⟨(4963231575849 : Int), 499999999999⟩, ⟨(12576909387539 : Int), 999999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2152854913829 : Int), 999999999999⟩, ⟨(215285491383 : Int), 99999999999⟩⟩, ⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(428037955363 : Int), 39999999999⟩, ⟨(2675237221019 : Int), 249999999999⟩⟩, ⟨⟨(4597703471873 : Int), 499999999999⟩, ⟨(12019363759289 : Int), 999999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(974505086327 : Int), 99999999999⟩, ⟨(9745050863271 : Int), 999999999999⟩⟩, ⟨⟨(496838828453 : Int), 62499999999⟩, ⟨(2251565982707 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certmain p)) (certmain p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certmain p) = true := checkNLI6_of_packed755K (certmain p) (by intro i; fin_cases i <;> norm_num [certmain, p, Pmain.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certmain p).lo i) ((certmain p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certmain p).lo i).toQ : ℝ) ≤ (((certmain p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certmain p).cq i) ((certmain p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certmain p).cq i).toQ : ℝ) ≤ (((certmain p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certmain p).cq i) ((certmain p).lo i)) ((certmain p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certmain p).cq i).toQ : ℝ) - (((certmain p).lo i).toQ : ℝ) ≤ (((certmain p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certmain p).hi i) ((certmain p).cq i)) ((certmain p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certmain p).hi i).toQ : ℝ) - (((certmain p).cq i).toQ : ℝ) ≤ (((certmain p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certmain p) := mkCtx (certmain p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certmain p).nodes.map nodeShape = templateShapesmain := shapemain p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨45, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2305
namespace L2308
def p : Pmain where
  lo := CT755Cell13.leafLo ⟨48, by decide⟩
  hi := CT755Cell13.leafHi ⟨48, by decide⟩
  cq := ![⟨(152838461 : Int), 24999999⟩, ⟨(105289869 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(5289869 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(106183423920907 : Int), 999999999999⟩, ⟨(26545855980227 : Int), 249999999999⟩⟩, ⟨⟨(86248719903401 : Int), 999999999999⟩, ⟨(122926796696891 : Int), 999999999999⟩⟩), (⟨⟨(440660065073 : Int), 4999999999⟩, ⟨(88132013014601 : Int), 999999999999⟩⟩, ⟨⟨(70745878516477 : Int), 999999999999⟩, ⟨(25653367358087 : Int), 249999999999⟩⟩), (⟨⟨(47440865579129 : Int), 499999999999⟩, ⟨(94881731158259 : Int), 999999999999⟩⟩, ⟨⟨(75511290482827 : Int), 999999999999⟩, ⟨(55459739507129 : Int), 499999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(410443407061 : Int), 199999999999⟩, ⟨(1026108517653 : Int), 499999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(410443407061 : Int), 199999999999⟩, ⟨(1026108517653 : Int), 499999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(332628916719 : Int), 31249999999⟩, ⟨(10644125335009 : Int), 999999999999⟩⟩, ⟨⟨(14481149617 : Int), 1599999999⟩, ⟨(1503533872333 : Int), 124999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(410443407061 : Int), 199999999999⟩, ⟨(1026108517653 : Int), 499999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩), (⟨⟨(1246029506423 : Int), 124999999999⟩, ⟨(1993647210277 : Int), 199999999999⟩⟩, ⟨⟨(1030484643183 : Int), 124999999999⟩, ⟨(2858867231557 : Int), 249999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(8173650204389 : Int), 999999999999⟩, ⟨(817365020439 : Int), 99999999999⟩⟩, ⟨⟨(2853583416997 : Int), 499999999999⟩, ⟨(1005213221443 : Int), 99999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certmain p)) (certmain p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certmain p) = true := checkNLI6_of_packed755K (certmain p) (by intro i; fin_cases i <;> norm_num [certmain, p, Pmain.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certmain p).lo i) ((certmain p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certmain p).lo i).toQ : ℝ) ≤ (((certmain p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certmain p).cq i) ((certmain p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certmain p).cq i).toQ : ℝ) ≤ (((certmain p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certmain p).cq i) ((certmain p).lo i)) ((certmain p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certmain p).cq i).toQ : ℝ) - (((certmain p).lo i).toQ : ℝ) ≤ (((certmain p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certmain p).hi i) ((certmain p).cq i)) ((certmain p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certmain p).hi i).toQ : ℝ) - (((certmain p).cq i).toQ : ℝ) ≤ (((certmain p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certmain p) := mkCtx (certmain p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certmain p).nodes.map nodeShape = templateShapesmain := shapemain p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨48, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2308
namespace L2309
def p : Pmain where
  lo := CT755Cell13.leafLo ⟨49, by decide⟩
  hi := CT755Cell13.leafHi ⟨49, by decide⟩
  cq := ![⟨(152838461 : Int), 24999999⟩, ⟨(115869607 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(5289869 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(112946455003447 : Int), 999999999999⟩, ⟨(14118306875431 : Int), 124999999999⟩⟩, ⟨⟨(23648068813003 : Int), 249999999999⟩, ⟨(32177345348027 : Int), 249999999999⟩⟩), (⟨⟨(98342454493547 : Int), 999999999999⟩, ⟨(24585613623387 : Int), 249999999999⟩⟩, ⟨⟨(81787134830431 : Int), 999999999999⟩, ⟨(56243535823817 : Int), 499999999999⟩⟩), (⟨⟨(50462467601807 : Int), 499999999999⟩, ⟨(20184987040723 : Int), 199999999999⟩⟩, ⟨⟨(16590152136379 : Int), 199999999999⟩, ⟨(4646005836243 : Int), 39999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2152854913829 : Int), 999999999999⟩, ⟨(215285491383 : Int), 99999999999⟩⟩, ⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(2152854913829 : Int), 999999999999⟩, ⟨(215285491383 : Int), 99999999999⟩⟩, ⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(5664729919029 : Int), 499999999999⟩, ⟨(11329459838059 : Int), 999999999999⟩⟩, ⟨⟨(4963231575849 : Int), 499999999999⟩, ⟨(12576909387539 : Int), 999999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2152854913829 : Int), 999999999999⟩, ⟨(215285491383 : Int), 99999999999⟩⟩, ⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(428037955363 : Int), 39999999999⟩, ⟨(2675237221019 : Int), 249999999999⟩⟩, ⟨⟨(4597703471873 : Int), 499999999999⟩, ⟨(12019363759289 : Int), 999999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(8173650204389 : Int), 999999999999⟩, ⟨(817365020439 : Int), 99999999999⟩⟩, ⟨⟨(2853583416997 : Int), 499999999999⟩, ⟨(1005213221443 : Int), 99999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certmain p)) (certmain p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certmain p) = true := checkNLI6_of_packed755K (certmain p) (by intro i; fin_cases i <;> norm_num [certmain, p, Pmain.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certmain p).lo i) ((certmain p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certmain p).lo i).toQ : ℝ) ≤ (((certmain p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certmain p).cq i) ((certmain p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certmain p).cq i).toQ : ℝ) ≤ (((certmain p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certmain p).cq i) ((certmain p).lo i)) ((certmain p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certmain p).cq i).toQ : ℝ) - (((certmain p).lo i).toQ : ℝ) ≤ (((certmain p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certmain p).hi i) ((certmain p).cq i)) ((certmain p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certmain p).hi i).toQ : ℝ) - (((certmain p).cq i).toQ : ℝ) ≤ (((certmain p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certmain p) := mkCtx (certmain p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certmain p).nodes.map nodeShape = templateShapesmain := shapemain p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨49, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2309
namespace L2310
def p : Pmain where
  lo := CT755Cell13.leafLo ⟨50, by decide⟩
  hi := CT755Cell13.leafHi ⟨50, by decide⟩
  cq := ![⟨(140995383 : Int), 24999999⟩, ⟨(55289869 : Int), 12499999⟩, ⟨(5469 : Int), 999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(5289869 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(109503599691639 : Int), 999999999999⟩, ⟨(2737589992291 : Int), 24999999999⟩⟩, ⟨⟨(45026788247703 : Int), 499999999999⟩, ⟨(125985832740193 : Int), 999999999999⟩⟩), (⟨⟨(96975879809353 : Int), 999999999999⟩, ⟨(48487939904677 : Int), 499999999999⟩⟩, ⟨⟨(37886156242887 : Int), 499999999999⟩, ⟨(28577962652797 : Int), 249999999999⟩⟩), (⟨⟨(53916280051879 : Int), 499999999999⟩, ⟨(107832560103759 : Int), 999999999999⟩⟩, ⟨⟨(87712093513721 : Int), 999999999999⟩, ⟨(62374495365697 : Int), 499999999999⟩⟩),
    (⟨⟨(474965906987 : Int), 199999999999⟩, ⟨(296853691867 : Int), 124999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩), (⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(25110002487 : Int), 1999999999⟩, ⟨(12555001243501 : Int), 999999999999⟩⟩, ⟨⟨(11205392383229 : Int), 999999999999⟩, ⟨(13772991468323 : Int), 999999999999⟩⟩),
    (⟨⟨(474965906987 : Int), 199999999999⟩, ⟨(296853691867 : Int), 124999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩), (⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(5491219819291 : Int), 499999999999⟩, ⟨(10982439638583 : Int), 999999999999⟩⟩, ⟨⟨(2277560732967 : Int), 249999999999⟩, ⟨(6289503846739 : Int), 499999999999⟩⟩),
    (⟨⟨(474965906987 : Int), 199999999999⟩, ⟨(296853691867 : Int), 124999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(9989479393081 : Int), 999999999999⟩, ⟨(4994739696541 : Int), 499999999999⟩⟩, ⟨⟨(8274767868361 : Int), 999999999999⟩, ⟨(2862555827123 : Int), 249999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certmain p)) (certmain p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certmain p) = true := checkNLI6_of_packed755K (certmain p) (by intro i; fin_cases i <;> norm_num [certmain, p, Pmain.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certmain p).lo i) ((certmain p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certmain p).lo i).toQ : ℝ) ≤ (((certmain p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certmain p).cq i) ((certmain p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certmain p).cq i).toQ : ℝ) ≤ (((certmain p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certmain p).cq i) ((certmain p).lo i)) ((certmain p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certmain p).cq i).toQ : ℝ) - (((certmain p).lo i).toQ : ℝ) ≤ (((certmain p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certmain p).hi i) ((certmain p).cq i)) ((certmain p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certmain p).hi i).toQ : ℝ) - (((certmain p).cq i).toQ : ℝ) ≤ (((certmain p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certmain p) := mkCtx (certmain p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certmain p).nodes.map nodeShape = templateShapesmain := shapemain p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨50, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2310
namespace L2311
def p : Pmain where
  lo := CT755Cell13.leafLo ⟨51, by decide⟩
  hi := CT755Cell13.leafHi ⟨51, by decide⟩
  cq := ![⟨(152838461 : Int), 24999999⟩, ⟨(55289869 : Int), 12499999⟩, ⟨(5469 : Int), 999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(5289869 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(119656671132331 : Int), 999999999999⟩, ⟨(29914167783083 : Int), 249999999999⟩⟩, ⟨⟨(10076887326837 : Int), 99999999999⟩, ⟨(135945106837889 : Int), 999999999999⟩⟩), (⟨⟨(397574390261 : Int), 3906249999⟩, ⟨(101779043906817 : Int), 999999999999⟩⟩, ⟨⟨(40722558555941 : Int), 499999999999⟩, ⟨(11867872789933 : Int), 99999999999⟩⟩), (⟨⟨(113173449840939 : Int), 999999999999⟩, ⟨(5658672492047 : Int), 49999999999⟩⟩, ⟨⟨(94067901073303 : Int), 999999999999⟩, ⟨(129490113466097 : Int), 999999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(25110002487 : Int), 1999999999⟩, ⟨(12555001243501 : Int), 999999999999⟩⟩, ⟨⟨(11205392383229 : Int), 999999999999⟩, ⟨(13772991468323 : Int), 999999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(5783071164177 : Int), 499999999999⟩, ⟨(2313228465671 : Int), 199999999999⟩⟩, ⟨⟨(9919839575891 : Int), 999999999999⟩, ⟨(13005694118657 : Int), 999999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(10641625095409 : Int), 999999999999⟩, ⟨(1064162509541 : Int), 99999999999⟩⟩, ⟨⟨(915833219113 : Int), 99999999999⟩, ⟨(93297515077 : Int), 7812499999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certmain p)) (certmain p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certmain p) = true := checkNLI6_of_packed755K (certmain p) (by intro i; fin_cases i <;> norm_num [certmain, p, Pmain.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certmain p).lo i) ((certmain p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certmain p).lo i).toQ : ℝ) ≤ (((certmain p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certmain p).cq i) ((certmain p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certmain p).cq i).toQ : ℝ) ≤ (((certmain p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certmain p).cq i) ((certmain p).lo i)) ((certmain p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certmain p).cq i).toQ : ℝ) - (((certmain p).lo i).toQ : ℝ) ≤ (((certmain p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certmain p).hi i) ((certmain p).cq i)) ((certmain p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certmain p).hi i).toQ : ℝ) - (((certmain p).cq i).toQ : ℝ) ≤ (((certmain p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certmain p) := mkCtx (certmain p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certmain p).nodes.map nodeShape = templateShapesmain := shapemain p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨51, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2311
namespace L2312
def p : Pmain where
  lo := CT755Cell13.leafLo ⟨52, by decide⟩
  hi := CT755Cell13.leafHi ⟨52, by decide⟩
  cq := ![⟨(73458461 : Int), 12499999⟩, ⟨(55289869 : Int), 12499999⟩, ⟨(30283 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 12499999⟩, ⟨(5289869 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(60330016022539 : Int), 499999999999⟩, ⟨(120660032045079 : Int), 999999999999⟩⟩, ⟨⟨(367268883141 : Int), 3906249999⟩, ⟨(142400033091183 : Int), 999999999999⟩⟩), (⟨⟨(104680383280821 : Int), 999999999999⟩, ⟨(52340191640411 : Int), 499999999999⟩⟩, ⟨⟨(10021824732897 : Int), 124999999999⟩, ⟨(124450790054211 : Int), 999999999999⟩⟩), (⟨⟨(6124659943489 : Int), 49999999999⟩, ⟨(122493198869781 : Int), 999999999999⟩⟩, ⟨⟨(98502829150211 : Int), 999999999999⟩, ⟨(71250193312207 : Int), 499999999999⟩⟩),
    (⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(523367516483 : Int), 39999999999⟩, ⟨(3271046978019 : Int), 249999999999⟩⟩, ⟨⟨(11907622920933 : Int), 999999999999⟩, ⟨(14163349286447 : Int), 999999999999⟩⟩),
    (⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(11288012578919 : Int), 999999999999⟩, ⟨(282200314473 : Int), 24999999999⟩⟩, ⟨⟨(2276483050853 : Int), 249999999999⟩, ⟨(13111844060641 : Int), 999999999999⟩⟩),
    (⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(11085352718657 : Int), 999999999999⟩, ⟨(5542676359329 : Int), 499999999999⟩⟩, ⟨⟨(1872867367321 : Int), 199999999999⟩, ⟨(12572958498487 : Int), 999999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certmain p)) (certmain p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certmain p) = true := checkNLI6_of_packed755K (certmain p) (by intro i; fin_cases i <;> norm_num [certmain, p, Pmain.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certmain p).lo i) ((certmain p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certmain p).lo i).toQ : ℝ) ≤ (((certmain p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certmain p).cq i) ((certmain p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certmain p).cq i).toQ : ℝ) ≤ (((certmain p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certmain p).cq i) ((certmain p).lo i)) ((certmain p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certmain p).cq i).toQ : ℝ) - (((certmain p).lo i).toQ : ℝ) ≤ (((certmain p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certmain p).hi i) ((certmain p).cq i)) ((certmain p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certmain p).hi i).toQ : ℝ) - (((certmain p).cq i).toQ : ℝ) ≤ (((certmain p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certmain p) := mkCtx (certmain p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certmain p).nodes.map nodeShape = templateShapesmain := shapemain p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨52, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2312
namespace L2313
def p : Pmain where
  lo := CT755Cell13.leafLo ⟨53, by decide⟩
  hi := CT755Cell13.leafHi ⟨53, by decide⟩
  cq := ![⟨(140995383 : Int), 24999999⟩, ⟨(55289869 : Int), 12499999⟩, ⟨(5469 : Int), 999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(5289869 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3391758120289 : Int), 31249999999⟩, ⟨(108536259849249 : Int), 999999999999⟩⟩, ⟨⟨(1380497323301 : Int), 15624999999⟩, ⟨(125515711251767 : Int), 999999999999⟩⟩), (⟨⟨(96119208133219 : Int), 999999999999⟩, ⟨(4805960406661 : Int), 49999999999⟩⟩, ⟨⟨(14843082714061 : Int), 199999999999⟩, ⟨(113885366631991 : Int), 999999999999⟩⟩), (⟨⟨(26719995499209 : Int), 249999999999⟩, ⟨(106879981996837 : Int), 999999999999⟩⟩, ⟨⟨(43014644857837 : Int), 499999999999⟩, ⟨(15535052308361 : Int), 124999999999⟩⟩),
    (⟨⟨(474965906987 : Int), 199999999999⟩, ⟨(296853691867 : Int), 124999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩), (⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(25110002487 : Int), 1999999999⟩, ⟨(12555001243501 : Int), 999999999999⟩⟩, ⟨⟨(11205392383229 : Int), 999999999999⟩, ⟨(13772991468323 : Int), 999999999999⟩⟩),
    (⟨⟨(474965906987 : Int), 199999999999⟩, ⟨(296853691867 : Int), 124999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩), (⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(5491219819291 : Int), 499999999999⟩, ⟨(10982439638583 : Int), 999999999999⟩⟩, ⟨⟨(2277560732967 : Int), 249999999999⟩, ⟨(6289503846739 : Int), 499999999999⟩⟩),
    (⟨⟨(474965906987 : Int), 199999999999⟩, ⟨(296853691867 : Int), 124999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(8460198820701 : Int), 999999999999⟩, ⟨(4230099410351 : Int), 499999999999⟩⟩, ⟨⟨(384224881549 : Int), 62499999999⟩, ⟨(1026435413037 : Int), 99999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certmain p)) (certmain p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certmain p) = true := checkNLI6_of_packed755K (certmain p) (by intro i; fin_cases i <;> norm_num [certmain, p, Pmain.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certmain p).lo i) ((certmain p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certmain p).lo i).toQ : ℝ) ≤ (((certmain p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certmain p).cq i) ((certmain p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certmain p).cq i).toQ : ℝ) ≤ (((certmain p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certmain p).cq i) ((certmain p).lo i)) ((certmain p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certmain p).cq i).toQ : ℝ) - (((certmain p).lo i).toQ : ℝ) ≤ (((certmain p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certmain p).hi i) ((certmain p).cq i)) ((certmain p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certmain p).hi i).toQ : ℝ) - (((certmain p).cq i).toQ : ℝ) ≤ (((certmain p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certmain p) := mkCtx (certmain p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certmain p).nodes.map nodeShape = templateShapesmain := shapemain p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨53, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2313
namespace L2314
def p : Pmain where
  lo := CT755Cell13.leafLo ⟨54, by decide⟩
  hi := CT755Cell13.leafHi ⟨54, by decide⟩
  cq := ![⟨(152838461 : Int), 24999999⟩, ⟨(55289869 : Int), 12499999⟩, ⟨(5469 : Int), 999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(5289869 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(118956747073977 : Int), 999999999999⟩, ⟨(59478373536989 : Int), 499999999999⟩⟩, ⟨⟨(49696575830587 : Int), 499999999999⟩, ⟨(135729203754031 : Int), 999999999999⟩⟩), (⟨⟨(101183693887527 : Int), 999999999999⟩, ⟨(12647961735941 : Int), 124999999999⟩⟩, ⟨⟨(10028290955187 : Int), 124999999999⟩, ⟨(23698114836931 : Int), 199999999999⟩⟩), (⟨⟨(11251144897161 : Int), 99999999999⟩, ⟨(112511448971611 : Int), 999999999999⟩⟩, ⟨⟨(46381239027533 : Int), 499999999999⟩, ⟨(64638949102817 : Int), 499999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(25110002487 : Int), 1999999999⟩, ⟨(12555001243501 : Int), 999999999999⟩⟩, ⟨⟨(11205392383229 : Int), 999999999999⟩, ⟨(13772991468323 : Int), 999999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(5783071164177 : Int), 499999999999⟩, ⟨(2313228465671 : Int), 199999999999⟩⟩, ⟨⟨(9919839575891 : Int), 999999999999⟩, ⟨(13005694118657 : Int), 999999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2315547999839 : Int), 249999999999⟩, ⟨(9262191999357 : Int), 999999999999⟩⟩, ⟨⟨(57432797819 : Int), 7812499999⟩, ⟨(10841279764627 : Int), 999999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certmain p)) (certmain p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certmain p) = true := checkNLI6_of_packed755K (certmain p) (by intro i; fin_cases i <;> norm_num [certmain, p, Pmain.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certmain p).lo i) ((certmain p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certmain p).lo i).toQ : ℝ) ≤ (((certmain p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certmain p).cq i) ((certmain p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certmain p).cq i).toQ : ℝ) ≤ (((certmain p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certmain p).cq i) ((certmain p).lo i)) ((certmain p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certmain p).cq i).toQ : ℝ) - (((certmain p).lo i).toQ : ℝ) ≤ (((certmain p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certmain p).hi i) ((certmain p).cq i)) ((certmain p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certmain p).hi i).toQ : ℝ) - (((certmain p).cq i).toQ : ℝ) ≤ (((certmain p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certmain p) := mkCtx (certmain p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certmain p).nodes.map nodeShape = templateShapesmain := shapemain p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨54, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2314
namespace L2315
def p : Pmain where
  lo := CT755Cell13.leafLo ⟨55, by decide⟩
  hi := CT755Cell13.leafHi ⟨55, by decide⟩
  cq := ![⟨(140995383 : Int), 24999999⟩, ⟨(55289869 : Int), 12499999⟩, ⟨(30283 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(5289869 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(1148815722781 : Int), 9999999999⟩, ⟨(114881572278101 : Int), 999999999999⟩⟩, ⟨⟨(95432627192991 : Int), 999999999999⟩, ⟨(32871116657733 : Int), 249999999999⟩⟩), (⟨⟨(10173858737907 : Int), 99999999999⟩, ⟨(101738587379071 : Int), 999999999999⟩⟩, ⟨⟨(80432836330153 : Int), 999999999999⟩, ⟨(119298110478181 : Int), 999999999999⟩⟩), (⟨⟨(11905081569221 : Int), 99999999999⟩, ⟨(119050815692211 : Int), 999999999999⟩⟩, ⟨⟨(49170858769391 : Int), 499999999999⟩, ⟨(68328434830391 : Int), 499999999999⟩⟩),
    (⟨⟨(474965906987 : Int), 199999999999⟩, ⟨(296853691867 : Int), 124999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩), (⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(523367516483 : Int), 39999999999⟩, ⟨(3271046978019 : Int), 249999999999⟩⟩, ⟨⟨(11907622920933 : Int), 999999999999⟩, ⟨(14163349286447 : Int), 999999999999⟩⟩),
    (⟨⟨(474965906987 : Int), 199999999999⟩, ⟨(296853691867 : Int), 124999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩), (⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(5491219819291 : Int), 499999999999⟩, ⟨(10982439638583 : Int), 999999999999⟩⟩, ⟨⟨(2277560732967 : Int), 249999999999⟩, ⟨(6289503846739 : Int), 499999999999⟩⟩),
    (⟨⟨(474965906987 : Int), 199999999999⟩, ⟨(296853691867 : Int), 124999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(1180730654657 : Int), 124999999999⟩, ⟨(9445845237257 : Int), 999999999999⟩⟩, ⟨⟨(3808599641389 : Int), 499999999999⟩, ⟨(2743472475473 : Int), 249999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certmain p)) (certmain p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certmain p) = true := checkNLI6_of_packed755K (certmain p) (by intro i; fin_cases i <;> norm_num [certmain, p, Pmain.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certmain p).lo i) ((certmain p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certmain p).lo i).toQ : ℝ) ≤ (((certmain p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certmain p).cq i) ((certmain p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certmain p).cq i).toQ : ℝ) ≤ (((certmain p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certmain p).cq i) ((certmain p).lo i)) ((certmain p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certmain p).cq i).toQ : ℝ) - (((certmain p).lo i).toQ : ℝ) ≤ (((certmain p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certmain p).hi i) ((certmain p).cq i)) ((certmain p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certmain p).hi i).toQ : ℝ) - (((certmain p).cq i).toQ : ℝ) ≤ (((certmain p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certmain p) := mkCtx (certmain p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certmain p).nodes.map nodeShape = templateShapesmain := shapemain p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨55, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2315
namespace L2316
def p : Pmain where
  lo := CT755Cell13.leafLo ⟨56, by decide⟩
  hi := CT755Cell13.leafHi ⟨56, by decide⟩
  cq := ![⟨(152838461 : Int), 24999999⟩, ⟨(55289869 : Int), 12499999⟩, ⟨(30283 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(5289869 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(31362118716361 : Int), 249999999999⟩, ⟨(25089694973089 : Int), 199999999999⟩⟩, ⟨⟨(106497733644301 : Int), 999999999999⟩, ⟨(70945176757761 : Int), 499999999999⟩⟩), (⟨⟨(106705507603941 : Int), 999999999999⟩, ⟨(53352753801971 : Int), 499999999999⟩⟩, ⟨⟨(86192542810883 : Int), 999999999999⟩, ⟨(61933384111123 : Int), 499999999999⟩⟩), (⟨⟨(124862926116407 : Int), 999999999999⟩, ⟨(15607865764551 : Int), 124999999999⟩⟩, ⟨⟨(26287516876093 : Int), 249999999999⟩, ⟨(141862482498119 : Int), 999999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(523367516483 : Int), 39999999999⟩, ⟨(3271046978019 : Int), 249999999999⟩⟩, ⟨⟨(11907622920933 : Int), 999999999999⟩, ⟨(14163349286447 : Int), 999999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(5783071164177 : Int), 499999999999⟩, ⟨(2313228465671 : Int), 199999999999⟩⟩, ⟨⟨(9919839575891 : Int), 999999999999⟩, ⟨(13005694118657 : Int), 999999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(10099784825537 : Int), 999999999999⟩, ⟨(5049892412769 : Int), 499999999999⟩⟩, ⟨⟨(2132371996611 : Int), 249999999999⟩, ⟨(11456838208399 : Int), 999999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certmain p)) (certmain p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certmain p) = true := checkNLI6_of_packed755K (certmain p) (by intro i; fin_cases i <;> norm_num [certmain, p, Pmain.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certmain p).lo i) ((certmain p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certmain p).lo i).toQ : ℝ) ≤ (((certmain p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certmain p).cq i) ((certmain p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certmain p).cq i).toQ : ℝ) ≤ (((certmain p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certmain p).cq i) ((certmain p).lo i)) ((certmain p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certmain p).cq i).toQ : ℝ) - (((certmain p).lo i).toQ : ℝ) ≤ (((certmain p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certmain p).hi i) ((certmain p).cq i)) ((certmain p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certmain p).hi i).toQ : ℝ) - (((certmain p).cq i).toQ : ℝ) ≤ (((certmain p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certmain p) := mkCtx (certmain p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certmain p).nodes.map nodeShape = templateShapesmain := shapemain p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨56, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2316
namespace L2317
def p : Pmain where
  lo := CT755Cell13.leafLo ⟨57, by decide⟩
  hi := CT755Cell13.leafHi ⟨57, by decide⟩
  cq := ![⟨(140995383 : Int), 24999999⟩, ⟨(55289869 : Int), 12499999⟩, ⟨(5469 : Int), 999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(5289869 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(108358257582631 : Int), 999999999999⟩, ⟨(13544782197829 : Int), 124999999999⟩⟩, ⟨⟨(87544340962237 : Int), 999999999999⟩, ⟨(125773655183331 : Int), 999999999999⟩⟩), (⟨⟨(47980785075901 : Int), 499999999999⟩, ⟨(95961570151803 : Int), 999999999999⟩⟩, ⟨⟨(14696103983207 : Int), 199999999999⟩, ⟨(114095832898787 : Int), 999999999999⟩⟩), (⟨⟨(13338087008579 : Int), 124999999999⟩, ⟨(106704696068633 : Int), 999999999999⟩⟩, ⟨⟨(85195387773607 : Int), 999999999999⟩, ⟨(124553322831241 : Int), 999999999999⟩⟩),
    (⟨⟨(474965906987 : Int), 199999999999⟩, ⟨(296853691867 : Int), 124999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩), (⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(25110002487 : Int), 1999999999⟩, ⟨(12555001243501 : Int), 999999999999⟩⟩, ⟨⟨(11205392383229 : Int), 999999999999⟩, ⟨(13772991468323 : Int), 999999999999⟩⟩),
    (⟨⟨(474965906987 : Int), 199999999999⟩, ⟨(296853691867 : Int), 124999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩), (⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(9624346673299 : Int), 999999999999⟩, ⟨(96243466733 : Int), 9999999999⟩⟩, ⟨⟨(7143606649253 : Int), 999999999999⟩, ⟨(5792775280823 : Int), 499999999999⟩⟩),
    (⟨⟨(474965906987 : Int), 199999999999⟩, ⟨(296853691867 : Int), 124999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(9989479393081 : Int), 999999999999⟩, ⟨(4994739696541 : Int), 499999999999⟩⟩, ⟨⟨(8274767868361 : Int), 999999999999⟩, ⟨(2862555827123 : Int), 249999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certmain p)) (certmain p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certmain p) = true := checkNLI6_of_packed755K (certmain p) (by intro i; fin_cases i <;> norm_num [certmain, p, Pmain.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certmain p).lo i) ((certmain p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certmain p).lo i).toQ : ℝ) ≤ (((certmain p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certmain p).cq i) ((certmain p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certmain p).cq i).toQ : ℝ) ≤ (((certmain p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certmain p).cq i) ((certmain p).lo i)) ((certmain p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certmain p).cq i).toQ : ℝ) - (((certmain p).lo i).toQ : ℝ) ≤ (((certmain p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certmain p).hi i) ((certmain p).cq i)) ((certmain p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certmain p).hi i).toQ : ℝ) - (((certmain p).cq i).toQ : ℝ) ≤ (((certmain p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certmain p) := mkCtx (certmain p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certmain p).nodes.map nodeShape = templateShapesmain := shapemain p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨57, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2317
namespace L2318
def p : Pmain where
  lo := CT755Cell13.leafLo ⟨58, by decide⟩
  hi := CT755Cell13.leafHi ⟨58, by decide⟩
  cq := ![⟨(152838461 : Int), 24999999⟩, ⟨(55289869 : Int), 12499999⟩, ⟨(5469 : Int), 999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(5289869 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(118922247942411 : Int), 999999999999⟩, ⟨(29730561985603 : Int), 249999999999⟩⟩, ⟨⟨(24697937925481 : Int), 249999999999⟩, ⟨(136107280874383 : Int), 999999999999⟩⟩), (⟨⟨(10115434919163 : Int), 99999999999⟩, ⟨(101154349191631 : Int), 999999999999⟩⟩, ⟨⟨(79697526963931 : Int), 999999999999⟩, ⟨(7424807688113 : Int), 62499999999⟩⟩), (⟨⟨(28119704766811 : Int), 249999999999⟩, ⟨(22495763813449 : Int), 199999999999⟩⟩, ⟨⟨(46076063185203 : Int), 499999999999⟩, ⟨(129657067230971 : Int), 999999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(25110002487 : Int), 1999999999⟩, ⟨(12555001243501 : Int), 999999999999⟩⟩, ⟨⟨(11205392383229 : Int), 999999999999⟩, ⟨(13772991468323 : Int), 999999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(5174869753619 : Int), 499999999999⟩, ⟨(10349739507239 : Int), 999999999999⟩⟩, ⟨⟨(2060373872281 : Int), 249999999999⟩, ⟨(6047974202949 : Int), 499999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(10641625095409 : Int), 999999999999⟩, ⟨(1064162509541 : Int), 99999999999⟩⟩, ⟨⟨(915833219113 : Int), 99999999999⟩, ⟨(93297515077 : Int), 7812499999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certmain p)) (certmain p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certmain p) = true := checkNLI6_of_packed755K (certmain p) (by intro i; fin_cases i <;> norm_num [certmain, p, Pmain.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certmain p).lo i) ((certmain p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certmain p).lo i).toQ : ℝ) ≤ (((certmain p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certmain p).cq i) ((certmain p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certmain p).cq i).toQ : ℝ) ≤ (((certmain p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certmain p).cq i) ((certmain p).lo i)) ((certmain p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certmain p).cq i).toQ : ℝ) - (((certmain p).lo i).toQ : ℝ) ≤ (((certmain p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certmain p).hi i) ((certmain p).cq i)) ((certmain p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certmain p).hi i).toQ : ℝ) - (((certmain p).cq i).toQ : ℝ) ≤ (((certmain p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certmain p) := mkCtx (certmain p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certmain p).nodes.map nodeShape = templateShapesmain := shapemain p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨58, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2318
namespace L2319
def p : Pmain where
  lo := CT755Cell13.leafLo ⟨59, by decide⟩
  hi := CT755Cell13.leafHi ⟨59, by decide⟩
  cq := ![⟨(140995383 : Int), 24999999⟩, ⟨(55289869 : Int), 12499999⟩, ⟨(30283 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(5289869 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(456996073691 : Int), 3999999999⟩, ⟨(114249018422751 : Int), 999999999999⟩⟩, ⟨⟨(23521667047923 : Int), 249999999999⟩, ⟨(6567605212273 : Int), 49999999999⟩⟩), (⟨⟨(101178400619711 : Int), 999999999999⟩, ⟨(1580912509683 : Int), 15624999999⟩⟩, ⟨⟨(79230116558753 : Int), 999999999999⟩, ⟨(23830003049947 : Int), 199999999999⟩⟩), (⟨⟨(29598826351229 : Int), 249999999999⟩, ⟨(118395305404917 : Int), 999999999999⟩⟩, ⟨⟨(757125925797 : Int), 7812499999⟩, ⟨(27307828893047 : Int), 199999999999⟩⟩),
    (⟨⟨(474965906987 : Int), 199999999999⟩, ⟨(296853691867 : Int), 124999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩), (⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(523367516483 : Int), 39999999999⟩, ⟨(3271046978019 : Int), 249999999999⟩⟩, ⟨⟨(11907622920933 : Int), 999999999999⟩, ⟨(14163349286447 : Int), 999999999999⟩⟩),
    (⟨⟨(474965906987 : Int), 199999999999⟩, ⟨(296853691867 : Int), 124999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩), (⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(9624346673299 : Int), 999999999999⟩, ⟨(96243466733 : Int), 9999999999⟩⟩, ⟨⟨(7143606649253 : Int), 999999999999⟩, ⟨(5792775280823 : Int), 499999999999⟩⟩),
    (⟨⟨(474965906987 : Int), 199999999999⟩, ⟨(296853691867 : Int), 124999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(10796346589031 : Int), 999999999999⟩, ⟨(1349543323629 : Int), 124999999999⟩⟩, ⟨⟨(4683343957357 : Int), 499999999999⟩, ⟨(2411533593789 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certmain p)) (certmain p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certmain p) = true := checkNLI6_of_packed755K (certmain p) (by intro i; fin_cases i <;> norm_num [certmain, p, Pmain.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certmain p).lo i) ((certmain p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certmain p).lo i).toQ : ℝ) ≤ (((certmain p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certmain p).cq i) ((certmain p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certmain p).cq i).toQ : ℝ) ≤ (((certmain p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certmain p).cq i) ((certmain p).lo i)) ((certmain p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certmain p).cq i).toQ : ℝ) - (((certmain p).lo i).toQ : ℝ) ≤ (((certmain p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certmain p).hi i) ((certmain p).cq i)) ((certmain p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certmain p).hi i).toQ : ℝ) - (((certmain p).cq i).toQ : ℝ) ≤ (((certmain p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certmain p) := mkCtx (certmain p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certmain p).nodes.map nodeShape = templateShapesmain := shapemain p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨59, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2319
namespace L2320
def p : Pmain where
  lo := CT755Cell13.leafLo ⟨60, by decide⟩
  hi := CT755Cell13.leafHi ⟨60, by decide⟩
  cq := ![⟨(152838461 : Int), 24999999⟩, ⟨(55289869 : Int), 12499999⟩, ⟨(30283 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(5289869 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3124849241233 : Int), 24999999999⟩, ⟨(124993969649321 : Int), 999999999999⟩⟩, ⟨⟨(4215765548971 : Int), 39999999999⟩, ⟨(5676486296287 : Int), 39999999999⟩⟩), (⟨⟨(26579727240941 : Int), 249999999999⟩, ⟨(21263781792753 : Int), 199999999999⟩⟩, ⟨⟨(85244273021721 : Int), 999999999999⟩, ⟨(123858123364957 : Int), 999999999999⟩⟩), (⟨⟨(124410542368567 : Int), 999999999999⟩, ⟨(15551317796071 : Int), 124999999999⟩⟩, ⟨⟨(52008889448337 : Int), 499999999999⟩, ⟨(141902317734013 : Int), 999999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(523367516483 : Int), 39999999999⟩, ⟨(3271046978019 : Int), 249999999999⟩⟩, ⟨⟨(11907622920933 : Int), 999999999999⟩, ⟨(14163349286447 : Int), 999999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(5174869753619 : Int), 499999999999⟩, ⟨(10349739507239 : Int), 999999999999⟩⟩, ⟨⟨(2060373872281 : Int), 249999999999⟩, ⟨(6047974202949 : Int), 499999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2269450708297 : Int), 199999999999⟩, ⟨(5673626770743 : Int), 499999999999⟩⟩, ⟨⟨(2017866285687 : Int), 199999999999⟩, ⟨(2495802213291 : Int), 199999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certmain p)) (certmain p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certmain p) = true := checkNLI6_of_packed755K (certmain p) (by intro i; fin_cases i <;> norm_num [certmain, p, Pmain.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certmain p).lo i) ((certmain p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certmain p).lo i).toQ : ℝ) ≤ (((certmain p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certmain p).cq i) ((certmain p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certmain p).cq i).toQ : ℝ) ≤ (((certmain p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certmain p).cq i) ((certmain p).lo i)) ((certmain p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certmain p).cq i).toQ : ℝ) - (((certmain p).lo i).toQ : ℝ) ≤ (((certmain p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certmain p).hi i) ((certmain p).cq i)) ((certmain p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certmain p).hi i).toQ : ℝ) - (((certmain p).cq i).toQ : ℝ) ≤ (((certmain p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certmain p) := mkCtx (certmain p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certmain p).nodes.map nodeShape = templateShapesmain := shapemain p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨60, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2320
namespace L2321
def p : Pmain where
  lo := CT755Cell13.leafLo ⟨61, by decide⟩
  hi := CT755Cell13.leafHi ⟨61, by decide⟩
  cq := ![⟨(140995383 : Int), 24999999⟩, ⟨(105289869 : Int), 24999999⟩, ⟨(5469 : Int), 999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(5289869 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(10427547442009 : Int), 99999999999⟩, ⟨(104275474420091 : Int), 999999999999⟩⟩, ⟨⟨(86919450732023 : Int), 999999999999⟩, ⟨(23825833219859 : Int), 199999999999⟩⟩), (⟨⟨(18022001311801 : Int), 199999999999⟩, ⟨(45055003279503 : Int), 499999999999⟩⟩, ⟨⟨(74500430121817 : Int), 999999999999⟩, ⟨(103389131323327 : Int), 999999999999⟩⟩), (⟨⟨(51342108361807 : Int), 499999999999⟩, ⟨(20536843344723 : Int), 199999999999⟩⟩, ⟨⟨(21172448425507 : Int), 249999999999⟩, ⟨(11796497603523 : Int), 99999999999⟩⟩),
    (⟨⟨(474965906987 : Int), 199999999999⟩, ⟨(296853691867 : Int), 124999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩), (⟨⟨(410443407061 : Int), 199999999999⟩, ⟨(1026108517653 : Int), 499999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(410443407061 : Int), 199999999999⟩, ⟨(1026108517653 : Int), 499999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(306815079029 : Int), 24999999999⟩, ⟨(12272603161161 : Int), 999999999999⟩⟩, ⟨⟨(5603782632007 : Int), 499999999999⟩, ⟨(13252322723037 : Int), 999999999999⟩⟩),
    (⟨⟨(474965906987 : Int), 199999999999⟩, ⟨(296853691867 : Int), 124999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩), (⟨⟨(410443407061 : Int), 199999999999⟩, ⟨(1026108517653 : Int), 499999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩), (⟨⟨(9192147298487 : Int), 999999999999⟩, ⟨(1149018412311 : Int), 124999999999⟩⟩, ⟨⟨(1786588551743 : Int), 249999999999⟩, ⟨(10859132813567 : Int), 999999999999⟩⟩),
    (⟨⟨(474965906987 : Int), 199999999999⟩, ⟨(296853691867 : Int), 124999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(8460198820701 : Int), 999999999999⟩, ⟨(4230099410351 : Int), 499999999999⟩⟩, ⟨⟨(384224881549 : Int), 62499999999⟩, ⟨(1026435413037 : Int), 99999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certmain p)) (certmain p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certmain p) = true := checkNLI6_of_packed755K (certmain p) (by intro i; fin_cases i <;> norm_num [certmain, p, Pmain.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certmain p).lo i) ((certmain p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certmain p).lo i).toQ : ℝ) ≤ (((certmain p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certmain p).cq i) ((certmain p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certmain p).cq i).toQ : ℝ) ≤ (((certmain p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certmain p).cq i) ((certmain p).lo i)) ((certmain p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certmain p).cq i).toQ : ℝ) - (((certmain p).lo i).toQ : ℝ) ≤ (((certmain p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certmain p).hi i) ((certmain p).cq i)) ((certmain p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certmain p).hi i).toQ : ℝ) - (((certmain p).cq i).toQ : ℝ) ≤ (((certmain p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certmain p) := mkCtx (certmain p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certmain p).nodes.map nodeShape = templateShapesmain := shapemain p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨61, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2321
namespace L2322
def p : Pmain where
  lo := CT755Cell13.leafLo ⟨62, by decide⟩
  hi := CT755Cell13.leafHi ⟨62, by decide⟩
  cq := ![⟨(140995383 : Int), 24999999⟩, ⟨(115869607 : Int), 24999999⟩, ⟨(5469 : Int), 999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(5289869 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(110322767944301 : Int), 999999999999⟩, ⟨(55161383972151 : Int), 499999999999⟩⟩, ⟨⟨(23441531591539 : Int), 249999999999⟩, ⟨(124700199679353 : Int), 999999999999⟩⟩), (⟨⟨(25002732783793 : Int), 249999999999⟩, ⟨(100010931135173 : Int), 999999999999⟩⟩, ⟨⟨(21172562065747 : Int), 249999999999⟩, ⟨(1415976614291 : Int), 12499999999⟩⟩), (⟨⟨(108639227739241 : Int), 999999999999⟩, ⟨(54319613869621 : Int), 499999999999⟩⟩, ⟨⟨(91438743494317 : Int), 999999999999⟩, ⟨(123466269870513 : Int), 999999999999⟩⟩),
    (⟨⟨(474965906987 : Int), 199999999999⟩, ⟨(296853691867 : Int), 124999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩), (⟨⟨(2152854913829 : Int), 999999999999⟩, ⟨(215285491383 : Int), 99999999999⟩⟩, ⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2152854913829 : Int), 999999999999⟩, ⟨(215285491383 : Int), 99999999999⟩⟩, ⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(12817220656507 : Int), 999999999999⟩, ⟨(3204305164127 : Int), 249999999999⟩⟩, ⟨⟨(1482391345523 : Int), 124999999999⟩, ⟨(1713564031819 : Int), 124999999999⟩⟩),
    (⟨⟨(474965906987 : Int), 199999999999⟩, ⟨(296853691867 : Int), 124999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩), (⟨⟨(2152854913829 : Int), 999999999999⟩, ⟨(215285491383 : Int), 99999999999⟩⟩, ⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(2505024289789 : Int), 249999999999⟩, ⟨(10020097159157 : Int), 999999999999⟩⟩, ⟨⟨(2069195193577 : Int), 249999999999⟩, ⟨(1150215606623 : Int), 99999999999⟩⟩),
    (⟨⟨(474965906987 : Int), 199999999999⟩, ⟨(296853691867 : Int), 124999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(8460198820701 : Int), 999999999999⟩, ⟨(4230099410351 : Int), 499999999999⟩⟩, ⟨⟨(384224881549 : Int), 62499999999⟩, ⟨(1026435413037 : Int), 99999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certmain p)) (certmain p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certmain p) = true := checkNLI6_of_packed755K (certmain p) (by intro i; fin_cases i <;> norm_num [certmain, p, Pmain.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certmain p).lo i) ((certmain p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certmain p).lo i).toQ : ℝ) ≤ (((certmain p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certmain p).cq i) ((certmain p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certmain p).cq i).toQ : ℝ) ≤ (((certmain p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certmain p).cq i) ((certmain p).lo i)) ((certmain p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certmain p).cq i).toQ : ℝ) - (((certmain p).lo i).toQ : ℝ) ≤ (((certmain p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certmain p).hi i) ((certmain p).cq i)) ((certmain p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certmain p).hi i).toQ : ℝ) - (((certmain p).cq i).toQ : ℝ) ≤ (((certmain p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certmain p) := mkCtx (certmain p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certmain p).nodes.map nodeShape = templateShapesmain := shapemain p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨62, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2322
namespace L2323
def p : Pmain where
  lo := CT755Cell13.leafLo ⟨63, by decide⟩
  hi := CT755Cell13.leafHi ⟨63, by decide⟩
  cq := ![⟨(152838461 : Int), 24999999⟩, ⟨(55289869 : Int), 12499999⟩, ⟨(5469 : Int), 999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(5289869 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(59120277234183 : Int), 499999999999⟩, ⟨(118240554468367 : Int), 999999999999⟩⟩, ⟨⟨(97398462347699 : Int), 999999999999⟩, ⟨(135923496770343 : Int), 999999999999⟩⟩), (⟨⟨(100574505967101 : Int), 999999999999⟩, ⟨(50287252983551 : Int), 499999999999⟩⟩, ⟨⟨(4903696927449 : Int), 62499999999⟩, ⟨(29659130287577 : Int), 249999999999⟩⟩), (⟨⟨(55917030507607 : Int), 499999999999⟩, ⟨(22366812203043 : Int), 199999999999⟩⟩, ⟨⟨(90824051975133 : Int), 999999999999⟩, ⟨(64739296391619 : Int), 499999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(25110002487 : Int), 1999999999⟩, ⟨(12555001243501 : Int), 999999999999⟩⟩, ⟨⟨(11205392383229 : Int), 999999999999⟩, ⟨(13772991468323 : Int), 999999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(5174869753619 : Int), 499999999999⟩, ⟨(10349739507239 : Int), 999999999999⟩⟩, ⟨⟨(2060373872281 : Int), 249999999999⟩, ⟨(6047974202949 : Int), 499999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2315547999839 : Int), 249999999999⟩, ⟨(9262191999357 : Int), 999999999999⟩⟩, ⟨⟨(57432797819 : Int), 7812499999⟩, ⟨(10841279764627 : Int), 999999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certmain p)) (certmain p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certmain p) = true := checkNLI6_of_packed755K (certmain p) (by intro i; fin_cases i <;> norm_num [certmain, p, Pmain.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certmain p).lo i) ((certmain p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certmain p).lo i).toQ : ℝ) ≤ (((certmain p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certmain p).cq i) ((certmain p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certmain p).cq i).toQ : ℝ) ≤ (((certmain p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certmain p).cq i) ((certmain p).lo i)) ((certmain p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certmain p).cq i).toQ : ℝ) - (((certmain p).lo i).toQ : ℝ) ≤ (((certmain p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certmain p).hi i) ((certmain p).cq i)) ((certmain p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certmain p).hi i).toQ : ℝ) - (((certmain p).cq i).toQ : ℝ) ≤ (((certmain p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certmain p) := mkCtx (certmain p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certmain p).nodes.map nodeShape = templateShapesmain := shapemain p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨63, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2323
namespace L2324
def p : Pmain where
  lo := CT755Cell13.leafLo ⟨64, by decide⟩
  hi := CT755Cell13.leafHi ⟨64, by decide⟩
  cq := ![⟨(140995383 : Int), 24999999⟩, ⟨(55289869 : Int), 12499999⟩, ⟨(30283 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(5289869 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(7108434930773 : Int), 62499999999⟩, ⟨(113734958892369 : Int), 999999999999⟩⟩, ⟨⟨(92931230676927 : Int), 999999999999⟩, ⟨(131282398337969 : Int), 999999999999⟩⟩), (⟨⟨(100723151884751 : Int), 999999999999⟩, ⟨(6295196992797 : Int), 62499999999⟩⟩, ⟨⟨(39077576448329 : Int), 499999999999⟩, ⟨(29772133286533 : Int), 249999999999⟩⟩), (⟨⟨(29465647449703 : Int), 249999999999⟩, ⟨(117862589798813 : Int), 999999999999⟩⟩, ⟨⟨(19142496394441 : Int), 199999999999⟩, ⟨(136463551701129 : Int), 999999999999⟩⟩),
    (⟨⟨(474965906987 : Int), 199999999999⟩, ⟨(296853691867 : Int), 124999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩), (⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(523367516483 : Int), 39999999999⟩, ⟨(3271046978019 : Int), 249999999999⟩⟩, ⟨⟨(11907622920933 : Int), 999999999999⟩, ⟨(14163349286447 : Int), 999999999999⟩⟩),
    (⟨⟨(474965906987 : Int), 199999999999⟩, ⟨(296853691867 : Int), 124999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩), (⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(9624346673299 : Int), 999999999999⟩, ⟨(96243466733 : Int), 9999999999⟩⟩, ⟨⟨(7143606649253 : Int), 999999999999⟩, ⟨(5792775280823 : Int), 499999999999⟩⟩),
    (⟨⟨(474965906987 : Int), 199999999999⟩, ⟨(296853691867 : Int), 124999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(1180730654657 : Int), 124999999999⟩, ⟨(9445845237257 : Int), 999999999999⟩⟩, ⟨⟨(3808599641389 : Int), 499999999999⟩, ⟨(2743472475473 : Int), 249999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certmain p)) (certmain p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certmain p) = true := checkNLI6_of_packed755K (certmain p) (by intro i; fin_cases i <;> norm_num [certmain, p, Pmain.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certmain p).lo i) ((certmain p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certmain p).lo i).toQ : ℝ) ≤ (((certmain p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certmain p).cq i) ((certmain p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certmain p).cq i).toQ : ℝ) ≤ (((certmain p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certmain p).cq i) ((certmain p).lo i)) ((certmain p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certmain p).cq i).toQ : ℝ) - (((certmain p).lo i).toQ : ℝ) ≤ (((certmain p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certmain p).hi i) ((certmain p).cq i)) ((certmain p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certmain p).hi i).toQ : ℝ) - (((certmain p).cq i).toQ : ℝ) ≤ (((certmain p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certmain p) := mkCtx (certmain p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certmain p).nodes.map nodeShape = templateShapesmain := shapemain p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨64, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2324
namespace L2325
def p : Pmain where
  lo := CT755Cell13.leafLo ⟨65, by decide⟩
  hi := CT755Cell13.leafHi ⟨65, by decide⟩
  cq := ![⟨(152838461 : Int), 24999999⟩, ⟨(55289869 : Int), 12499999⟩, ⟨(30283 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(5289869 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(31178685688627 : Int), 249999999999⟩, ⟨(124714742754509 : Int), 999999999999⟩⟩, ⟨⟨(104520921928953 : Int), 999999999999⟩, ⟨(28413314484423 : Int), 199999999999⟩⟩), (⟨⟨(53040700357611 : Int), 499999999999⟩, ⟨(106081400715223 : Int), 999999999999⟩⟩, ⟨⟨(84450432003857 : Int), 999999999999⟩, ⟨(123994563146007 : Int), 999999999999⟩⟩), (⟨⟨(24826523761067 : Int), 199999999999⟩, ⟨(15516577350667 : Int), 124999999999⟩⟩, ⟨⟨(103143970202563 : Int), 999999999999⟩, ⟨(142053284065503 : Int), 999999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(523367516483 : Int), 39999999999⟩, ⟨(3271046978019 : Int), 249999999999⟩⟩, ⟨⟨(11907622920933 : Int), 999999999999⟩, ⟨(14163349286447 : Int), 999999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(5174869753619 : Int), 499999999999⟩, ⟨(10349739507239 : Int), 999999999999⟩⟩, ⟨⟨(2060373872281 : Int), 249999999999⟩, ⟨(6047974202949 : Int), 499999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(10099784825537 : Int), 999999999999⟩, ⟨(5049892412769 : Int), 499999999999⟩⟩, ⟨⟨(2132371996611 : Int), 249999999999⟩, ⟨(11456838208399 : Int), 999999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certmain p)) (certmain p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certmain p) = true := checkNLI6_of_packed755K (certmain p) (by intro i; fin_cases i <;> norm_num [certmain, p, Pmain.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certmain p).lo i) ((certmain p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certmain p).lo i).toQ : ℝ) ≤ (((certmain p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certmain p).cq i) ((certmain p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certmain p).cq i).toQ : ℝ) ≤ (((certmain p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certmain p).cq i) ((certmain p).lo i)) ((certmain p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certmain p).cq i).toQ : ℝ) - (((certmain p).lo i).toQ : ℝ) ≤ (((certmain p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certmain p).hi i) ((certmain p).cq i)) ((certmain p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certmain p).hi i).toQ : ℝ) - (((certmain p).cq i).toQ : ℝ) ≤ (((certmain p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certmain p) := mkCtx (certmain p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certmain p).nodes.map nodeShape = templateShapesmain := shapemain p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨65, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2325
namespace L2326
def p : Pmain where
  lo := CT755Cell13.leafLo ⟨66, by decide⟩
  hi := CT755Cell13.leafHi ⟨66, by decide⟩
  cq := ![⟨(140995383 : Int), 24999999⟩, ⟨(55289869 : Int), 12499999⟩, ⟨(5469 : Int), 999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(5289869 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(109439856751607 : Int), 999999999999⟩, ⟨(13679982093951 : Int), 124999999999⟩⟩, ⟨⟨(88887807277007 : Int), 999999999999⟩, ⟨(25340183274089 : Int), 199999999999⟩⟩), (⟨⟨(12114928669677 : Int), 124999999999⟩, ⟨(96919429357417 : Int), 999999999999⟩⟩, ⟨⟨(37327248004657 : Int), 499999999999⟩, ⟨(114949805565429 : Int), 999999999999⟩⟩), (⟨⟨(53884894944761 : Int), 499999999999⟩, ⟨(107769789889523 : Int), 999999999999⟩⟩, ⟨⟨(8653092266907 : Int), 99999999999⟩, ⟨(125463359781663 : Int), 999999999999⟩⟩),
    (⟨⟨(474965906987 : Int), 199999999999⟩, ⟨(296853691867 : Int), 124999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩), (⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(1178909272649 : Int), 99999999999⟩, ⟨(11789092726491 : Int), 999999999999⟩⟩, ⟨⟨(1013414729731 : Int), 99999999999⟩, ⟨(3309687232051 : Int), 249999999999⟩⟩),
    (⟨⟨(474965906987 : Int), 199999999999⟩, ⟨(296853691867 : Int), 124999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩), (⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(5491219819291 : Int), 499999999999⟩, ⟨(10982439638583 : Int), 999999999999⟩⟩, ⟨⟨(2277560732967 : Int), 249999999999⟩, ⟨(6289503846739 : Int), 499999999999⟩⟩),
    (⟨⟨(474965906987 : Int), 199999999999⟩, ⟨(296853691867 : Int), 124999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(9989479393081 : Int), 999999999999⟩, ⟨(4994739696541 : Int), 499999999999⟩⟩, ⟨⟨(8274767868361 : Int), 999999999999⟩, ⟨(2862555827123 : Int), 249999999999⟩⟩)]
theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certmain p)) (certmain p) = true := by decide +kernel
theorem leafCheck : checkNLI6 preC (certmain p) = true := checkNLI6_of_packed755K (certmain p) (by intro i; fin_cases i <;> norm_num [certmain, p, Pmain.wq, QR.toQ]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked
theorem cq_lowB : ((List.finRange 6).all (fun i => QR.le ((certmain p).lo i) ((certmain p).cq i))) = true := by decide +kernel
theorem cq_low (i : Fin 6) : (((certmain p).lo i).toQ : ℝ) ≤ (((certmain p).cq i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_lowB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem cq_highB : ((List.finRange 6).all (fun i => QR.le ((certmain p).cq i) ((certmain p).hi i))) = true := by decide +kernel
theorem cq_high (i : Fin 6) : (((certmain p).cq i).toQ : ℝ) ≤ (((certmain p).hi i).toQ : ℝ) := by have h := (List.all_eq_true.mp cq_highB) i (List.mem_finRange i); exact_mod_cast (toQ_le _ _).mp h
theorem w_ge_loB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certmain p).cq i) ((certmain p).lo i)) ((certmain p).wq i))) = true := by decide +kernel
theorem w_ge_lo (i : Fin 6) : (((certmain p).cq i).toQ : ℝ) - (((certmain p).lo i).toQ : ℝ) ≤ (((certmain p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_loB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
theorem w_ge_hiB : ((List.finRange 6).all (fun i => QR.le (QR.sub ((certmain p).hi i) ((certmain p).cq i)) ((certmain p).wq i))) = true := by decide +kernel
theorem w_ge_hi (i : Fin 6) : (((certmain p).hi i).toQ : ℝ) - (((certmain p).cq i).toQ : ℝ) ≤ (((certmain p).wq i).toQ : ℝ) := by have h := (List.all_eq_true.mp w_ge_hiB) i (List.mem_finRange i); have hq := (toQ_le _ _).mp h; rw [toQ_sub] at hq; exact_mod_cast hq
noncomputable def ctxC : NLCtx (certmain p) := mkCtx (certmain p) cq_low cq_high w_ge_lo w_ge_hi
theorem leafShape : (certmain p).nodes.map nodeShape = templateShapesmain := shapemain p
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨66, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2326
end

end P2LmainB37
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
