/-
P2LmainB38 — lane `t11-222-srccompact-w1` (2026-12-07).

Branch `main` leaf batch 38: 25 leaves (global indices 2327–2363), cells [13, 14].
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Templates
import Kepler.Text.TaylorCert.PackedToNLI6LeafKitK
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT13
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT14

namespace Kepler.Text.TaylorSecond.NLI6.T11Pilot755
namespace P2LmainB38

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

namespace L2327
def p : Pmain where
  lo := CT755Cell13.leafLo ⟨67, by decide⟩
  hi := CT755Cell13.leafHi ⟨67, by decide⟩
  cq := ![⟨(152838461 : Int), 24999999⟩, ⟨(55289869 : Int), 12499999⟩, ⟨(5469 : Int), 999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(5289869 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(14958569889703 : Int), 124999999999⟩, ⟨(957348472941 : Int), 7999999999⟩⟩, ⟨⟨(99829205692919 : Int), 999999999999⟩, ⟨(68328723413543 : Int), 499999999999⟩⟩), (⟨⟨(3180911116739 : Int), 31249999999⟩, ⟨(101789155735649 : Int), 999999999999⟩⟩, ⟨⟨(80570821357631 : Int), 999999999999⟩, ⟨(119291270412001 : Int), 999999999999⟩⟩), (⟨⟨(113184693713049 : Int), 999999999999⟩, ⟨(2263693874261 : Int), 19999999999⟩⟩, ⟨⟨(93156474573843 : Int), 999999999999⟩, ⟨(65083448408191 : Int), 499999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(1178909272649 : Int), 99999999999⟩, ⟨(11789092726491 : Int), 999999999999⟩⟩, ⟨⟨(1013414729731 : Int), 99999999999⟩, ⟨(3309687232051 : Int), 249999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨67, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2327
namespace L2328
def p : Pmain where
  lo := CT755Cell13.leafLo ⟨68, by decide⟩
  hi := CT755Cell13.leafHi ⟨68, by decide⟩
  cq := ![⟨(73458461 : Int), 12499999⟩, ⟨(55289869 : Int), 12499999⟩, ⟨(30283 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 12499999⟩, ⟨(5289869 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(15149736073527 : Int), 124999999999⟩, ⟨(121197888588217 : Int), 999999999999⟩⟩, ⟨⟨(47037336025637 : Int), 499999999999⟩, ⟨(143275303087897 : Int), 999999999999⟩⟩), (⟨⟨(52573504312931 : Int), 499999999999⟩, ⟨(105147008625863 : Int), 999999999999⟩⟩, ⟨⟨(16032737685703 : Int), 199999999999⟩, ⟨(12524204527023 : Int), 99999999999⟩⟩), (⟨⟨(123039226973579 : Int), 999999999999⟩, ⟨(6151961348679 : Int), 49999999999⟩⟩, ⟨⟨(49274086325291 : Int), 499999999999⟩, ⟨(35851743695167 : Int), 249999999999⟩⟩),
    (⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(12417612612453 : Int), 999999999999⟩, ⟨(6208806306227 : Int), 499999999999⟩⟩, ⟨⟨(1098967187561 : Int), 99999999999⟩, ⟨(6848746565109 : Int), 499999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨68, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2328
namespace L2329
def p : Pmain where
  lo := CT755Cell13.leafLo ⟨69, by decide⟩
  hi := CT755Cell13.leafHi ⟨69, by decide⟩
  cq := ![⟨(140995383 : Int), 24999999⟩, ⟨(105289869 : Int), 24999999⟩, ⟨(5469 : Int), 999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(5289869 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(21063765333423 : Int), 199999999999⟩, ⟨(26329706666779 : Int), 249999999999⟩⟩, ⟨⟨(21979206578327 : Int), 249999999999⟩, ⟨(120227875935957 : Int), 999999999999⟩⟩), (⟨⟨(91011622958697 : Int), 999999999999⟩, ⟨(45505811479349 : Int), 499999999999⟩⟩, ⟨⟨(18836749643797 : Int), 249999999999⟩, ⟨(52175331414527 : Int), 499999999999⟩⟩), (⟨⟨(51855823637851 : Int), 499999999999⟩, ⟨(103711647275703 : Int), 999999999999⟩⟩, ⟨⟨(17137040607057 : Int), 199999999999⟩, ⟨(119038890880591 : Int), 999999999999⟩⟩),
    (⟨⟨(474965906987 : Int), 199999999999⟩, ⟨(296853691867 : Int), 124999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩), (⟨⟨(410443407061 : Int), 199999999999⟩, ⟨(1026108517653 : Int), 499999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(410443407061 : Int), 199999999999⟩, ⟨(1026108517653 : Int), 499999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(5734803777391 : Int), 499999999999⟩, ⟨(11469607554783 : Int), 999999999999⟩⟩, ⟨⟨(5068274906923 : Int), 499999999999⟩, ⟨(2532620404189 : Int), 199999999999⟩⟩),
    (⟨⟨(474965906987 : Int), 199999999999⟩, ⟨(296853691867 : Int), 124999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩), (⟨⟨(410443407061 : Int), 199999999999⟩, ⟨(1026108517653 : Int), 499999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩), (⟨⟨(2656039472671 : Int), 249999999999⟩, ⟨(2124831578137 : Int), 199999999999⟩⟩, ⟨⟨(455619876569 : Int), 49999999999⟩, ⟨(11946115393821 : Int), 999999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨69, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2329
namespace L2330
def p : Pmain where
  lo := CT755Cell13.leafLo ⟨70, by decide⟩
  hi := CT755Cell13.leafHi ⟨70, by decide⟩
  cq := ![⟨(140995383 : Int), 24999999⟩, ⟨(115869607 : Int), 24999999⟩, ⟨(5469 : Int), 999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(5289869 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(111320927213941 : Int), 999999999999⟩, ⟨(55660463606971 : Int), 499999999999⟩⟩, ⟨⟨(95105481582009 : Int), 999999999999⟩, ⟨(125457742067189 : Int), 999999999999⟩⟩), (⟨⟨(25228948187553 : Int), 249999999999⟩, ⟨(100915792750213 : Int), 999999999999⟩⟩, ⟨⟨(85892221857683 : Int), 999999999999⟩, ⟨(56987982674329 : Int), 499999999999⟩⟩), (⟨⟨(109622154964827 : Int), 999999999999⟩, ⟨(27405538741207 : Int), 249999999999⟩⟩, ⟨⟨(92785110807361 : Int), 999999999999⟩, ⟨(62098625046637 : Int), 499999999999⟩⟩),
    (⟨⟨(474965906987 : Int), 199999999999⟩, ⟨(296853691867 : Int), 124999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩), (⟨⟨(2152854913829 : Int), 999999999999⟩, ⟨(215285491383 : Int), 99999999999⟩⟩, ⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2152854913829 : Int), 999999999999⟩, ⟨(215285491383 : Int), 99999999999⟩⟩, ⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(12085335677059 : Int), 999999999999⟩, ⟨(604266783853 : Int), 49999999999⟩⟩, ⟨⟨(5447834220901 : Int), 499999999999⟩, ⟨(13167956791421 : Int), 999999999999⟩⟩),
    (⟨⟨(474965906987 : Int), 199999999999⟩, ⟨(296853691867 : Int), 124999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩), (⟨⟨(2152854913829 : Int), 999999999999⟩, ⟨(215285491383 : Int), 99999999999⟩⟩, ⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(5656789089323 : Int), 499999999999⟩, ⟨(11313578178647 : Int), 999999999999⟩⟩, ⟨⟨(9980457430207 : Int), 999999999999⟩, ⟨(12505381717187 : Int), 999999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨70, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2330
namespace L2331
def p : Pmain where
  lo := CT755Cell13.leafLo ⟨71, by decide⟩
  hi := CT755Cell13.leafHi ⟨71, by decide⟩
  cq := ![⟨(152838461 : Int), 24999999⟩, ⟨(55289869 : Int), 12499999⟩, ⟨(5469 : Int), 999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(5289869 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(29736037980703 : Int), 249999999999⟩, ⟨(118944151922813 : Int), 999999999999⟩⟩, ⟨⟨(98301631824237 : Int), 999999999999⟩, ⟨(136499859831307 : Int), 999999999999⟩⟩), (⟨⟨(20234596109769 : Int), 199999999999⟩, ⟨(50586490274423 : Int), 499999999999⟩⟩, ⟨⟨(39606241917649 : Int), 499999999999⟩, ⟨(119152534135523 : Int), 999999999999⟩⟩), (⟨⟨(112499536249193 : Int), 999999999999⟩, ⟨(56249768124597 : Int), 499999999999⟩⟩, ⟨⟨(91715804631419 : Int), 999999999999⟩, ⟨(65000966326237 : Int), 499999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(1178909272649 : Int), 99999999999⟩, ⟨(11789092726491 : Int), 999999999999⟩⟩, ⟨⟨(1013414729731 : Int), 99999999999⟩, ⟨(3309687232051 : Int), 249999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨71, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2331
namespace L2332
def p : Pmain where
  lo := CT755Cell13.leafLo ⟨72, by decide⟩
  hi := CT755Cell13.leafHi ⟨72, by decide⟩
  cq := ![⟨(140995383 : Int), 24999999⟩, ⟨(55289869 : Int), 12499999⟩, ⟨(30283 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(5289869 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(115326445442561 : Int), 999999999999⟩, ⟨(57663222721281 : Int), 499999999999⟩⟩, ⟨⟨(47692990937101 : Int), 499999999999⟩, ⟨(132294718332693 : Int), 999999999999⟩⟩), (⟨⟨(51066282494691 : Int), 499999999999⟩, ⟨(102132564989383 : Int), 999999999999⟩⟩, ⟨⟨(80330829309771 : Int), 999999999999⟩, ⟨(120037825392771 : Int), 999999999999⟩⟩), (⟨⟨(119511834044051 : Int), 999999999999⟩, ⟨(29877958511013 : Int), 249999999999⟩⟩, ⟨⟨(9827099905651 : Int), 99999999999⟩, ⟨(68754941090771 : Int), 499999999999⟩⟩),
    (⟨⟨(474965906987 : Int), 199999999999⟩, ⟨(296853691867 : Int), 124999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩), (⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(12417612612453 : Int), 999999999999⟩, ⟨(6208806306227 : Int), 499999999999⟩⟩, ⟨⟨(1098967187561 : Int), 99999999999⟩, ⟨(6848746565109 : Int), 499999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨72, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2332
namespace L2333
def p : Pmain where
  lo := CT755Cell13.leafLo ⟨73, by decide⟩
  hi := CT755Cell13.leafHi ⟨73, by decide⟩
  cq := ![⟨(152838461 : Int), 24999999⟩, ⟨(55289869 : Int), 12499999⟩, ⟨(30283 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(5289869 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(31501373552371 : Int), 249999999999⟩, ⟨(25201098841897 : Int), 199999999999⟩⟩, ⟨⟨(53319562474879 : Int), 499999999999⟩, ⟨(142768575575659 : Int), 999999999999⟩⟩), (⟨⟨(53589651986323 : Int), 499999999999⟩, ⟨(107179303972647 : Int), 999999999999⟩⟩, ⟨⟨(43128440793649 : Int), 499999999999⟩, ⟨(124637702076687 : Int), 999999999999⟩⟩), (⟨⟨(125417345492767 : Int), 999999999999⟩, ⟨(3919292046649 : Int), 31249999999⟩⟩, ⟨⟨(26317182865353 : Int), 249999999999⟩, ⟨(71374917298393 : Int), 499999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(12417612612453 : Int), 999999999999⟩, ⟨(6208806306227 : Int), 499999999999⟩⟩, ⟨⟨(1098967187561 : Int), 99999999999⟩, ⟨(6848746565109 : Int), 499999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨73, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2333
namespace L2334
def p : Pmain where
  lo := CT755Cell13.leafLo ⟨74, by decide⟩
  hi := CT755Cell13.leafHi ⟨74, by decide⟩
  cq := ![⟨(140995383 : Int), 24999999⟩, ⟨(105289869 : Int), 24999999⟩, ⟨(5469 : Int), 999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(5289869 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(1638225694553 : Int), 15624999999⟩, ⟨(104846444451393 : Int), 999999999999⟩⟩, ⟨⟨(86983561572667 : Int), 999999999999⟩, ⟨(60040431886213 : Int), 499999999999⟩⟩), (⟨⟨(45301706128623 : Int), 499999999999⟩, ⟨(90603412257247 : Int), 999999999999⟩⟩, ⟨⟨(74549189721681 : Int), 999999999999⟩, ⟨(52106561336251 : Int), 499999999999⟩⟩), (⟨⟨(103246473675817 : Int), 999999999999⟩, ⟨(51623236837909 : Int), 499999999999⟩⟩, ⟨⟨(42364160187373 : Int), 499999999999⟩, ⟨(118915013263493 : Int), 999999999999⟩⟩),
    (⟨⟨(474965906987 : Int), 199999999999⟩, ⟨(296853691867 : Int), 124999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩), (⟨⟨(410443407061 : Int), 199999999999⟩, ⟨(1026108517653 : Int), 499999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(410443407061 : Int), 199999999999⟩, ⟨(1026108517653 : Int), 499999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(5734803777391 : Int), 499999999999⟩, ⟨(11469607554783 : Int), 999999999999⟩⟩, ⟨⟨(5068274906923 : Int), 499999999999⟩, ⟨(2532620404189 : Int), 199999999999⟩⟩),
    (⟨⟨(474965906987 : Int), 199999999999⟩, ⟨(296853691867 : Int), 124999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩), (⟨⟨(410443407061 : Int), 199999999999⟩, ⟨(1026108517653 : Int), 499999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩), (⟨⟨(9192147298487 : Int), 999999999999⟩, ⟨(1149018412311 : Int), 124999999999⟩⟩, ⟨⟨(1786588551743 : Int), 249999999999⟩, ⟨(10859132813567 : Int), 999999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨74, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2334
namespace L2335
def p : Pmain where
  lo := CT755Cell13.leafLo ⟨75, by decide⟩
  hi := CT755Cell13.leafHi ⟨75, by decide⟩
  cq := ![⟨(140995383 : Int), 24999999⟩, ⟨(115869607 : Int), 24999999⟩, ⟨(5469 : Int), 999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(5289869 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(111347491649173 : Int), 999999999999⟩, ⟨(55673745824587 : Int), 499999999999⟩⟩, ⟨⟨(94798218884123 : Int), 999999999999⟩, ⟨(15717141065531 : Int), 124999999999⟩⟩), (⟨⟨(100939874215463 : Int), 999999999999⟩, ⟨(12617484276933 : Int), 124999999999⟩⟩, ⟨⟨(17124915794139 : Int), 199999999999⟩, ⟨(114219735113327 : Int), 999999999999⟩⟩), (⟨⟨(54824157011611 : Int), 499999999999⟩, ⟨(109648314023223 : Int), 999999999999⟩⟩, ⟨⟨(46217112436533 : Int), 499999999999⟩, ⟨(62252348566913 : Int), 499999999999⟩⟩),
    (⟨⟨(474965906987 : Int), 199999999999⟩, ⟨(296853691867 : Int), 124999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩), (⟨⟨(2152854913829 : Int), 999999999999⟩, ⟨(215285491383 : Int), 99999999999⟩⟩, ⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2152854913829 : Int), 999999999999⟩, ⟨(215285491383 : Int), 99999999999⟩⟩, ⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(12085335677059 : Int), 999999999999⟩, ⟨(604266783853 : Int), 49999999999⟩⟩, ⟨⟨(5447834220901 : Int), 499999999999⟩, ⟨(13167956791421 : Int), 999999999999⟩⟩),
    (⟨⟨(474965906987 : Int), 199999999999⟩, ⟨(296853691867 : Int), 124999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩), (⟨⟨(2152854913829 : Int), 999999999999⟩, ⟨(215285491383 : Int), 99999999999⟩⟩, ⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(2505024289789 : Int), 249999999999⟩, ⟨(10020097159157 : Int), 999999999999⟩⟩, ⟨⟨(2069195193577 : Int), 249999999999⟩, ⟨(1150215606623 : Int), 99999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨75, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2335
namespace L2336
def p : Pmain where
  lo := CT755Cell13.leafLo ⟨76, by decide⟩
  hi := CT755Cell13.leafHi ⟨76, by decide⟩
  cq := ![⟨(152838461 : Int), 24999999⟩, ⟨(55289869 : Int), 12499999⟩, ⟨(5469 : Int), 999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(5289869 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(29718918772471 : Int), 249999999999⟩, ⟨(23775135017977 : Int), 199999999999⟩⟩, ⟨⟨(97637797325779 : Int), 999999999999⟩, ⟨(136856540908799 : Int), 999999999999⟩⟩), (⟨⟨(101114734681571 : Int), 999999999999⟩, ⟨(25278683670393 : Int), 249999999999⟩⟩, ⟨⟨(78628224040981 : Int), 999999999999⟩, ⟨(23888056868327 : Int), 199999999999⟩⟩), (⟨⟨(28108692404651 : Int), 249999999999⟩, ⟨(22486953923721 : Int), 199999999999⟩⟩, ⟨⟨(2275656005953 : Int), 24999999999⟩, ⟨(130373994440953 : Int), 999999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(1178909272649 : Int), 99999999999⟩, ⟨(11789092726491 : Int), 999999999999⟩⟩, ⟨⟨(1013414729731 : Int), 99999999999⟩, ⟨(3309687232051 : Int), 249999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨76, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2336
namespace L2337
def p : Pmain where
  lo := CT755Cell13.leafLo ⟨77, by decide⟩
  hi := CT755Cell13.leafHi ⟨77, by decide⟩
  cq := ![⟨(140995383 : Int), 24999999⟩, ⟨(55289869 : Int), 12499999⟩, ⟨(30283 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(5289869 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(114693825450531 : Int), 999999999999⟩, ⟨(28673456362633 : Int), 249999999999⟩⟩, ⟨⟨(47018302532667 : Int), 499999999999⟩, ⟨(132160750984323 : Int), 999999999999⟩⟩), (⟨⟨(101572319659687 : Int), 999999999999⟩, ⟨(12696539957461 : Int), 124999999999⟩⟩, ⟨⟨(79120004311261 : Int), 999999999999⟩, ⟨(59945594416699 : Int), 499999999999⟩⟩), (⟨⟨(29714063804967 : Int), 249999999999⟩, ⟨(118856255219869 : Int), 999999999999⟩⟩, ⟨⟨(48419933349039 : Int), 499999999999⟩, ⟨(68694357533351 : Int), 499999999999⟩⟩),
    (⟨⟨(474965906987 : Int), 199999999999⟩, ⟨(296853691867 : Int), 124999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩), (⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(12417612612453 : Int), 999999999999⟩, ⟨(6208806306227 : Int), 499999999999⟩⟩, ⟨⟨(1098967187561 : Int), 99999999999⟩, ⟨(6848746565109 : Int), 499999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨77, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2337
namespace L2338
def p : Pmain where
  lo := CT755Cell13.leafLo ⟨78, by decide⟩
  hi := CT755Cell13.leafHi ⟨78, by decide⟩
  cq := ![⟨(152838461 : Int), 24999999⟩, ⟨(55289869 : Int), 12499999⟩, ⟨(30283 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(5289869 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(125555951956219 : Int), 999999999999⟩, ⟨(6277797597811 : Int), 49999999999⟩⟩, ⟨⟨(105528762833341 : Int), 999999999999⟩, ⟨(142801520853699 : Int), 999999999999⟩⟩), (⟨⟨(3337403962203 : Int), 31249999999⟩, ⟨(106796926790497 : Int), 999999999999⟩⟩, ⟨⟨(85306676656901 : Int), 999999999999⟩, ⟨(2492704399767 : Int), 19999999999⟩⟩), (⟨⟨(24993980308489 : Int), 199999999999⟩, ⟨(62484950771223 : Int), 499999999999⟩⟩, ⟨⟨(52065651147049 : Int), 499999999999⟩, ⟨(14279924532571 : Int), 99999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(12417612612453 : Int), 999999999999⟩, ⟨(6208806306227 : Int), 499999999999⟩⟩, ⟨⟨(1098967187561 : Int), 99999999999⟩, ⟨(6848746565109 : Int), 499999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨78, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2338
namespace L2339
def p : Pmain where
  lo := CT755Cell13.leafLo ⟨79, by decide⟩
  hi := CT755Cell13.leafHi ⟨79, by decide⟩
  cq := ![⟨(140995383 : Int), 24999999⟩, ⟨(105289869 : Int), 24999999⟩, ⟨(5469 : Int), 999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(5289869 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(51891195076621 : Int), 499999999999⟩, ⟨(103782390153243 : Int), 999999999999⟩⟩, ⟨⟨(42488900725937 : Int), 499999999999⟩, ⟨(119667632517091 : Int), 999999999999⟩⟩), (⟨⟨(11210488263691 : Int), 124999999999⟩, ⟨(89683906109529 : Int), 999999999999⟩⟩, ⟨⟨(18198946374369 : Int), 249999999999⟩, ⟨(2596533704279 : Int), 24999999999⟩⟩), (⟨⟨(4087946279547 : Int), 39999999999⟩, ⟨(25549664247169 : Int), 249999999999⟩⟩, ⟨⟨(82741487109451 : Int), 999999999999⟩, ⟨(474012274803 : Int), 3999999999⟩⟩),
    (⟨⟨(474965906987 : Int), 199999999999⟩, ⟨(296853691867 : Int), 124999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩), (⟨⟨(410443407061 : Int), 199999999999⟩, ⟨(1026108517653 : Int), 499999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(410443407061 : Int), 199999999999⟩, ⟨(1026108517653 : Int), 499999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(5734803777391 : Int), 499999999999⟩, ⟨(11469607554783 : Int), 999999999999⟩⟩, ⟨⟨(5068274906923 : Int), 499999999999⟩, ⟨(2532620404189 : Int), 199999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨79, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2339
namespace L2340
def p : Pmain where
  lo := CT755Cell13.leafLo ⟨80, by decide⟩
  hi := CT755Cell13.leafHi ⟨80, by decide⟩
  cq := ![⟨(140995383 : Int), 24999999⟩, ⟨(115869607 : Int), 24999999⟩, ⟨(5469 : Int), 999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(5289869 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(4412363554651 : Int), 39999999999⟩, ⟨(27577272216569 : Int), 249999999999⟩⟩, ⟨⟨(46460066022001 : Int), 499999999999⟩, ⟨(125307778026509 : Int), 999999999999⟩⟩), (⟨⟨(49999265318281 : Int), 499999999999⟩, ⟨(99998530636563 : Int), 999999999999⟩⟩, ⟨⟨(5244161366011 : Int), 62499999999⟩, ⟨(28459508275087 : Int), 249999999999⟩⟩), (⟨⟨(108625757405777 : Int), 999999999999⟩, ⟨(54312878702889 : Int), 499999999999⟩⟩, ⟨⟨(90577405236319 : Int), 999999999999⟩, ⟨(992607684987 : Int), 7999999999⟩⟩),
    (⟨⟨(474965906987 : Int), 199999999999⟩, ⟨(296853691867 : Int), 124999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩), (⟨⟨(2152854913829 : Int), 999999999999⟩, ⟨(215285491383 : Int), 99999999999⟩⟩, ⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2152854913829 : Int), 999999999999⟩, ⟨(215285491383 : Int), 99999999999⟩⟩, ⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(12085335677059 : Int), 999999999999⟩, ⟨(604266783853 : Int), 49999999999⟩⟩, ⟨⟨(5447834220901 : Int), 499999999999⟩, ⟨(13167956791421 : Int), 999999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨80, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2340
namespace L2341
def p : Pmain where
  lo := CT755Cell13.leafLo ⟨81, by decide⟩
  hi := CT755Cell13.leafHi ⟨81, by decide⟩
  cq := ![⟨(152838461 : Int), 24999999⟩, ⟨(55289869 : Int), 12499999⟩, ⟨(5469 : Int), 999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(5289869 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(23625761522509 : Int), 199999999999⟩, ⟨(59064403806273 : Int), 499999999999⟩⟩, ⟨⟨(96004324570867 : Int), 999999999999⟩, ⟨(6835934471529 : Int), 49999999999⟩⟩), (⟨⟨(50239727475623 : Int), 499999999999⟩, ⟨(100479454951247 : Int), 999999999999⟩⟩, ⟨⟨(77174843865313 : Int), 999999999999⟩, ⟨(2982897627409 : Int), 24999999999⟩⟩), (⟨⟨(111728368812159 : Int), 999999999999⟩, ⟨(174575576269 : Int), 1562499999⟩⟩, ⟨⟨(89465332289471 : Int), 999999999999⟩, ⟨(130239821533917 : Int), 999999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(1178909272649 : Int), 99999999999⟩, ⟨(11789092726491 : Int), 999999999999⟩⟩, ⟨⟨(1013414729731 : Int), 99999999999⟩, ⟨(3309687232051 : Int), 249999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨81, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2341
namespace L2342
def p : Pmain where
  lo := CT755Cell13.leafLo ⟨82, by decide⟩
  hi := CT755Cell13.leafHi ⟨82, by decide⟩
  cq := ![⟨(140995383 : Int), 24999999⟩, ⟨(55289869 : Int), 12499999⟩, ⟨(30283 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(5289869 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(114096574133521 : Int), 999999999999⟩, ⟨(57048287066761 : Int), 499999999999⟩⟩, ⟨⟨(11589512962433 : Int), 124999999999⟩, ⟨(132059761368869 : Int), 999999999999⟩⟩), (⟨⟨(25260849166121 : Int), 249999999999⟩, ⟨(20208679332897 : Int), 199999999999⟩⟩, ⟨⟨(38947233661083 : Int), 499999999999⟩, ⟨(59899891443117 : Int), 499999999999⟩⟩), (⟨⟨(118237328658773 : Int), 999999999999⟩, ⟨(59118664329387 : Int), 499999999999⟩⟩, ⟨⟨(11933254308927 : Int), 124999999999⟩, ⟨(27456414943709 : Int), 199999999999⟩⟩),
    (⟨⟨(474965906987 : Int), 199999999999⟩, ⟨(296853691867 : Int), 124999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩), (⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(12417612612453 : Int), 999999999999⟩, ⟨(6208806306227 : Int), 499999999999⟩⟩, ⟨⟨(1098967187561 : Int), 99999999999⟩, ⟨(6848746565109 : Int), 499999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨82, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2342
namespace L2343
def p : Pmain where
  lo := CT755Cell13.leafLo ⟨83, by decide⟩
  hi := CT755Cell13.leafHi ⟨83, by decide⟩
  cq := ![⟨(152838461 : Int), 24999999⟩, ⟨(55289869 : Int), 12499999⟩, ⟨(30283 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(5289869 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(62608372199403 : Int), 499999999999⟩, ⟨(125216744398807 : Int), 999999999999⟩⟩, ⟨⟨(26134135564423 : Int), 249999999999⟩, ⟨(142935571109777 : Int), 999999999999⟩⟩), (⟨⟨(106508399451797 : Int), 999999999999⟩, ⟨(53254199725899 : Int), 499999999999⟩⟩, ⟨⟨(84399889673407 : Int), 999999999999⟩, ⟨(124758714848639 : Int), 999999999999⟩⟩), (⟨⟨(62316138642479 : Int), 499999999999⟩, ⟨(124632277284959 : Int), 999999999999⟩⟩, ⟨⟨(51568250759521 : Int), 499999999999⟩, ⟨(35732750328727 : Int), 249999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(12417612612453 : Int), 999999999999⟩, ⟨(6208806306227 : Int), 499999999999⟩⟩, ⟨⟨(1098967187561 : Int), 99999999999⟩, ⟨(6848746565109 : Int), 499999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨83, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2343
namespace L2347
def p : Pmain where
  lo := CT755Cell14.leafLo ⟨3, by decide⟩
  hi := CT755Cell14.leafHi ⟨3, by decide⟩
  cq := ![⟨(132257771 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(11847613 : Int), 1279999⟩]
  wq := ![⟨(4608253 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(23556274832471 : Int), 249999999999⟩, ⟨(18845019865977 : Int), 199999999999⟩⟩, ⟨⟨(80381545448307 : Int), 999999999999⟩, ⟨(26570126362603 : Int), 249999999999⟩⟩), (⟨⟨(8488811982811 : Int), 99999999999⟩, ⟨(84888119828111 : Int), 999999999999⟩⟩, ⟨⟨(70377680643933 : Int), 999999999999⟩, ⟨(48628612572959 : Int), 499999999999⟩⟩), (⟨⟨(90510342258839 : Int), 999999999999⟩, ⟨(2262758556471 : Int), 24999999999⟩⟩, ⟨⟨(18909561807861 : Int), 249999999999⟩, ⟨(103262285793893 : Int), 999999999999⟩⟩),
    (⟨⟨(57501689323 : Int), 24999999999⟩, ⟨(2300067572921 : Int), 999999999999⟩⟩, ⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(185752012427 : Int), 15624999999⟩, ⟨(11888128795329 : Int), 999999999999⟩⟩, ⟨⟨(2164634201121 : Int), 199999999999⟩, ⟨(12865231513349 : Int), 999999999999⟩⟩),
    (⟨⟨(57501689323 : Int), 24999999999⟩, ⟨(2300067572921 : Int), 999999999999⟩⟩, ⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(12359773627293 : Int), 999999999999⟩, ⟨(6179886813647 : Int), 499999999999⟩⟩, ⟨⟨(1154298331823 : Int), 99999999999⟩, ⟨(3281458749083 : Int), 249999999999⟩⟩),
    (⟨⟨(57501689323 : Int), 24999999999⟩, ⟨(2300067572921 : Int), 999999999999⟩⟩, ⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(8261507826209 : Int), 999999999999⟩, ⟨(826150782621 : Int), 99999999999⟩⟩, ⟨⟨(5919661406213 : Int), 999999999999⟩, ⟨(10072866124437 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨3, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2347
namespace L2349
def p : Pmain where
  lo := CT755Cell14.leafLo ⟨5, by decide⟩
  hi := CT755Cell14.leafHi ⟨5, by decide⟩
  cq := ![⟨(132257771 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(12348983 : Int), 1279999⟩]
  wq := ![⟨(4608253 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(23568399730457 : Int), 249999999999⟩, ⟨(94273598921829 : Int), 999999999999⟩⟩, ⟨⟨(80137499144237 : Int), 999999999999⟩, ⟨(53275238474959 : Int), 499999999999⟩⟩), (⟨⟨(84931813485127 : Int), 999999999999⟩, ⟨(10616476685641 : Int), 124999999999⟩⟩, ⟨⟨(35071448612527 : Int), 499999999999⟩, ⟨(19500563943251 : Int), 199999999999⟩⟩), (⟨⟨(90556929789099 : Int), 999999999999⟩, ⟨(905569297891 : Int), 9999999999⟩⟩, ⟨⟨(301604029281 : Int), 3999999999⟩, ⟨(25879290901157 : Int), 249999999999⟩⟩),
    (⟨⟨(57501689323 : Int), 24999999999⟩, ⟨(2300067572921 : Int), 999999999999⟩⟩, ⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(185752012427 : Int), 15624999999⟩, ⟨(11888128795329 : Int), 999999999999⟩⟩, ⟨⟨(2164634201121 : Int), 199999999999⟩, ⟨(12865231513349 : Int), 999999999999⟩⟩),
    (⟨⟨(57501689323 : Int), 24999999999⟩, ⟨(2300067572921 : Int), 999999999999⟩⟩, ⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(6005852434349 : Int), 499999999999⟩, ⟨(12011704868699 : Int), 999999999999⟩⟩, ⟨⟨(5557498909573 : Int), 499999999999⟩, ⟨(6422984726469 : Int), 499999999999⟩⟩),
    (⟨⟨(57501689323 : Int), 24999999999⟩, ⟨(2300067572921 : Int), 999999999999⟩⟩, ⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(8261507826209 : Int), 999999999999⟩, ⟨(826150782621 : Int), 99999999999⟩⟩, ⟨⟨(5919661406213 : Int), 999999999999⟩, ⟨(10072866124437 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨5, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2349
namespace L2351
def p : Pmain where
  lo := CT755Cell14.leafLo ⟨7, by decide⟩
  hi := CT755Cell14.leafHi ⟨7, by decide⟩
  cq := ![⟨(132257771 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(11847613 : Int), 1279999⟩]
  wq := ![⟨(4608253 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(1176626027321 : Int), 12499999999⟩, ⟨(94130082185681 : Int), 999999999999⟩⟩, ⟨⟨(7981859104413 : Int), 99999999999⟩, ⟨(10653608434843 : Int), 99999999999⟩⟩), (⟨⟨(10600314768617 : Int), 124999999999⟩, ⟨(84802518148937 : Int), 999999999999⟩⟩, ⟨⟨(69848586765861 : Int), 999999999999⟩, ⟨(97489020384931 : Int), 999999999999⟩⟩), (⟨⟨(22604767774377 : Int), 249999999999⟩, ⟨(90419071097509 : Int), 999999999999⟩⟩, ⟨⟨(9384883482559 : Int), 124999999999⟩, ⟨(12938768298627 : Int), 124999999999⟩⟩),
    (⟨⟨(57501689323 : Int), 24999999999⟩, ⟨(2300067572921 : Int), 999999999999⟩⟩, ⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2875011300471 : Int), 249999999999⟩, ⟨(2300009040377 : Int), 199999999999⟩⟩, ⟨⟨(10326255568153 : Int), 999999999999⟩, ⟨(12564653804701 : Int), 999999999999⟩⟩),
    (⟨⟨(57501689323 : Int), 24999999999⟩, ⟨(2300067572921 : Int), 999999999999⟩⟩, ⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(12359773627293 : Int), 999999999999⟩, ⟨(6179886813647 : Int), 499999999999⟩⟩, ⟨⟨(1154298331823 : Int), 99999999999⟩, ⟨(3281458749083 : Int), 249999999999⟩⟩),
    (⟨⟨(57501689323 : Int), 24999999999⟩, ⟨(2300067572921 : Int), 999999999999⟩⟩, ⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(8261507826209 : Int), 999999999999⟩, ⟨(826150782621 : Int), 99999999999⟩⟩, ⟨⟨(5919661406213 : Int), 999999999999⟩, ⟨(10072866124437 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨7, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2351
namespace L2353
def p : Pmain where
  lo := CT755Cell14.leafLo ⟨9, by decide⟩
  hi := CT755Cell14.leafHi ⟨9, by decide⟩
  cq := ![⟨(132257771 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(12348983 : Int), 1279999⟩]
  wq := ![⟨(4608253 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(94138316283021 : Int), 999999999999⟩, ⟨(47069158141511 : Int), 499999999999⟩⟩, ⟨⟨(79462671954507 : Int), 999999999999⟩, ⟨(106816332791641 : Int), 999999999999⟩⟩), (⟨⟨(16961987262167 : Int), 199999999999⟩, ⟨(21202484077709 : Int), 249999999999⟩⟩, ⟨⟨(69510388753267 : Int), 999999999999⟩, ⟨(19548663841261 : Int), 199999999999⟩⟩), (⟨⟨(90426980571457 : Int), 999999999999⟩, ⟨(45213490285729 : Int), 499999999999⟩⟩, ⟨⟨(9341637276679 : Int), 124999999999⟩, ⟨(103773993186941 : Int), 999999999999⟩⟩),
    (⟨⟨(57501689323 : Int), 24999999999⟩, ⟨(2300067572921 : Int), 999999999999⟩⟩, ⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2875011300471 : Int), 249999999999⟩, ⟨(2300009040377 : Int), 199999999999⟩⟩, ⟨⟨(10326255568153 : Int), 999999999999⟩, ⟨(12564653804701 : Int), 999999999999⟩⟩),
    (⟨⟨(57501689323 : Int), 24999999999⟩, ⟨(2300067572921 : Int), 999999999999⟩⟩, ⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(6005852434349 : Int), 499999999999⟩, ⟨(12011704868699 : Int), 999999999999⟩⟩, ⟨⟨(5557498909573 : Int), 499999999999⟩, ⟨(6422984726469 : Int), 499999999999⟩⟩),
    (⟨⟨(57501689323 : Int), 24999999999⟩, ⟨(2300067572921 : Int), 999999999999⟩⟩, ⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(8261507826209 : Int), 999999999999⟩, ⟨(826150782621 : Int), 99999999999⟩⟩, ⟨⟨(5919661406213 : Int), 999999999999⟩, ⟨(10072866124437 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨9, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2353
namespace L2355
def p : Pmain where
  lo := CT755Cell14.leafLo ⟨11, by decide⟩
  hi := CT755Cell14.leafHi ⟨11, by decide⟩
  cq := ![⟨(63824759 : Int), 12499999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(4608253 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(96102609311723 : Int), 999999999999⟩, ⟨(24025652327931 : Int), 249999999999⟩⟩, ⟨⟨(75988419621267 : Int), 999999999999⟩, ⟨(112681778103231 : Int), 999999999999⟩⟩), (⟨⟨(93965362301419 : Int), 999999999999⟩, ⟨(4698268115071 : Int), 49999999999⟩⟩, ⟨⟨(75068922346949 : Int), 999999999999⟩, ⟨(109652339339121 : Int), 999999999999⟩⟩), (⟨⟨(93965362301419 : Int), 999999999999⟩, ⟨(4698268115071 : Int), 49999999999⟩⟩, ⟨⟨(75123680622261 : Int), 999999999999⟩, ⟨(109614831271313 : Int), 999999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(6318032266677 : Int), 499999999999⟩, ⟨(2527212906671 : Int), 199999999999⟩⟩, ⟨⟨(11724937886947 : Int), 999999999999⟩, ⟨(6742886721009 : Int), 499999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(12730366675531 : Int), 999999999999⟩, ⟨(3182591668883 : Int), 249999999999⟩⟩, ⟨⟨(11516878276551 : Int), 999999999999⟩, ⟨(6918923076427 : Int), 499999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(7843988648501 : Int), 999999999999⟩, ⟨(3921994324251 : Int), 499999999999⟩⟩, ⟨⟨(4456164579599 : Int), 999999999999⟩, ⟨(1015868658219 : Int), 99999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨11, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2355
namespace L2356
def p : Pmain where
  lo := CT755Cell14.leafLo ⟨12, by decide⟩
  hi := CT755Cell14.leafHi ⟨12, by decide⟩
  cq := ![⟨(63824759 : Int), 12499999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(4608253 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(24072712763509 : Int), 249999999999⟩, ⟨(96290851054037 : Int), 999999999999⟩⟩, ⟨⟨(1186825562219 : Int), 15624999999⟩, ⟨(56511978953631 : Int), 499999999999⟩⟩), (⟨⟨(94149417694331 : Int), 999999999999⟩, ⟨(23537354423583 : Int), 249999999999⟩⟩, ⟨⟨(3751586375407 : Int), 49999999999⟩, ⟨(54996512551951 : Int), 499999999999⟩⟩), (⟨⟨(94149417694331 : Int), 999999999999⟩, ⟨(23537354423583 : Int), 249999999999⟩⟩, ⟨⟨(37542736994159 : Int), 499999999999⟩, ⟨(54978171350803 : Int), 499999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(6150433679317 : Int), 499999999999⟩, ⟨(2460173471727 : Int), 199999999999⟩⟩, ⟨⟨(1412832319559 : Int), 124999999999⟩, ⟨(2644787969613 : Int), 199999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(12730366675531 : Int), 999999999999⟩, ⟨(3182591668883 : Int), 249999999999⟩⟩, ⟨⟨(11516878276551 : Int), 999999999999⟩, ⟨(6918923076427 : Int), 499999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(7843988648501 : Int), 999999999999⟩, ⟨(3921994324251 : Int), 499999999999⟩⟩, ⟨⟨(4456164579599 : Int), 999999999999⟩, ⟨(1015868658219 : Int), 99999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨12, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2356
namespace L2361
def p : Pmain where
  lo := CT755Cell14.leafLo ⟨17, by decide⟩
  hi := CT755Cell14.leafHi ⟨17, by decide⟩
  cq := ![⟨(132257771 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(4608253 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(18830780110911 : Int), 199999999999⟩, ⟨(23538475138639 : Int), 249999999999⟩⟩, ⟨⟨(19887630752413 : Int), 249999999999⟩, ⟨(26694601828091 : Int), 249999999999⟩⟩), (⟨⟨(84823976301441 : Int), 999999999999⟩, ⟨(42411988150721 : Int), 499999999999⟩⟩, ⟨⟨(69595960401271 : Int), 999999999999⟩, ⟨(24426696725867 : Int), 249999999999⟩⟩), (⟨⟨(45220975222123 : Int), 499999999999⟩, ⟨(90441950444247 : Int), 999999999999⟩⟩, ⟨⟨(7483223211599 : Int), 99999999999⟩, ⟨(103728635568283 : Int), 999999999999⟩⟩),
    (⟨⟨(57501689323 : Int), 24999999999⟩, ⟨(2300067572921 : Int), 999999999999⟩⟩, ⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(185752012427 : Int), 15624999999⟩, ⟨(11888128795329 : Int), 999999999999⟩⟩, ⟨⟨(2164634201121 : Int), 199999999999⟩, ⟨(12865231513349 : Int), 999999999999⟩⟩),
    (⟨⟨(57501689323 : Int), 24999999999⟩, ⟨(2300067572921 : Int), 999999999999⟩⟩, ⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(11600461277243 : Int), 999999999999⟩, ⟨(2900115319311 : Int), 249999999999⟩⟩, ⟨⟨(10612185798017 : Int), 999999999999⟩, ⟨(12510911888349 : Int), 999999999999⟩⟩),
    (⟨⟨(57501689323 : Int), 24999999999⟩, ⟨(2300067572921 : Int), 999999999999⟩⟩, ⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(8261507826209 : Int), 999999999999⟩, ⟨(826150782621 : Int), 99999999999⟩⟩, ⟨⟨(5919661406213 : Int), 999999999999⟩, ⟨(10072866124437 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨17, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2361
namespace L2363
def p : Pmain where
  lo := CT755Cell14.leafLo ⟨19, by decide⟩
  hi := CT755Cell14.leafHi ⟨19, by decide⟩
  cq := ![⟨(132257771 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(13351723 : Int), 1279999⟩]
  wq := ![⟨(4608253 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(93865360765389 : Int), 999999999999⟩, ⟨(9386536076539 : Int), 99999999999⟩⟩, ⟨⟨(9847219385063 : Int), 124999999999⟩, ⟨(26710809150639 : Int), 249999999999⟩⟩), (⟨⟨(21141007144139 : Int), 249999999999⟩, ⟨(84564028576557 : Int), 999999999999⟩⟩, ⟨⟨(13776585874729 : Int), 199999999999⟩, ⟨(12220175363857 : Int), 124999999999⟩⟩), (⟨⟨(90164786129659 : Int), 999999999999⟩, ⟨(4508239306483 : Int), 49999999999⟩⟩, ⟨⟨(74071780672329 : Int), 999999999999⟩, ⟨(51895926197643 : Int), 499999999999⟩⟩),
    (⟨⟨(57501689323 : Int), 24999999999⟩, ⟨(2300067572921 : Int), 999999999999⟩⟩, ⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(185752012427 : Int), 15624999999⟩, ⟨(11888128795329 : Int), 999999999999⟩⟩, ⟨⟨(2164634201121 : Int), 199999999999⟩, ⟨(12865231513349 : Int), 999999999999⟩⟩),
    (⟨⟨(57501689323 : Int), 24999999999⟩, ⟨(2300067572921 : Int), 999999999999⟩⟩, ⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2223807078811 : Int), 199999999999⟩, ⟨(1389879424257 : Int), 124999999999⟩⟩, ⟨⟨(5011646350277 : Int), 499999999999⟩, ⟨(1514510541951 : Int), 124999999999⟩⟩),
    (⟨⟨(57501689323 : Int), 24999999999⟩, ⟨(2300067572921 : Int), 999999999999⟩⟩, ⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(8261507826209 : Int), 999999999999⟩, ⟨(826150782621 : Int), 99999999999⟩⟩, ⟨⟨(5919661406213 : Int), 999999999999⟩, ⟨(10072866124437 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨19, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2363
end

end P2LmainB38
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
