/-
P2LmainB21 — lane `t11-222-srccompact-w1` (2026-12-07).

Branch `main` leaf batch 21: 25 leaves (global indices 1572–1619), cells [8].
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Templates
import Kepler.Text.TaylorCert.PackedToNLI6LeafKitK
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT8

namespace Kepler.Text.TaylorSecond.NLI6.T11Pilot755
namespace P2LmainB21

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

namespace L1572
def p : Pmain where
  lo := CT755Cell8.leafLo ⟨22, by decide⟩
  hi := CT755Cell8.leafHi ⟨22, by decide⟩
  cq := ![⟨(48254311 : Int), 9999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(15810391343 : Int), 1279999999⟩, ⟨(145098877 : Int), 12799999⟩]
  wq := ![⟨(8254311 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 1279999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(87642684205017 : Int), 999999999999⟩, ⟨(43821342102509 : Int), 499999999999⟩⟩, ⟨⟨(56567299157 : Int), 799999999⟩, ⟨(101797347608249 : Int), 999999999999⟩⟩), (⟨⟨(8267391737107 : Int), 99999999999⟩, ⟨(82673917371071 : Int), 999999999999⟩⟩, ⟨⟨(2582219408693 : Int), 39999999999⟩, ⟨(3046280800283 : Int), 31249999999⟩⟩), (⟨⟨(46652140688713 : Int), 499999999999⟩, ⟨(93304281377427 : Int), 999999999999⟩⟩, ⟨⟨(18474616596053 : Int), 249999999999⟩, ⟨(109317859989929 : Int), 999999999999⟩⟩),
    (⟨⟨(2196686390907 : Int), 999999999999⟩, ⟨(549171597727 : Int), 249999999999⟩⟩, ⟨⟨(2158783194301 : Int), 999999999999⟩, ⟨(2233946579487 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(10820489088409 : Int), 999999999999⟩, ⟨(1082048908841 : Int), 99999999999⟩⟩, ⟨⟨(4730049977589 : Int), 499999999999⟩, ⟨(2405597448143 : Int), 199999999999⟩⟩),
    (⟨⟨(2196686390907 : Int), 999999999999⟩, ⟨(549171597727 : Int), 249999999999⟩⟩, ⟨⟨(2158783194301 : Int), 999999999999⟩, ⟨(2233946579487 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(4387053946187 : Int), 499999999999⟩, ⟨(70192863139 : Int), 7999999999⟩⟩, ⟨⟨(852456199403 : Int), 124999999999⟩, ⟨(10366403330587 : Int), 999999999999⟩⟩),
    (⟨⟨(2196686390907 : Int), 999999999999⟩, ⟨(549171597727 : Int), 249999999999⟩⟩, ⟨⟨(2158783194301 : Int), 999999999999⟩, ⟨(2233946579487 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(8907470921771 : Int), 999999999999⟩, ⟨(2226867730443 : Int), 249999999999⟩⟩, ⟨⟨(1863179782389 : Int), 249999999999⟩, ⟨(10155936885407 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨22, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1572
namespace L1574
def p : Pmain where
  lo := CT755Cell8.leafLo ⟨24, by decide⟩
  hi := CT755Cell8.leafHi ⟨24, by decide⟩
  cq := ![⟨(257780177 : Int), 49999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(145098877 : Int), 12799999⟩]
  wq := ![⟨(8254311 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(11906871975267 : Int), 124999999999⟩, ⟨(95254975802137 : Int), 999999999999⟩⟩, ⟨⟨(78138585796903 : Int), 999999999999⟩, ⟨(109733232157771 : Int), 999999999999⟩⟩), (⟨⟨(86929827985733 : Int), 999999999999⟩, ⟨(43464913992867 : Int), 499999999999⟩⟩, ⟨⟨(2756701703961 : Int), 39999999999⟩, ⟨(50901773813321 : Int), 499999999999⟩⟩), (⟨⟨(98107424788731 : Int), 999999999999⟩, ⟨(24526856197183 : Int), 249999999999⟩⟩, ⟨⟨(78913021061221 : Int), 999999999999⟩, ⟨(57058892173667 : Int), 499999999999⟩⟩),
    (⟨⟨(283824426913 : Int), 124999999999⟩, ⟨(454119083061 : Int), 199999999999⟩⟩, ⟨⟨(1116973289743 : Int), 499999999999⟩, ⟨(576665509633 : Int), 249999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(10820489088409 : Int), 999999999999⟩, ⟨(1082048908841 : Int), 99999999999⟩⟩, ⟨⟨(4730049977589 : Int), 499999999999⟩, ⟨(2405597448143 : Int), 199999999999⟩⟩),
    (⟨⟨(283824426913 : Int), 124999999999⟩, ⟨(454119083061 : Int), 199999999999⟩⟩, ⟨⟨(1116973289743 : Int), 499999999999⟩, ⟨(576665509633 : Int), 249999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(4717419444681 : Int), 499999999999⟩, ⟨(9434838889363 : Int), 999999999999⟩⟩, ⟨⟨(3862515997919 : Int), 499999999999⟩, ⟨(2719791471783 : Int), 249999999999⟩⟩),
    (⟨⟨(283824426913 : Int), 124999999999⟩, ⟨(454119083061 : Int), 199999999999⟩⟩, ⟨⟨(1116973289743 : Int), 499999999999⟩, ⟨(576665509633 : Int), 249999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(4587535951551 : Int), 499999999999⟩, ⟨(9175071903103 : Int), 999999999999⟩⟩, ⟨⟨(7322068123539 : Int), 999999999999⟩, ⟨(10712198992199 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨24, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1574
namespace L1575
def p : Pmain where
  lo := CT755Cell8.leafLo ⟨25, by decide⟩
  hi := CT755Cell8.leafHi ⟨25, by decide⟩
  cq := ![⟨(48254311 : Int), 9999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15810391343 : Int), 1279999999⟩, ⟨(145098877 : Int), 12799999⟩]
  wq := ![⟨(8254311 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 1279999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(5432516974237 : Int), 62499999999⟩, ⟨(86920271587793 : Int), 999999999999⟩⟩, ⟨⟨(69279571920593 : Int), 999999999999⟩, ⟨(20308232951481 : Int), 199999999999⟩⟩), (⟨⟨(40996230411601 : Int), 499999999999⟩, ⟨(81992460823203 : Int), 999999999999⟩⟩, ⟨⟨(31596116254939 : Int), 499999999999⟩, ⟨(97222780324913 : Int), 999999999999⟩⟩), (⟨⟨(46267600948063 : Int), 499999999999⟩, ⟨(92535201896127 : Int), 999999999999⟩⟩, ⟨⟨(36185191520669 : Int), 499999999999⟩, ⟨(109032356841279 : Int), 999999999999⟩⟩),
    (⟨⟨(2196686390907 : Int), 999999999999⟩, ⟨(549171597727 : Int), 249999999999⟩⟩, ⟨⟨(2158783194301 : Int), 999999999999⟩, ⟨(2233946579487 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(10195578950633 : Int), 999999999999⟩, ⟨(5097789475317 : Int), 499999999999⟩⟩, ⟨⟨(4329984073181 : Int), 499999999999⟩, ⟨(5764213128893 : Int), 499999999999⟩⟩),
    (⟨⟨(2196686390907 : Int), 999999999999⟩, ⟨(549171597727 : Int), 249999999999⟩⟩, ⟨⟨(2158783194301 : Int), 999999999999⟩, ⟨(2233946579487 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(4387053946187 : Int), 499999999999⟩, ⟨(70192863139 : Int), 7999999999⟩⟩, ⟨⟨(852456199403 : Int), 124999999999⟩, ⟨(10366403330587 : Int), 999999999999⟩⟩),
    (⟨⟨(2196686390907 : Int), 999999999999⟩, ⟨(549171597727 : Int), 249999999999⟩⟩, ⟨⟨(2158783194301 : Int), 999999999999⟩, ⟨(2233946579487 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(8907470921771 : Int), 999999999999⟩, ⟨(2226867730443 : Int), 249999999999⟩⟩, ⟨⟨(1863179782389 : Int), 249999999999⟩, ⟨(10155936885407 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨25, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1575
namespace L1577
def p : Pmain where
  lo := CT755Cell8.leafLo ⟨27, by decide⟩
  hi := CT755Cell8.leafHi ⟨27, by decide⟩
  cq := ![⟨(257780177 : Int), 49999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(145098877 : Int), 12799999⟩]
  wq := ![⟨(8254311 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(47276274730811 : Int), 499999999999⟩, ⟨(94552549461623 : Int), 999999999999⟩⟩, ⟨⟨(38369477613633 : Int), 499999999999⟩, ⟨(109505716608827 : Int), 999999999999⟩⟩), (⟨⟨(21572198174153 : Int), 249999999999⟩, ⟨(86288792696613 : Int), 999999999999⟩⟩, ⟨⟨(8452960085883 : Int), 124999999999⟩, ⟨(25395065096899 : Int), 249999999999⟩⟩), (⟨⟨(97383964005803 : Int), 999999999999⟩, ⟨(24345991001451 : Int), 249999999999⟩⟩, ⟨⟨(19366364392069 : Int), 249999999999⟩, ⟨(113869995058861 : Int), 999999999999⟩⟩),
    (⟨⟨(283824426913 : Int), 124999999999⟩, ⟨(454119083061 : Int), 199999999999⟩⟩, ⟨⟨(1116973289743 : Int), 499999999999⟩, ⟨(576665509633 : Int), 249999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(10195578950633 : Int), 999999999999⟩, ⟨(5097789475317 : Int), 499999999999⟩⟩, ⟨⟨(4329984073181 : Int), 499999999999⟩, ⟨(5764213128893 : Int), 499999999999⟩⟩),
    (⟨⟨(283824426913 : Int), 124999999999⟩, ⟨(454119083061 : Int), 199999999999⟩⟩, ⟨⟨(1116973289743 : Int), 499999999999⟩, ⟨(576665509633 : Int), 249999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(4717419444681 : Int), 499999999999⟩, ⟨(9434838889363 : Int), 999999999999⟩⟩, ⟨⟨(3862515997919 : Int), 499999999999⟩, ⟨(2719791471783 : Int), 249999999999⟩⟩),
    (⟨⟨(283824426913 : Int), 124999999999⟩, ⟨(454119083061 : Int), 199999999999⟩⟩, ⟨⟨(1116973289743 : Int), 499999999999⟩, ⟨(576665509633 : Int), 249999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(4587535951551 : Int), 499999999999⟩, ⟨(9175071903103 : Int), 999999999999⟩⟩, ⟨⟨(7322068123539 : Int), 999999999999⟩, ⟨(10712198992199 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨27, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1577
namespace L1579
def p : Pmain where
  lo := CT755Cell8.leafLo ⟨29, by decide⟩
  hi := CT755Cell8.leafHi ⟨29, by decide⟩
  cq := ![⟨(124762933 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(145098877 : Int), 12799999⟩]
  wq := ![⟨(8254311 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(49041030017357 : Int), 499999999999⟩, ⟨(19616412006943 : Int), 199999999999⟩⟩, ⟨⟨(4768997073049 : Int), 62499999999⟩, ⟨(28958901623813 : Int), 249999999999⟩⟩), (⟨⟨(45489137811291 : Int), 499999999999⟩, ⟨(90978275622583 : Int), 999999999999⟩⟩, ⟨⟨(35253374606281 : Int), 499999999999⟩, ⟨(3363245094317 : Int), 31249999999⟩⟩), (⟨⟨(108051609743817 : Int), 999999999999⟩, ⟨(54025804871909 : Int), 499999999999⟩⟩, ⟨⟨(85507214985367 : Int), 999999999999⟩, ⟨(126644450813713 : Int), 999999999999⟩⟩),
    (⟨⟨(1116973289743 : Int), 499999999999⟩, ⟨(2233946579487 : Int), 999999999999⟩⟩, ⟨⟨(2158783194301 : Int), 999999999999⟩, ⟨(576665509633 : Int), 249999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(1156489726639 : Int), 99999999999⟩, ⟨(11564897266391 : Int), 999999999999⟩⟩, ⟨⟨(650979065267 : Int), 62499999999⟩, ⟨(12609822332209 : Int), 999999999999⟩⟩),
    (⟨⟨(1116973289743 : Int), 499999999999⟩, ⟨(2233946579487 : Int), 999999999999⟩⟩, ⟨⟨(2158783194301 : Int), 999999999999⟩, ⟨(576665509633 : Int), 249999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(142444471541 : Int), 15624999999⟩, ⟨(72931569429 : Int), 7999999999⟩⟩, ⟨⟨(54540925301 : Int), 7999999999⟩, ⟨(10942545340653 : Int), 999999999999⟩⟩),
    (⟨⟨(1116973289743 : Int), 499999999999⟩, ⟨(2233946579487 : Int), 999999999999⟩⟩, ⟨⟨(2158783194301 : Int), 999999999999⟩, ⟨(576665509633 : Int), 249999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(4922499999 : Int), 499999999⟩, ⟨(9844999998001 : Int), 999999999999⟩⟩, ⟨⟨(7878093248243 : Int), 999999999999⟩, ⟨(11479708040419 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨29, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1579
namespace L1580
def p : Pmain where
  lo := CT755Cell8.leafLo ⟨30, by decide⟩
  hi := CT755Cell8.leafHi ⟨30, by decide⟩
  cq := ![⟨(48254311 : Int), 9999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(145098877 : Int), 12799999⟩]
  wq := ![⟨(8254311 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(46810434742373 : Int), 499999999999⟩, ⟨(93620869484747 : Int), 999999999999⟩⟩, ⟨⟨(76950955788909 : Int), 999999999999⟩, ⟨(107741750539581 : Int), 999999999999⟩⟩), (⟨⟨(88313178654867 : Int), 999999999999⟩, ⟨(22078294663717 : Int), 249999999999⟩⟩, ⟨⟨(7032878994451 : Int), 99999999999⟩, ⟨(20641992494131 : Int), 199999999999⟩⟩), (⟨⟨(104886370399431 : Int), 999999999999⟩, ⟨(13110796299929 : Int), 124999999999⟩⟩, ⟨⟨(42564921189939 : Int), 499999999999⟩, ⟨(121471030816037 : Int), 999999999999⟩⟩),
    (⟨⟨(2196686390907 : Int), 999999999999⟩, ⟨(549171597727 : Int), 249999999999⟩⟩, ⟨⟨(2158783194301 : Int), 999999999999⟩, ⟨(2233946579487 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(11021193874269 : Int), 999999999999⟩, ⟨(1102119387427 : Int), 99999999999⟩⟩, ⟨⟨(2435521968067 : Int), 249999999999⟩, ⟨(12166558786997 : Int), 999999999999⟩⟩),
    (⟨⟨(2196686390907 : Int), 999999999999⟩, ⟨(549171597727 : Int), 249999999999⟩⟩, ⟨⟨(2158783194301 : Int), 999999999999⟩, ⟨(2233946579487 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(4387053946187 : Int), 499999999999⟩, ⟨(70192863139 : Int), 7999999999⟩⟩, ⟨⟨(852456199403 : Int), 124999999999⟩, ⟨(10366403330587 : Int), 999999999999⟩⟩),
    (⟨⟨(2196686390907 : Int), 999999999999⟩, ⟨(549171597727 : Int), 249999999999⟩⟩, ⟨⟨(2158783194301 : Int), 999999999999⟩, ⟨(2233946579487 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(9559992553551 : Int), 999999999999⟩, ⟨(597499534597 : Int), 62499999999⟩⟩, ⟨⟨(7880041028847 : Int), 999999999999⟩, ⟨(5492992550323 : Int), 499999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨30, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1580
namespace L1581
def p : Pmain where
  lo := CT755Cell8.leafLo ⟨31, by decide⟩
  hi := CT755Cell8.leafHi ⟨31, by decide⟩
  cq := ![⟨(257780177 : Int), 49999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(145098877 : Int), 12799999⟩]
  wq := ![⟨(8254311 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(6356351901397 : Int), 62499999999⟩, ⟨(101701630422353 : Int), 999999999999⟩⟩, ⟨⟨(42801174293673 : Int), 499999999999⟩, ⟨(57789880553303 : Int), 499999999999⟩⟩), (⟨⟨(92813054268661 : Int), 999999999999⟩, ⟨(46406527134331 : Int), 499999999999⟩⟩, ⟨⟨(1892426614619 : Int), 24999999999⟩, ⟨(26807742000453 : Int), 249999999999⟩⟩), (⟨⟨(110230710027657 : Int), 999999999999⟩, ⟨(55115355013829 : Int), 499999999999⟩⟩, ⟨⟨(45760313168867 : Int), 499999999999⟩, ⟨(63098323712187 : Int), 499999999999⟩⟩),
    (⟨⟨(283824426913 : Int), 124999999999⟩, ⟨(454119083061 : Int), 199999999999⟩⟩, ⟨⟨(1116973289743 : Int), 499999999999⟩, ⟨(576665509633 : Int), 249999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(11021193874269 : Int), 999999999999⟩, ⟨(1102119387427 : Int), 99999999999⟩⟩, ⟨⟨(2435521968067 : Int), 249999999999⟩, ⟨(12166558786997 : Int), 999999999999⟩⟩),
    (⟨⟨(283824426913 : Int), 124999999999⟩, ⟨(454119083061 : Int), 199999999999⟩⟩, ⟨⟨(1116973289743 : Int), 499999999999⟩, ⟨(576665509633 : Int), 249999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(4717419444681 : Int), 499999999999⟩, ⟨(9434838889363 : Int), 999999999999⟩⟩, ⟨⟨(3862515997919 : Int), 499999999999⟩, ⟨(2719791471783 : Int), 249999999999⟩⟩),
    (⟨⟨(283824426913 : Int), 124999999999⟩, ⟨(454119083061 : Int), 199999999999⟩⟩, ⟨⟨(1116973289743 : Int), 499999999999⟩, ⟨(576665509633 : Int), 249999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(5055604924661 : Int), 499999999999⟩, ⟨(10111209849323 : Int), 999999999999⟩⟩, ⟨⟨(4302482662321 : Int), 499999999999⟩, ⟨(11420494778939 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨31, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1581
namespace L1583
def p : Pmain where
  lo := CT755Cell8.leafLo ⟨33, by decide⟩
  hi := CT755Cell8.leafHi ⟨33, by decide⟩
  cq := ![⟨(124762933 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(145098877 : Int), 12799999⟩]
  wq := ![⟨(8254311 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(49859458609607 : Int), 499999999999⟩, ⟨(19943783443843 : Int), 199999999999⟩⟩, ⟨⟨(78268151603601 : Int), 999999999999⟩, ⟨(11731078956047 : Int), 99999999999⟩⟩), (⟨⟨(49311359185119 : Int), 499999999999⟩, ⟨(98622718370239 : Int), 999999999999⟩⟩, ⟨⟨(77774464364711 : Int), 999999999999⟩, ⟨(11577570492229 : Int), 99999999999⟩⟩), (⟨⟨(104389960256789 : Int), 999999999999⟩, ⟨(10438996025679 : Int), 99999999999⟩⟩, ⟨⟨(16578107352957 : Int), 199999999999⟩, ⟨(122162541393317 : Int), 999999999999⟩⟩),
    (⟨⟨(1116973289743 : Int), 499999999999⟩, ⟨(2233946579487 : Int), 999999999999⟩⟩, ⟨⟨(2158783194301 : Int), 999999999999⟩, ⟨(576665509633 : Int), 249999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(11718447017259 : Int), 999999999999⟩, ⟨(585922350863 : Int), 49999999999⟩⟩, ⟨⟨(5289753962031 : Int), 499999999999⟩, ⟨(12756097094227 : Int), 999999999999⟩⟩),
    (⟨⟨(1116973289743 : Int), 499999999999⟩, ⟨(2233946579487 : Int), 999999999999⟩⟩, ⟨⟨(2158783194301 : Int), 999999999999⟩, ⟨(576665509633 : Int), 249999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(10249371895167 : Int), 999999999999⟩, ⟨(80073217931 : Int), 7812499999⟩⟩, ⟨⟨(8426702570693 : Int), 999999999999⟩, ⟨(1179363948389 : Int), 99999999999⟩⟩),
    (⟨⟨(1116973289743 : Int), 499999999999⟩, ⟨(2233946579487 : Int), 999999999999⟩⟩, ⟨⟨(2158783194301 : Int), 999999999999⟩, ⟨(576665509633 : Int), 249999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(4428089502409 : Int), 499999999999⟩, ⟨(8856179004819 : Int), 999999999999⟩⟩, ⟨⟨(3189640395413 : Int), 499999999999⟩, ⟨(2694538338503 : Int), 249999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨33, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1583
namespace L1584
def p : Pmain where
  lo := CT755Cell8.leafLo ⟨34, by decide⟩
  hi := CT755Cell8.leafHi ⟨34, by decide⟩
  cq := ![⟨(124762933 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(145098877 : Int), 12799999⟩]
  wq := ![⟨(8254311 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(99339038976201 : Int), 999999999999⟩, ⟨(49669519488101 : Int), 499999999999⟩⟩, ⟨⟨(38628335946943 : Int), 499999999999⟩, ⟨(2346733557719 : Int), 19999999999⟩⟩), (⟨⟨(49123508043027 : Int), 499999999999⟩, ⟨(19649403217211 : Int), 199999999999⟩⟩, ⟨⟨(76770906499709 : Int), 999999999999⟩, ⟨(57903325152447 : Int), 499999999999⟩⟩), (⟨⟨(103992287720861 : Int), 999999999999⟩, ⟨(51996143860431 : Int), 499999999999⟩⟩, ⟨⟨(5114611080623 : Int), 62499999999⟩, ⟨(122196664051409 : Int), 999999999999⟩⟩),
    (⟨⟨(1116973289743 : Int), 499999999999⟩, ⟨(2233946579487 : Int), 999999999999⟩⟩, ⟨⟨(2158783194301 : Int), 999999999999⟩, ⟨(576665509633 : Int), 249999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(11170111096213 : Int), 999999999999⟩, ⟨(5585055548107 : Int), 499999999999⟩⟩, ⟨⟨(9903418676659 : Int), 999999999999⟩, ⟨(6153557148477 : Int), 499999999999⟩⟩),
    (⟨⟨(1116973289743 : Int), 499999999999⟩, ⟨(2233946579487 : Int), 999999999999⟩⟩, ⟨⟨(2158783194301 : Int), 999999999999⟩, ⟨(576665509633 : Int), 249999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(10249371895167 : Int), 999999999999⟩, ⟨(80073217931 : Int), 7812499999⟩⟩, ⟨⟨(8426702570693 : Int), 999999999999⟩, ⟨(1179363948389 : Int), 99999999999⟩⟩),
    (⟨⟨(1116973289743 : Int), 499999999999⟩, ⟨(2233946579487 : Int), 999999999999⟩⟩, ⟨⟨(2158783194301 : Int), 999999999999⟩, ⟨(576665509633 : Int), 249999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(4428089502409 : Int), 499999999999⟩, ⟨(8856179004819 : Int), 999999999999⟩⟩, ⟨⟨(3189640395413 : Int), 499999999999⟩, ⟨(2694538338503 : Int), 249999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨34, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1584
namespace L1585
def p : Pmain where
  lo := CT755Cell8.leafLo ⟨35, by decide⟩
  hi := CT755Cell8.leafHi ⟨35, by decide⟩
  cq := ![⟨(48254311 : Int), 9999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(152418879 : Int), 12799999⟩]
  wq := ![⟨(8254311 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(94375915092793 : Int), 999999999999⟩, ⟨(47187957546397 : Int), 499999999999⟩⟩, ⟨⟨(19422538443763 : Int), 249999999999⟩, ⟨(21705176069881 : Int), 199999999999⟩⟩), (⟨⟨(94921657821771 : Int), 999999999999⟩, ⟨(23730414455443 : Int), 249999999999⟩⟩, ⟨⟨(76314562380639 : Int), 999999999999⟩, ⟨(5521849738973 : Int), 49999999999⟩⟩), (⟨⟨(6279529358999 : Int), 62499999999⟩, ⟨(20094493948797 : Int), 199999999999⟩⟩, ⟨⟨(81284452909271 : Int), 999999999999⟩, ⟨(116543005230483 : Int), 999999999999⟩⟩),
    (⟨⟨(2196686390907 : Int), 999999999999⟩, ⟨(549171597727 : Int), 249999999999⟩⟩, ⟨⟨(2158783194301 : Int), 999999999999⟩, ⟨(2233946579487 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(11718447017259 : Int), 999999999999⟩, ⟨(585922350863 : Int), 49999999999⟩⟩, ⟨⟨(5289753962031 : Int), 499999999999⟩, ⟨(12756097094227 : Int), 999999999999⟩⟩),
    (⟨⟨(2196686390907 : Int), 999999999999⟩, ⟨(549171597727 : Int), 249999999999⟩⟩, ⟨⟨(2158783194301 : Int), 999999999999⟩, ⟨(2233946579487 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(4387973037583 : Int), 499999999999⟩, ⟨(8775946075167 : Int), 999999999999⟩⟩, ⟨⟨(3414746735011 : Int), 499999999999⟩, ⟨(10363034206803 : Int), 999999999999⟩⟩),
    (⟨⟨(2196686390907 : Int), 999999999999⟩, ⟨(549171597727 : Int), 249999999999⟩⟩, ⟨⟨(2158783194301 : Int), 999999999999⟩, ⟨(2233946579487 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(851256958993 : Int), 99999999999⟩, ⟨(8512569589931 : Int), 999999999999⟩⟩, ⟨⟨(6381686046533 : Int), 999999999999⟩, ⟨(10207926589191 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨35, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1585
namespace L1586
def p : Pmain where
  lo := CT755Cell8.leafLo ⟨36, by decide⟩
  hi := CT755Cell8.leafHi ⟨36, by decide⟩
  cq := ![⟨(257780177 : Int), 49999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(152418879 : Int), 12799999⟩]
  wq := ![⟨(8254311 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(102678612196043 : Int), 999999999999⟩, ⟨(25669653049011 : Int), 249999999999⟩⟩, ⟨⟨(43298528665619 : Int), 499999999999⟩, ⟨(2276605301 : Int), 19531249⟩⟩), (⟨⟨(99910798957933 : Int), 999999999999⟩, ⟨(49955399478967 : Int), 499999999999⟩⟩, ⟨⟨(41130760577953 : Int), 499999999999⟩, ⟨(22975967996097 : Int), 199999999999⟩⟩), (⟨⟨(21150672998667 : Int), 199999999999⟩, ⟨(13219170624167 : Int), 124999999999⟩⟩, ⟨⟨(87583644096077 : Int), 999999999999⟩, ⟨(121229755842693 : Int), 999999999999⟩⟩),
    (⟨⟨(283824426913 : Int), 124999999999⟩, ⟨(454119083061 : Int), 199999999999⟩⟩, ⟨⟨(1116973289743 : Int), 499999999999⟩, ⟨(576665509633 : Int), 249999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(11718447017259 : Int), 999999999999⟩, ⟨(585922350863 : Int), 49999999999⟩⟩, ⟨⟨(5289753962031 : Int), 499999999999⟩, ⟨(12756097094227 : Int), 999999999999⟩⟩),
    (⟨⟨(283824426913 : Int), 124999999999⟩, ⟨(454119083061 : Int), 199999999999⟩⟩, ⟨⟨(1116973289743 : Int), 499999999999⟩, ⟨(576665509633 : Int), 249999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(9433456689053 : Int), 999999999999⟩, ⟨(4716728344527 : Int), 499999999999⟩⟩, ⟨⟨(966243853643 : Int), 124999999999⟩, ⟨(10873273214057 : Int), 999999999999⟩⟩),
    (⟨⟨(283824426913 : Int), 124999999999⟩, ⟨(454119083061 : Int), 199999999999⟩⟩, ⟨⟨(1116973289743 : Int), 499999999999⟩, ⟨(576665509633 : Int), 249999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(4587535951551 : Int), 499999999999⟩, ⟨(9175071903103 : Int), 999999999999⟩⟩, ⟨⟨(7322068123539 : Int), 999999999999⟩, ⟨(10712198992199 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨36, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1586
namespace L1587
def p : Pmain where
  lo := CT755Cell8.leafLo ⟨37, by decide⟩
  hi := CT755Cell8.leafHi ⟨37, by decide⟩
  cq := ![⟨(48254311 : Int), 9999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(152418879 : Int), 12799999⟩]
  wq := ![⟨(8254311 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(4696060270141 : Int), 49999999999⟩, ⟨(93921205402821 : Int), 999999999999⟩⟩, ⟨⟨(76626506413067 : Int), 999999999999⟩, ⟨(3390411019107 : Int), 31249999999⟩⟩), (⟨⟨(94464318705563 : Int), 999999999999⟩, ⟨(23616079676391 : Int), 249999999999⟩⟩, ⟨⟨(37610585306969 : Int), 499999999999⟩, ⟨(22080571105369 : Int), 199999999999⟩⟩), (⟨⟨(24997096607951 : Int), 249999999999⟩, ⟨(19997677286361 : Int), 199999999999⟩⟩, ⟨⟨(40066415900101 : Int), 499999999999⟩, ⟨(11650787145147 : Int), 99999999999⟩⟩),
    (⟨⟨(2196686390907 : Int), 999999999999⟩, ⟨(549171597727 : Int), 249999999999⟩⟩, ⟨⟨(2158783194301 : Int), 999999999999⟩, ⟨(2233946579487 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(11170111096213 : Int), 999999999999⟩, ⟨(5585055548107 : Int), 499999999999⟩⟩, ⟨⟨(9903418676659 : Int), 999999999999⟩, ⟨(6153557148477 : Int), 499999999999⟩⟩),
    (⟨⟨(2196686390907 : Int), 999999999999⟩, ⟨(549171597727 : Int), 249999999999⟩⟩, ⟨⟨(2158783194301 : Int), 999999999999⟩, ⟨(2233946579487 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(4387973037583 : Int), 499999999999⟩, ⟨(8775946075167 : Int), 999999999999⟩⟩, ⟨⟨(3414746735011 : Int), 499999999999⟩, ⟨(10363034206803 : Int), 999999999999⟩⟩),
    (⟨⟨(2196686390907 : Int), 999999999999⟩, ⟨(549171597727 : Int), 249999999999⟩⟩, ⟨⟨(2158783194301 : Int), 999999999999⟩, ⟨(2233946579487 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(851256958993 : Int), 99999999999⟩, ⟨(8512569589931 : Int), 999999999999⟩⟩, ⟨⟨(6381686046533 : Int), 999999999999⟩, ⟨(10207926589191 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨37, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1587
namespace L1588
def p : Pmain where
  lo := CT755Cell8.leafLo ⟨38, by decide⟩
  hi := CT755Cell8.leafHi ⟨38, by decide⟩
  cq := ![⟨(257780177 : Int), 49999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(152418879 : Int), 12799999⟩]
  wq := ![⟨(8254311 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(25567010976979 : Int), 249999999999⟩, ⟨(102268043907917 : Int), 999999999999⟩⟩, ⟨⟨(42807883006677 : Int), 499999999999⟩, ⟨(116565201580273 : Int), 999999999999⟩⟩), (⟨⟨(2487782449571 : Int), 24999999999⟩, ⟨(99511297982841 : Int), 999999999999⟩⟩, ⟨⟨(20321945031709 : Int), 249999999999⟩, ⟨(114879474470031 : Int), 999999999999⟩⟩), (⟨⟨(105330502070859 : Int), 999999999999⟩, ⟨(5266525103543 : Int), 49999999999⟩⟩, ⟨⟨(43278888788157 : Int), 499999999999⟩, ⟨(121230278701519 : Int), 999999999999⟩⟩),
    (⟨⟨(283824426913 : Int), 124999999999⟩, ⟨(454119083061 : Int), 199999999999⟩⟩, ⟨⟨(1116973289743 : Int), 499999999999⟩, ⟨(576665509633 : Int), 249999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(11170111096213 : Int), 999999999999⟩, ⟨(5585055548107 : Int), 499999999999⟩⟩, ⟨⟨(9903418676659 : Int), 999999999999⟩, ⟨(6153557148477 : Int), 499999999999⟩⟩),
    (⟨⟨(283824426913 : Int), 124999999999⟩, ⟨(454119083061 : Int), 199999999999⟩⟩, ⟨⟨(1116973289743 : Int), 499999999999⟩, ⟨(576665509633 : Int), 249999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(9433456689053 : Int), 999999999999⟩, ⟨(4716728344527 : Int), 499999999999⟩⟩, ⟨⟨(966243853643 : Int), 124999999999⟩, ⟨(10873273214057 : Int), 999999999999⟩⟩),
    (⟨⟨(283824426913 : Int), 124999999999⟩, ⟨(454119083061 : Int), 199999999999⟩⟩, ⟨⟨(1116973289743 : Int), 499999999999⟩, ⟨(576665509633 : Int), 249999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(4587535951551 : Int), 499999999999⟩, ⟨(9175071903103 : Int), 999999999999⟩⟩, ⟨⟨(7322068123539 : Int), 999999999999⟩, ⟨(10712198992199 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨38, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1588
namespace L1589
def p : Pmain where
  lo := CT755Cell8.leafLo ⟨39, by decide⟩
  hi := CT755Cell8.leafHi ⟨39, by decide⟩
  cq := ![⟨(124762933 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(74379439 : Int), 6399999⟩]
  wq := ![⟨(8254311 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 6399999⟩]
  sq := ![(⟨⟨(105818415614873 : Int), 999999999999⟩, ⟨(52909207807437 : Int), 499999999999⟩⟩, ⟨⟨(41597157173851 : Int), 499999999999⟩, ⟨(24878730053361 : Int), 199999999999⟩⟩), (⟨⟨(52327582832797 : Int), 499999999999⟩, ⟨(20931033133119 : Int), 199999999999⟩⟩, ⟨⟨(82708655240377 : Int), 999999999999⟩, ⟨(122738281515241 : Int), 999999999999⟩⟩), (⟨⟨(116574327085713 : Int), 999999999999⟩, ⟨(58287163542857 : Int), 499999999999⟩⟩, ⟨⟨(46577694986019 : Int), 499999999999⟩, ⟨(68009596363549 : Int), 499999999999⟩⟩),
    (⟨⟨(1116973289743 : Int), 499999999999⟩, ⟨(2233946579487 : Int), 999999999999⟩⟩, ⟨⟨(2158783194301 : Int), 999999999999⟩, ⟨(576665509633 : Int), 249999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(151682365287 : Int), 12499999999⟩, ⟨(12134589222961 : Int), 999999999999⟩⟩, ⟨⟨(86451703559 : Int), 7999999999⟩, ⟨(13331049090039 : Int), 999999999999⟩⟩),
    (⟨⟨(1116973289743 : Int), 499999999999⟩, ⟨(2233946579487 : Int), 999999999999⟩⟩, ⟨⟨(2158783194301 : Int), 999999999999⟩, ⟨(576665509633 : Int), 249999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2429096975881 : Int), 249999999999⟩, ⟨(388655516141 : Int), 39999999999⟩⟩, ⟨⟨(85292483203 : Int), 12499999999⟩, ⟨(5963589912157 : Int), 499999999999⟩⟩),
    (⟨⟨(1116973289743 : Int), 499999999999⟩, ⟨(2233946579487 : Int), 999999999999⟩⟩, ⟨⟨(2158783194301 : Int), 999999999999⟩, ⟨(576665509633 : Int), 249999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(4922499999 : Int), 499999999⟩, ⟨(9844999998001 : Int), 999999999999⟩⟩, ⟨⟨(7878093248243 : Int), 999999999999⟩, ⟨(11479708040419 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨39, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1589
namespace L1592
def p : Pmain where
  lo := CT755Cell8.leafLo ⟨42, by decide⟩
  hi := CT755Cell8.leafHi ⟨42, by decide⟩
  cq := ![⟨(257780177 : Int), 49999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(145098877 : Int), 12799999⟩]
  wq := ![⟨(8254311 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(101124227198833 : Int), 999999999999⟩, ⟨(50562113599417 : Int), 499999999999⟩⟩, ⟨⟨(5300932213419 : Int), 62499999999⟩, ⟨(28786551521847 : Int), 249999999999⟩⟩), (⟨⟨(46143057628007 : Int), 499999999999⟩, ⟨(18457223051203 : Int), 199999999999⟩⟩, ⟨⟨(74962314965769 : Int), 999999999999⟩, ⟨(106836817029831 : Int), 999999999999⟩⟩), (⟨⟨(6850305225463 : Int), 62499999999⟩, ⟨(109604883607409 : Int), 999999999999⟩⟩, ⟨⟨(90665618114377 : Int), 999999999999⟩, ⟨(25144547490957 : Int), 199999999999⟩⟩),
    (⟨⟨(283824426913 : Int), 124999999999⟩, ⟨(454119083061 : Int), 199999999999⟩⟩, ⟨⟨(1116973289743 : Int), 499999999999⟩, ⟨(576665509633 : Int), 249999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(1156489726639 : Int), 99999999999⟩, ⟨(11564897266391 : Int), 999999999999⟩⟩, ⟨⟨(650979065267 : Int), 62499999999⟩, ⟨(12609822332209 : Int), 999999999999⟩⟩),
    (⟨⟨(283824426913 : Int), 124999999999⟩, ⟨(454119083061 : Int), 199999999999⟩⟩, ⟨⟨(1116973289743 : Int), 499999999999⟩, ⟨(576665509633 : Int), 249999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(4717419444681 : Int), 499999999999⟩, ⟨(9434838889363 : Int), 999999999999⟩⟩, ⟨⟨(3862515997919 : Int), 499999999999⟩, ⟨(2719791471783 : Int), 249999999999⟩⟩),
    (⟨⟨(283824426913 : Int), 124999999999⟩, ⟨(454119083061 : Int), 199999999999⟩⟩, ⟨⟨(1116973289743 : Int), 499999999999⟩, ⟨(576665509633 : Int), 249999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(4309987236991 : Int), 499999999999⟩, ⟨(8619974473983 : Int), 999999999999⟩⟩, ⟨⟨(661425756627 : Int), 99999999999⟩, ⟨(1024009358899 : Int), 99999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨42, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1592
namespace L1594
def p : Pmain where
  lo := CT755Cell8.leafLo ⟨44, by decide⟩
  hi := CT755Cell8.leafHi ⟨44, by decide⟩
  cq := ![⟨(257780177 : Int), 49999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(145098877 : Int), 12799999⟩]
  wq := ![⟨(8254311 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(25175677896831 : Int), 249999999999⟩, ⟨(4028108463493 : Int), 39999999999⟩⟩, ⟨⟨(20951369931391 : Int), 249999999999⟩, ⟨(115146488483357 : Int), 999999999999⟩⟩), (⟨⟨(91901439502403 : Int), 999999999999⟩, ⟨(22975359875601 : Int), 249999999999⟩⟩, ⟨⟨(14803371906529 : Int), 199999999999⟩, ⟨(106832830488351 : Int), 999999999999⟩⟩), (⟨⟨(54574009059059 : Int), 499999999999⟩, ⟨(109148018118119 : Int), 999999999999⟩⟩, ⟨⟨(44779121341871 : Int), 499999999999⟩, ⟨(125721521171303 : Int), 999999999999⟩⟩),
    (⟨⟨(283824426913 : Int), 124999999999⟩, ⟨(454119083061 : Int), 199999999999⟩⟩, ⟨⟨(1116973289743 : Int), 499999999999⟩, ⟨(576665509633 : Int), 249999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(11021193874269 : Int), 999999999999⟩, ⟨(1102119387427 : Int), 99999999999⟩⟩, ⟨⟨(2435521968067 : Int), 249999999999⟩, ⟨(12166558786997 : Int), 999999999999⟩⟩),
    (⟨⟨(283824426913 : Int), 124999999999⟩, ⟨(454119083061 : Int), 199999999999⟩⟩, ⟨⟨(1116973289743 : Int), 499999999999⟩, ⟨(576665509633 : Int), 249999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(4717419444681 : Int), 499999999999⟩, ⟨(9434838889363 : Int), 999999999999⟩⟩, ⟨⟨(3862515997919 : Int), 499999999999⟩, ⟨(2719791471783 : Int), 249999999999⟩⟩),
    (⟨⟨(283824426913 : Int), 124999999999⟩, ⟨(454119083061 : Int), 199999999999⟩⟩, ⟨⟨(1116973289743 : Int), 499999999999⟩, ⟨(576665509633 : Int), 249999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(4309987236991 : Int), 499999999999⟩, ⟨(8619974473983 : Int), 999999999999⟩⟩, ⟨⟨(661425756627 : Int), 99999999999⟩, ⟨(1024009358899 : Int), 99999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨44, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1594
namespace L1597
def p : Pmain where
  lo := CT755Cell8.leafLo ⟨47, by decide⟩
  hi := CT755Cell8.leafHi ⟨47, by decide⟩
  cq := ![⟨(124762933 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(145098877 : Int), 12799999⟩]
  wq := ![⟨(8254311 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(105301360071747 : Int), 999999999999⟩, ⟨(26325340017937 : Int), 249999999999⟩⟩, ⟨⟨(8362533106819 : Int), 99999999999⟩, ⟨(24644315263083 : Int), 199999999999⟩⟩), (⟨⟨(52071897027969 : Int), 499999999999⟩, ⟨(104143794055939 : Int), 999999999999⟩⟩, ⟨⟨(83108537313493 : Int), 999999999999⟩, ⟨(60796444604811 : Int), 499999999999⟩⟩), (⟨⟨(11600471543867 : Int), 99999999999⟩, ⟨(116004715438671 : Int), 999999999999⟩⟩, ⟨⟨(46836859145991 : Int), 499999999999⟩, ⟨(13468267338217 : Int), 99999999999⟩⟩),
    (⟨⟨(1116973289743 : Int), 499999999999⟩, ⟨(2233946579487 : Int), 999999999999⟩⟩, ⟨⟨(2158783194301 : Int), 999999999999⟩, ⟨(576665509633 : Int), 249999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(151682365287 : Int), 12499999999⟩, ⟨(12134589222961 : Int), 999999999999⟩⟩, ⟨⟨(86451703559 : Int), 7999999999⟩, ⟨(13331049090039 : Int), 999999999999⟩⟩),
    (⟨⟨(1116973289743 : Int), 499999999999⟩, ⟨(2233946579487 : Int), 999999999999⟩⟩, ⟨⟨(2158783194301 : Int), 999999999999⟩, ⟨(576665509633 : Int), 249999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(10249371895167 : Int), 999999999999⟩, ⟨(80073217931 : Int), 7812499999⟩⟩, ⟨⟨(8426702570693 : Int), 999999999999⟩, ⟨(1179363948389 : Int), 99999999999⟩⟩),
    (⟨⟨(1116973289743 : Int), 499999999999⟩, ⟨(2233946579487 : Int), 999999999999⟩⟩, ⟨⟨(2158783194301 : Int), 999999999999⟩, ⟨(576665509633 : Int), 249999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2073469203427 : Int), 249999999999⟩, ⟨(8293876813709 : Int), 999999999999⟩⟩, ⟨⟨(5594630105427 : Int), 999999999999⟩, ⟨(10309068783619 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨47, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1597
namespace L1598
def p : Pmain where
  lo := CT755Cell8.leafLo ⟨48, by decide⟩
  hi := CT755Cell8.leafHi ⟨48, by decide⟩
  cq := ![⟨(124762933 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(152418879 : Int), 12799999⟩]
  wq := ![⟨(8254311 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(104136799915119 : Int), 999999999999⟩, ⟨(1301709998939 : Int), 12499999999⟩⟩, ⟨⟨(81330826819441 : Int), 999999999999⟩, ⟨(12277720799069 : Int), 99999999999⟩⟩), (⟨⟨(102992035778219 : Int), 999999999999⟩, ⟨(5149601788911 : Int), 49999999999⟩⟩, ⟨⟨(16168770358327 : Int), 199999999999⟩, ⟨(121156883811761 : Int), 999999999999⟩⟩), (⟨⟨(28680445895039 : Int), 249999999999⟩, ⟨(114721783580157 : Int), 999999999999⟩⟩, ⟨⟨(91155398094623 : Int), 999999999999⟩, ⟨(134212028722597 : Int), 999999999999⟩⟩),
    (⟨⟨(1116973289743 : Int), 499999999999⟩, ⟨(2233946579487 : Int), 999999999999⟩⟩, ⟨⟨(2158783194301 : Int), 999999999999⟩, ⟨(576665509633 : Int), 249999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(151682365287 : Int), 12499999999⟩, ⟨(12134589222961 : Int), 999999999999⟩⟩, ⟨⟨(86451703559 : Int), 7999999999⟩, ⟨(13331049090039 : Int), 999999999999⟩⟩),
    (⟨⟨(1116973289743 : Int), 499999999999⟩, ⟨(2233946579487 : Int), 999999999999⟩⟩, ⟨⟨(2158783194301 : Int), 999999999999⟩, ⟨(576665509633 : Int), 249999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(4558307831569 : Int), 499999999999⟩, ⟨(9116615663139 : Int), 999999999999⟩⟩, ⟨⟨(170686561749 : Int), 24999999999⟩, ⟨(10936686816401 : Int), 999999999999⟩⟩),
    (⟨⟨(1116973289743 : Int), 499999999999⟩, ⟨(2233946579487 : Int), 999999999999⟩⟩, ⟨⟨(2158783194301 : Int), 999999999999⟩, ⟨(576665509633 : Int), 249999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2073469203427 : Int), 249999999999⟩, ⟨(8293876813709 : Int), 999999999999⟩⟩, ⟨⟨(5594630105427 : Int), 999999999999⟩, ⟨(10309068783619 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨48, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1598
namespace L1604
def p : Pmain where
  lo := CT755Cell8.leafLo ⟨54, by decide⟩
  hi := CT755Cell8.leafHi ⟨54, by decide⟩
  cq := ![⟨(224762933 : Int), 49999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(145098877 : Int), 12799999⟩]
  wq := ![⟨(8254311 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(2918492263527 : Int), 31249999999⟩, ⟨(18678350486573 : Int), 199999999999⟩⟩, ⟨⟨(15500318813161 : Int), 199999999999⟩, ⟨(106946443429513 : Int), 999999999999⟩⟩), (⟨⟨(48660143381017 : Int), 499999999999⟩, ⟨(19464057352407 : Int), 199999999999⟩⟩, ⟨⟨(494452099421 : Int), 6249999999⟩, ⟨(112621999352571 : Int), 999999999999⟩⟩), (⟨⟨(108404079902981 : Int), 999999999999⟩, ⟨(54202039951491 : Int), 499999999999⟩⟩, ⟨⟨(89076180523207 : Int), 999999999999⟩, ⟨(62386543305871 : Int), 499999999999⟩⟩),
    (⟨⟨(2120202504479 : Int), 999999999999⟩, ⟨(13251265653 : Int), 6249999999⟩⟩, ⟨⟨(2080906638943 : Int), 999999999999⟩, ⟨(1079391597151 : Int), 499999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(70743309919 : Int), 6249999999⟩, ⟨(11318929587041 : Int), 999999999999⟩⟩, ⟨⟨(5062686102349 : Int), 499999999999⟩, ⟨(6199055809337 : Int), 499999999999⟩⟩),
    (⟨⟨(2120202504479 : Int), 999999999999⟩, ⟨(13251265653 : Int), 6249999999⟩⟩, ⟨⟨(2080906638943 : Int), 999999999999⟩, ⟨(1079391597151 : Int), 499999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(4554186819 : Int), 488281249⟩, ⟨(9326974605313 : Int), 999999999999⟩⟩, ⟨⟨(1898998166101 : Int), 249999999999⟩, ⟨(5391794831469 : Int), 499999999999⟩⟩),
    (⟨⟨(2120202504479 : Int), 999999999999⟩, ⟨(13251265653 : Int), 6249999999⟩⟩, ⟨⟨(2080906638943 : Int), 999999999999⟩, ⟨(1079391597151 : Int), 499999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(1785253370363 : Int), 199999999999⟩, ⟨(1115783356477 : Int), 124999999999⟩⟩, ⟨⟨(701944116531 : Int), 99999999999⟩, ⟨(5246044356141 : Int), 499999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨54, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1604
namespace L1609
def p : Pmain where
  lo := CT755Cell8.leafLo ⟨59, by decide⟩
  hi := CT755Cell8.leafHi ⟨59, by decide⟩
  cq := ![⟨(48254311 : Int), 9999999⟩, ⟨(44407 : Int), 9999⟩, ⟨(5469 : Int), 999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15810391343 : Int), 1279999999⟩, ⟨(145098877 : Int), 12799999⟩]
  wq := ![⟨(8254311 : Int), 49999999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 1279999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(22115438617829 : Int), 249999999999⟩, ⟨(88461754471317 : Int), 999999999999⟩⟩, ⟨⟨(14829058192547 : Int), 199999999999⟩, ⟨(50382139286503 : Int), 499999999999⟩⟩), (⟨⟨(1325968577463 : Int), 15624999999⟩, ⟨(84861988957633 : Int), 999999999999⟩⟩, ⟨⟨(71185430321579 : Int), 999999999999⟩, ⟨(19324335796733 : Int), 199999999999⟩⟩), (⟨⟨(47088131229669 : Int), 499999999999⟩, ⟨(94176262459339 : Int), 999999999999⟩⟩, ⟨⟨(38846030708147 : Int), 499999999999⟩, ⟨(54088539485059 : Int), 499999999999⟩⟩),
    (⟨⟨(2196686390907 : Int), 999999999999⟩, ⟨(549171597727 : Int), 249999999999⟩⟩, ⟨⟨(2158783194301 : Int), 999999999999⟩, ⟨(2233946579487 : Int), 999999999999⟩⟩), (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(487850518929 : Int), 49999999999⟩, ⟨(9757010378581 : Int), 999999999999⟩⟩, ⟨⟨(4227818217593 : Int), 499999999999⟩, ⟨(2180832093779 : Int), 199999999999⟩⟩),
    (⟨⟨(2196686390907 : Int), 999999999999⟩, ⟨(549171597727 : Int), 249999999999⟩⟩, ⟨⟨(2158783194301 : Int), 999999999999⟩, ⟨(2233946579487 : Int), 999999999999⟩⟩), (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(72799925803 : Int), 7999999999⟩, ⟨(35546838771 : Int), 3906249999⟩⟩, ⟨⟨(1922424892009 : Int), 249999999999⟩, ⟨(5159655583399 : Int), 499999999999⟩⟩),
    (⟨⟨(2196686390907 : Int), 999999999999⟩, ⟨(549171597727 : Int), 249999999999⟩⟩, ⟨⟨(2158783194301 : Int), 999999999999⟩, ⟨(2233946579487 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(8907470921771 : Int), 999999999999⟩, ⟨(2226867730443 : Int), 249999999999⟩⟩, ⟨⟨(1863179782389 : Int), 249999999999⟩, ⟨(10155936885407 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨59, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1609
namespace L1611
def p : Pmain where
  lo := CT755Cell8.leafLo ⟨61, by decide⟩
  hi := CT755Cell8.leafHi ⟨61, by decide⟩
  cq := ![⟨(257780177 : Int), 49999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(145098877 : Int), 12799999⟩]
  wq := ![⟨(8254311 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(93670882144737 : Int), 999999999999⟩, ⟨(46835441072369 : Int), 499999999999⟩⟩, ⟨⟨(15022109102169 : Int), 199999999999⟩, ⟨(27279656198129 : Int), 249999999999⟩⟩), (⟨⟨(85484181834533 : Int), 999999999999⟩, ⟨(42742090917267 : Int), 499999999999⟩⟩, ⟨⟨(33060226430389 : Int), 499999999999⟩, ⟨(101208578694323 : Int), 999999999999⟩⟩), (⟨⟨(96475894802577 : Int), 999999999999⟩, ⟨(48237947401289 : Int), 499999999999⟩⟩, ⟨⟨(15156448647579 : Int), 199999999999⟩, ⟨(28363982625141 : Int), 249999999999⟩⟩),
    (⟨⟨(283824426913 : Int), 124999999999⟩, ⟨(454119083061 : Int), 199999999999⟩⟩, ⟨⟨(1116973289743 : Int), 499999999999⟩, ⟨(576665509633 : Int), 249999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(4732580544009 : Int), 499999999999⟩, ⟨(9465161088019 : Int), 999999999999⟩⟩, ⟨⟨(7698649471651 : Int), 999999999999⟩, ⟨(10950312559783 : Int), 999999999999⟩⟩),
    (⟨⟨(283824426913 : Int), 124999999999⟩, ⟨(454119083061 : Int), 199999999999⟩⟩, ⟨⟨(1116973289743 : Int), 499999999999⟩, ⟨(576665509633 : Int), 249999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(4717419444681 : Int), 499999999999⟩, ⟨(9434838889363 : Int), 999999999999⟩⟩, ⟨⟨(3862515997919 : Int), 499999999999⟩, ⟨(2719791471783 : Int), 249999999999⟩⟩),
    (⟨⟨(283824426913 : Int), 124999999999⟩, ⟨(454119083061 : Int), 199999999999⟩⟩, ⟨⟨(1116973289743 : Int), 499999999999⟩, ⟨(576665509633 : Int), 249999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(4587535951551 : Int), 499999999999⟩, ⟨(9175071903103 : Int), 999999999999⟩⟩, ⟨⟨(7322068123539 : Int), 999999999999⟩, ⟨(10712198992199 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨61, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1611
namespace L1614
def p : Pmain where
  lo := CT755Cell8.leafLo ⟨64, by decide⟩
  hi := CT755Cell8.leafHi ⟨64, by decide⟩
  cq := ![⟨(48254311 : Int), 9999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(145098877 : Int), 12799999⟩]
  wq := ![⟨(8254311 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(9306046843191 : Int), 99999999999⟩, ⟨(93060468431911 : Int), 999999999999⟩⟩, ⟨⟨(75765313705421 : Int), 999999999999⟩, ⟨(53805480224259 : Int), 499999999999⟩⟩), (⟨⟨(8778454867557 : Int), 99999999999⟩, ⟨(87784548675571 : Int), 999999999999⟩⟩, ⟨⟨(69200464795311 : Int), 999999999999⟩, ⟨(1610478205353 : Int), 15624999999⟩⟩), (⟨⟨(13032316959901 : Int), 124999999999⟩, ⟨(104258535679209 : Int), 999999999999⟩⟩, ⟨⟨(83801311792987 : Int), 999999999999⟩, ⟨(121313744751863 : Int), 999999999999⟩⟩),
    (⟨⟨(2196686390907 : Int), 999999999999⟩, ⟨(549171597727 : Int), 249999999999⟩⟩, ⟨⟨(2158783194301 : Int), 999999999999⟩, ⟨(2233946579487 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2597585156251 : Int), 249999999999⟩, ⟨(2078068125001 : Int), 199999999999⟩⟩, ⟨⟨(447501598223 : Int), 49999999999⟩, ⟨(2913495371139 : Int), 249999999999⟩⟩),
    (⟨⟨(2196686390907 : Int), 999999999999⟩, ⟨(549171597727 : Int), 249999999999⟩⟩, ⟨⟨(2158783194301 : Int), 999999999999⟩, ⟨(2233946579487 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(4387053946187 : Int), 499999999999⟩, ⟨(70192863139 : Int), 7999999999⟩⟩, ⟨⟨(852456199403 : Int), 124999999999⟩, ⟨(10366403330587 : Int), 999999999999⟩⟩),
    (⟨⟨(2196686390907 : Int), 999999999999⟩, ⟨(549171597727 : Int), 249999999999⟩⟩, ⟨⟨(2158783194301 : Int), 999999999999⟩, ⟨(2233946579487 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(9559992553551 : Int), 999999999999⟩, ⟨(597499534597 : Int), 62499999999⟩⟩, ⟨⟨(7880041028847 : Int), 999999999999⟩, ⟨(5492992550323 : Int), 499999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨64, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1614
namespace L1615
def p : Pmain where
  lo := CT755Cell8.leafLo ⟨65, by decide⟩
  hi := CT755Cell8.leafHi ⟨65, by decide⟩
  cq := ![⟨(257780177 : Int), 49999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(145098877 : Int), 12799999⟩]
  wq := ![⟨(8254311 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(50584500676873 : Int), 499999999999⟩, ⟨(101169001353747 : Int), 999999999999⟩⟩, ⟨⟨(21119938444613 : Int), 249999999999⟩, ⟨(14433849577123 : Int), 124999999999⟩⟩), (⟨⟨(18465395242843 : Int), 199999999999⟩, ⟨(11540872026777 : Int), 124999999999⟩⟩, ⟨⟨(74668211088467 : Int), 999999999999⟩, ⟨(107113021274581 : Int), 999999999999⟩⟩), (⟨⟨(13706676586329 : Int), 124999999999⟩, ⟨(109653412690633 : Int), 999999999999⟩⟩, ⟨⟨(9030347036893 : Int), 99999999999⟩, ⟨(126067541693857 : Int), 999999999999⟩⟩),
    (⟨⟨(283824426913 : Int), 124999999999⟩, ⟨(454119083061 : Int), 199999999999⟩⟩, ⟨⟨(1116973289743 : Int), 499999999999⟩, ⟨(576665509633 : Int), 249999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2597585156251 : Int), 249999999999⟩, ⟨(2078068125001 : Int), 199999999999⟩⟩, ⟨⟨(447501598223 : Int), 49999999999⟩, ⟨(2913495371139 : Int), 249999999999⟩⟩),
    (⟨⟨(283824426913 : Int), 124999999999⟩, ⟨(454119083061 : Int), 199999999999⟩⟩, ⟨⟨(1116973289743 : Int), 499999999999⟩, ⟨(576665509633 : Int), 249999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(4717419444681 : Int), 499999999999⟩, ⟨(9434838889363 : Int), 999999999999⟩⟩, ⟨⟨(3862515997919 : Int), 499999999999⟩, ⟨(2719791471783 : Int), 249999999999⟩⟩),
    (⟨⟨(283824426913 : Int), 124999999999⟩, ⟨(454119083061 : Int), 199999999999⟩⟩, ⟨⟨(1116973289743 : Int), 499999999999⟩, ⟨(576665509633 : Int), 249999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(5055604924661 : Int), 499999999999⟩, ⟨(10111209849323 : Int), 999999999999⟩⟩, ⟨⟨(4302482662321 : Int), 499999999999⟩, ⟨(11420494778939 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨65, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1615
namespace L1618
def p : Pmain where
  lo := CT755Cell8.leafLo ⟨68, by decide⟩
  hi := CT755Cell8.leafHi ⟨68, by decide⟩
  cq := ![⟨(48254311 : Int), 9999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(145098877 : Int), 12799999⟩]
  wq := ![⟨(8254311 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(23676077801543 : Int), 249999999999⟩, ⟨(94704311206173 : Int), 999999999999⟩⟩, ⟨⟨(38874245069787 : Int), 499999999999⟩, ⟨(109054965054727 : Int), 999999999999⟩⟩), (⟨⟨(95251952934391 : Int), 999999999999⟩, ⟨(11906494116799 : Int), 124999999999⟩⟩, ⟨⟨(7636423816527 : Int), 99999999999⟩, ⟨(110970141051857 : Int), 999999999999⟩⟩), (⟨⟨(100822079795797 : Int), 999999999999⟩, ⟨(50411039897899 : Int), 499999999999⟩⟩, ⟨⟨(40678206320873 : Int), 499999999999⟩, ⟨(58547667909931 : Int), 499999999999⟩⟩),
    (⟨⟨(2196686390907 : Int), 999999999999⟩, ⟨(549171597727 : Int), 249999999999⟩⟩, ⟨⟨(2158783194301 : Int), 999999999999⟩, ⟨(2233946579487 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(5267669350967 : Int), 499999999999⟩, ⟨(2107067740387 : Int), 199999999999⟩⟩, ⟨⟨(9110544073347 : Int), 999999999999⟩, ⟨(5894588828251 : Int), 499999999999⟩⟩),
    (⟨⟨(2196686390907 : Int), 999999999999⟩, ⟨(549171597727 : Int), 249999999999⟩⟩, ⟨⟨(2158783194301 : Int), 999999999999⟩, ⟨(2233946579487 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(9962358937853 : Int), 999999999999⟩, ⟨(4981179468927 : Int), 499999999999⟩⟩, ⟨⟨(1685669641339 : Int), 199999999999⟩, ⟨(564491226061 : Int), 49999999999⟩⟩),
    (⟨⟨(2196686390907 : Int), 999999999999⟩, ⟨(549171597727 : Int), 249999999999⟩⟩, ⟨⟨(2158783194301 : Int), 999999999999⟩, ⟨(2233946579487 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(851256958993 : Int), 99999999999⟩, ⟨(8512569589931 : Int), 999999999999⟩⟩, ⟨⟨(6381686046533 : Int), 999999999999⟩, ⟨(10207926589191 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨68, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1618
namespace L1619
def p : Pmain where
  lo := CT755Cell8.leafLo ⟨69, by decide⟩
  hi := CT755Cell8.leafHi ⟨69, by decide⟩
  cq := ![⟨(257780177 : Int), 49999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(145098877 : Int), 12799999⟩]
  wq := ![⟨(8254311 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(102831599686107 : Int), 999999999999⟩, ⟨(25707899921527 : Int), 249999999999⟩⟩, ⟨⟨(43221223451953 : Int), 499999999999⟩, ⟨(116946052354379 : Int), 999999999999⟩⟩), (⟨⟨(2001193250089 : Int), 19999999999⟩, ⟨(100059662504451 : Int), 999999999999⟩⟩, ⟨⟨(20526419889299 : Int), 249999999999⟩, ⟨(115249856856571 : Int), 999999999999⟩⟩), (⟨⟨(105910933756003 : Int), 999999999999⟩, ⟨(26477733439001 : Int), 249999999999⟩⟩, ⟨⟨(10930487248139 : Int), 124999999999⟩, ⟨(60802583175607 : Int), 499999999999⟩⟩),
    (⟨⟨(283824426913 : Int), 124999999999⟩, ⟨(454119083061 : Int), 199999999999⟩⟩, ⟨⟨(1116973289743 : Int), 499999999999⟩, ⟨(576665509633 : Int), 249999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(5267669350967 : Int), 499999999999⟩, ⟨(2107067740387 : Int), 199999999999⟩⟩, ⟨⟨(9110544073347 : Int), 999999999999⟩, ⟨(5894588828251 : Int), 499999999999⟩⟩),
    (⟨⟨(283824426913 : Int), 124999999999⟩, ⟨(454119083061 : Int), 199999999999⟩⟩, ⟨⟨(1116973289743 : Int), 499999999999⟩, ⟨(576665509633 : Int), 249999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(10518204466733 : Int), 999999999999⟩, ⟨(5259102233367 : Int), 499999999999⟩⟩, ⟨⟨(9137991667091 : Int), 999999999999⟩, ⟨(11737221080827 : Int), 999999999999⟩⟩),
    (⟨⟨(283824426913 : Int), 124999999999⟩, ⟨(454119083061 : Int), 199999999999⟩⟩, ⟨⟨(1116973289743 : Int), 499999999999⟩, ⟨(576665509633 : Int), 249999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(4587535951551 : Int), 499999999999⟩, ⟨(9175071903103 : Int), 999999999999⟩⟩, ⟨⟨(7322068123539 : Int), 999999999999⟩, ⟨(10712198992199 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨69, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1619
end

end P2LmainB21
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
