/-
P2LmainB40 — lane `t11-222-srccompact-w1` (2026-12-07).

Branch `main` leaf batch 40: 25 leaves (global indices 2415–2452), cells [14].
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Templates
import Kepler.Text.TaylorCert.PackedToNLI6LeafKitK
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT14

namespace Kepler.Text.TaylorSecond.NLI6.T11Pilot755
namespace P2LmainB40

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

namespace L2415
def p : Pmain where
  lo := CT755Cell14.leafLo ⟨71, by decide⟩
  hi := CT755Cell14.leafHi ⟨71, by decide⟩
  cq := ![⟨(63824759 : Int), 12499999⟩, ⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(4608253 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(1686017463077 : Int), 15624999999⟩, ⟨(107905117636929 : Int), 999999999999⟩⟩, ⟨⟨(87789688175899 : Int), 999999999999⟩, ⟨(24963973621567 : Int), 199999999999⟩⟩), (⟨⟨(105505392054889 : Int), 999999999999⟩, ⟨(10550539205489 : Int), 99999999999⟩⟩, ⟨⟨(43361426176201 : Int), 499999999999⟩, ⟨(121416318446803 : Int), 999999999999⟩⟩), (⟨⟨(58760692816697 : Int), 499999999999⟩, ⟨(23504277126679 : Int), 199999999999⟩⟩, ⟨⟨(48847143331357 : Int), 499999999999⟩, ⟨(3361396521151 : Int), 24999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(6796330003701 : Int), 499999999999⟩, ⟨(13592660007403 : Int), 999999999999⟩⟩, ⟨⟨(12714825301459 : Int), 999999999999⟩, ⟨(14417143604303 : Int), 999999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(12730366675531 : Int), 999999999999⟩, ⟨(3182591668883 : Int), 249999999999⟩⟩, ⟨⟨(11516878276551 : Int), 999999999999⟩, ⟨(6918923076427 : Int), 499999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(1065576200907 : Int), 124999999999⟩, ⟨(8524609607257 : Int), 999999999999⟩⟩, ⟨⟨(2926847766359 : Int), 499999999999⟩, ⟨(5269539508403 : Int), 499999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨71, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2415
namespace L2417
def p : Pmain where
  lo := CT755Cell14.leafLo ⟨73, by decide⟩
  hi := CT755Cell14.leafHi ⟨73, by decide⟩
  cq := ![⟨(54608253 : Int), 12499999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(4608253 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(17178947807717 : Int), 199999999999⟩, ⟨(42947369519293 : Int), 499999999999⟩⟩, ⟨⟨(65812235334607 : Int), 999999999999⟩, ⟨(20420148940961 : Int), 199999999999⟩⟩), (⟨⟨(85155623939967 : Int), 999999999999⟩, ⟨(665278312031 : Int), 7812499999⟩⟩, ⟨⟨(4142642782219 : Int), 62499999999⟩, ⟨(100546602809921 : Int), 999999999999⟩⟩), (⟨⟨(50568128393767 : Int), 499999999999⟩, ⟨(20227251357507 : Int), 199999999999⟩⟩, ⟨⟨(20108015104061 : Int), 249999999999⟩, ⟨(59134948488999 : Int), 499999999999⟩⟩),
    (⟨⟨(209013402441 : Int), 99999999999⟩, ⟨(2090134024411 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(272067330821 : Int), 124999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(13061139645037 : Int), 999999999999⟩, ⟨(6530569822519 : Int), 499999999999⟩⟩, ⟨⟨(6134396255981 : Int), 499999999999⟩, ⟨(3452023572783 : Int), 249999999999⟩⟩),
    (⟨⟨(209013402441 : Int), 99999999999⟩, ⟨(2090134024411 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(272067330821 : Int), 124999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(10209203394849 : Int), 999999999999⟩, ⟨(204184067897 : Int), 19999999999⟩⟩, ⟨⟨(4248834394521 : Int), 499999999999⟩, ⟨(11672415905311 : Int), 999999999999⟩⟩),
    (⟨⟨(209013402441 : Int), 99999999999⟩, ⟨(2090134024411 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(272067330821 : Int), 124999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(4328826453697 : Int), 499999999999⟩, ⟨(1731530581479 : Int), 199999999999⟩⟩, ⟨⟨(3725969989 : Int), 624999999⟩, ⟨(1069438196863 : Int), 99999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨73, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2417
namespace L2418
def p : Pmain where
  lo := CT755Cell14.leafLo ⟨74, by decide⟩
  hi := CT755Cell14.leafHi ⟨74, by decide⟩
  cq := ![⟨(104608253 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(13351723 : Int), 1279999⟩]
  wq := ![⟨(4608253 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(40391364083209 : Int), 499999999999⟩, ⟨(80782728166419 : Int), 999999999999⟩⟩, ⟨⟨(66477479700943 : Int), 999999999999⟩, ⟨(92910941404281 : Int), 999999999999⟩⟩), (⟨⟨(81832619140843 : Int), 999999999999⟩, ⟨(20458154785211 : Int), 249999999999⟩⟩, ⟨⟨(65879133322757 : Int), 999999999999⟩, ⟨(743341820419 : Int), 7812499999⟩⟩), (⟨⟨(97189644090441 : Int), 999999999999⟩, ⟨(48594822045221 : Int), 499999999999⟩⟩, ⟨⟨(79759607183477 : Int), 999999999999⟩, ⟨(111937745639221 : Int), 999999999999⟩⟩),
    (⟨⟨(2045563521379 : Int), 999999999999⟩, ⟨(102278176069 : Int), 49999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2090134024411 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(13061139645037 : Int), 999999999999⟩, ⟨(6530569822519 : Int), 499999999999⟩⟩, ⟨⟨(6134396255981 : Int), 499999999999⟩, ⟨(3452023572783 : Int), 249999999999⟩⟩),
    (⟨⟨(2045563521379 : Int), 999999999999⟩, ⟨(102278176069 : Int), 49999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2090134024411 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(1841743640053 : Int), 199999999999⟩, ⟨(4604359100133 : Int), 499999999999⟩⟩, ⟨⟨(3819249496567 : Int), 499999999999⟩, ⟨(5273858049751 : Int), 499999999999⟩⟩),
    (⟨⟨(2045563521379 : Int), 999999999999⟩, ⟨(102278176069 : Int), 49999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2090134024411 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(1647403899149 : Int), 199999999999⟩, ⟨(4118509747873 : Int), 499999999999⟩⟩, ⟨⟨(5964425648639 : Int), 999999999999⟩, ⟨(5003064236757 : Int), 499999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨74, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2418
namespace L2419
def p : Pmain where
  lo := CT755Cell14.leafLo ⟨75, by decide⟩
  hi := CT755Cell14.leafHi ⟨75, by decide⟩
  cq := ![⟨(113824759 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(13351723 : Int), 1279999⟩]
  wq := ![⟨(4608253 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(17918600952983 : Int), 199999999999⟩, ⟨(22398251191229 : Int), 249999999999⟩⟩, ⟨⟨(37877099569299 : Int), 499999999999⟩, ⟨(25390837814163 : Int), 249999999999⟩⟩), (⟨⟨(17401097414369 : Int), 199999999999⟩, ⟨(43502743535923 : Int), 499999999999⟩⟩, ⟨⟨(3592761342597 : Int), 49999999999⟩, ⟨(24970902986369 : Int), 249999999999⟩⟩), (⟨⟨(51666636184981 : Int), 499999999999⟩, ⟨(103333272369963 : Int), 999999999999⟩⟩, ⟨⟨(17375092337119 : Int), 199999999999⟩, ⟨(23501646337467 : Int), 199999999999⟩⟩),
    (⟨⟨(2133773736833 : Int), 999999999999⟩, ⟨(1066886868417 : Int), 499999999999⟩⟩, ⟨⟨(209013402441 : Int), 99999999999⟩, ⟨(272067330821 : Int), 124999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(13061139645037 : Int), 999999999999⟩, ⟨(6530569822519 : Int), 499999999999⟩⟩, ⟨⟨(6134396255981 : Int), 499999999999⟩, ⟨(3452023572783 : Int), 249999999999⟩⟩),
    (⟨⟨(2133773736833 : Int), 999999999999⟩, ⟨(1066886868417 : Int), 499999999999⟩⟩, ⟨⟨(209013402441 : Int), 99999999999⟩, ⟨(272067330821 : Int), 124999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2485356190181 : Int), 249999999999⟩, ⟨(397656990429 : Int), 39999999999⟩⟩, ⟨⟨(4285844716803 : Int), 499999999999⟩, ⟨(222881127779 : Int), 19999999999⟩⟩),
    (⟨⟨(2133773736833 : Int), 999999999999⟩, ⟨(1066886868417 : Int), 499999999999⟩⟩, ⟨⟨(209013402441 : Int), 99999999999⟩, ⟨(272067330821 : Int), 124999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2260940025899 : Int), 249999999999⟩, ⟨(9043760103597 : Int), 999999999999⟩⟩, ⟨⟨(7128014024193 : Int), 999999999999⟩, ⟨(10619350719029 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨75, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2419
namespace L2420
def p : Pmain where
  lo := CT755Cell14.leafLo ⟨76, by decide⟩
  hi := CT755Cell14.leafHi ⟨76, by decide⟩
  cq := ![⟨(104608253 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(4608253 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(81701759999901 : Int), 999999999999⟩, ⟨(40850879999951 : Int), 499999999999⟩⟩, ⟨⟨(13522411034917 : Int), 199999999999⟩, ⟨(93696132093229 : Int), 999999999999⟩⟩), (⟨⟨(323295293561 : Int), 3906249999⟩, ⟨(82763595151617 : Int), 999999999999⟩⟩, ⟨⟨(16754222581559 : Int), 249999999999⟩, ⟨(3838408373447 : Int), 39999999999⟩⟩), (⟨⟨(1228691633129 : Int), 12499999999⟩, ⟨(98295330650321 : Int), 999999999999⟩⟩, ⟨⟨(81119322619263 : Int), 999999999999⟩, ⟨(112887552693393 : Int), 999999999999⟩⟩),
    (⟨⟨(2045563521379 : Int), 999999999999⟩, ⟨(102278176069 : Int), 49999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2090134024411 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(6387934749 : Int), 499999999⟩, ⟨(12775869498001 : Int), 999999999999⟩⟩, ⟨⟨(11910292795259 : Int), 999999999999⟩, ⟨(543456505551 : Int), 39999999999⟩⟩),
    (⟨⟨(2045563521379 : Int), 999999999999⟩, ⟨(102278176069 : Int), 49999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2090134024411 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(4933148035093 : Int), 499999999999⟩, ⟨(9866296070187 : Int), 999999999999⟩⟩, ⟨⟨(8498916847089 : Int), 999999999999⟩, ⟨(2766496077119 : Int), 249999999999⟩⟩),
    (⟨⟨(2045563521379 : Int), 999999999999⟩, ⟨(102278176069 : Int), 49999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2090134024411 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(1647403899149 : Int), 199999999999⟩, ⟨(4118509747873 : Int), 499999999999⟩⟩, ⟨⟨(5964425648639 : Int), 999999999999⟩, ⟨(5003064236757 : Int), 499999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨76, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2420
namespace L2421
def p : Pmain where
  lo := CT755Cell14.leafLo ⟨77, by decide⟩
  hi := CT755Cell14.leafHi ⟨77, by decide⟩
  cq := ![⟨(113824759 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(4608253 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(28931688167 : Int), 319999999⟩, ⟨(22602881380469 : Int), 249999999999⟩⟩, ⟨⟨(76763112031171 : Int), 999999999999⟩, ⟨(102254156520287 : Int), 999999999999⟩⟩), (⟨⟨(10975046036769 : Int), 124999999999⟩, ⟨(87800368294153 : Int), 999999999999⟩⟩, ⟨⟨(4551500827681 : Int), 62499999999⟩, ⟨(50285366759069 : Int), 499999999999⟩⟩), (⟨⟨(104277324068433 : Int), 999999999999⟩, ⟨(52138662034217 : Int), 499999999999⟩⟩, ⟨⟨(88034348695089 : Int), 999999999999⟩, ⟨(118310921218531 : Int), 999999999999⟩⟩),
    (⟨⟨(2133773736833 : Int), 999999999999⟩, ⟨(1066886868417 : Int), 499999999999⟩⟩, ⟨⟨(209013402441 : Int), 99999999999⟩, ⟨(272067330821 : Int), 124999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(6387934749 : Int), 499999999⟩, ⟨(12775869498001 : Int), 999999999999⟩⟩, ⟨⟨(11910292795259 : Int), 999999999999⟩, ⟨(543456505551 : Int), 39999999999⟩⟩),
    (⟨⟨(2133773736833 : Int), 999999999999⟩, ⟨(1066886868417 : Int), 499999999999⟩⟩, ⟨⟨(209013402441 : Int), 99999999999⟩, ⟨(272067330821 : Int), 124999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(10528060078909 : Int), 999999999999⟩, ⟨(1052806007891 : Int), 99999999999⟩⟩, ⟨⟨(1863128234987 : Int), 199999999999⟩, ⟨(11614599758497 : Int), 999999999999⟩⟩),
    (⟨⟨(2133773736833 : Int), 999999999999⟩, ⟨(1066886868417 : Int), 499999999999⟩⟩, ⟨⟨(209013402441 : Int), 99999999999⟩, ⟨(272067330821 : Int), 124999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2260940025899 : Int), 249999999999⟩, ⟨(9043760103597 : Int), 999999999999⟩⟩, ⟨⟨(7128014024193 : Int), 999999999999⟩, ⟨(10619350719029 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨77, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2421
namespace L2422
def p : Pmain where
  lo := CT755Cell14.leafLo ⟨78, by decide⟩
  hi := CT755Cell14.leafHi ⟨78, by decide⟩
  cq := ![⟨(104608253 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(13351723 : Int), 1279999⟩]
  wq := ![⟨(4608253 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(80907962899057 : Int), 999999999999⟩, ⟨(40453981449529 : Int), 499999999999⟩⟩, ⟨⟨(16573457690491 : Int), 249999999999⟩, ⟨(3730377980603 : Int), 39999999999⟩⟩), (⟨⟨(1280616898187 : Int), 15624999999⟩, ⟨(81959481483969 : Int), 999999999999⟩⟩, ⟨⟨(65672093828509 : Int), 999999999999⟩, ⟨(19101716469911 : Int), 199999999999⟩⟩), (⟨⟨(48670156955103 : Int), 499999999999⟩, ⟨(97340313910207 : Int), 999999999999⟩⟩, ⟨⟨(636235965739 : Int), 7999999999⟩, ⟨(5618125295687 : Int), 49999999999⟩⟩),
    (⟨⟨(2045563521379 : Int), 999999999999⟩, ⟨(102278176069 : Int), 49999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2090134024411 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(6387934749 : Int), 499999999⟩, ⟨(12775869498001 : Int), 999999999999⟩⟩, ⟨⟨(11910292795259 : Int), 999999999999⟩, ⟨(543456505551 : Int), 39999999999⟩⟩),
    (⟨⟨(2045563521379 : Int), 999999999999⟩, ⟨(102278176069 : Int), 49999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2090134024411 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(1841743640053 : Int), 199999999999⟩, ⟨(4604359100133 : Int), 499999999999⟩⟩, ⟨⟨(3819249496567 : Int), 499999999999⟩, ⟨(5273858049751 : Int), 499999999999⟩⟩),
    (⟨⟨(2045563521379 : Int), 999999999999⟩, ⟨(102278176069 : Int), 49999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2090134024411 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(1647403899149 : Int), 199999999999⟩, ⟨(4118509747873 : Int), 499999999999⟩⟩, ⟨⟨(5964425648639 : Int), 999999999999⟩, ⟨(5003064236757 : Int), 499999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨78, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2422
namespace L2423
def p : Pmain where
  lo := CT755Cell14.leafLo ⟨79, by decide⟩
  hi := CT755Cell14.leafHi ⟨79, by decide⟩
  cq := ![⟨(113824759 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(13351723 : Int), 1279999⟩]
  wq := ![⟨(4608253 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(89798664197621 : Int), 999999999999⟩, ⟨(44899332098811 : Int), 499999999999⟩⟩, ⟨⟨(37843016413239 : Int), 499999999999⟩, ⟨(25494147144913 : Int), 249999999999⟩⟩), (⟨⟨(87205206895513 : Int), 999999999999⟩, ⟨(43602603447757 : Int), 499999999999⟩⟩, ⟨⟨(71768665862249 : Int), 999999999999⟩, ⟨(50146671922799 : Int), 499999999999⟩⟩), (⟨⟨(103570472386091 : Int), 999999999999⟩, ⟨(25892618096523 : Int), 249999999999⟩⟩, ⟨⟨(173573105467 : Int), 1999999999⟩, ⟨(29497647962583 : Int), 249999999999⟩⟩),
    (⟨⟨(2133773736833 : Int), 999999999999⟩, ⟨(1066886868417 : Int), 499999999999⟩⟩, ⟨⟨(209013402441 : Int), 99999999999⟩, ⟨(272067330821 : Int), 124999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(6387934749 : Int), 499999999⟩, ⟨(12775869498001 : Int), 999999999999⟩⟩, ⟨⟨(11910292795259 : Int), 999999999999⟩, ⟨(543456505551 : Int), 39999999999⟩⟩),
    (⟨⟨(2133773736833 : Int), 999999999999⟩, ⟨(1066886868417 : Int), 499999999999⟩⟩, ⟨⟨(209013402441 : Int), 99999999999⟩, ⟨(272067330821 : Int), 124999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2485356190181 : Int), 249999999999⟩, ⟨(397656990429 : Int), 39999999999⟩⟩, ⟨⟨(4285844716803 : Int), 499999999999⟩, ⟨(222881127779 : Int), 19999999999⟩⟩),
    (⟨⟨(2133773736833 : Int), 999999999999⟩, ⟨(1066886868417 : Int), 499999999999⟩⟩, ⟨⟨(209013402441 : Int), 99999999999⟩, ⟨(272067330821 : Int), 124999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2260940025899 : Int), 249999999999⟩, ⟨(9043760103597 : Int), 999999999999⟩⟩, ⟨⟨(7128014024193 : Int), 999999999999⟩, ⟨(10619350719029 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨79, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2423
namespace L2425
def p : Pmain where
  lo := CT755Cell14.leafLo ⟨81, by decide⟩
  hi := CT755Cell14.leafHi ⟨81, by decide⟩
  cq := ![⟨(54608253 : Int), 12499999⟩, ⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(4608253 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(11455671312249 : Int), 124999999999⟩, ⟨(91645370497993 : Int), 999999999999⟩⟩, ⟨⟨(17874408254541 : Int), 249999999999⟩, ⟨(21620209379401 : Int), 199999999999⟩⟩), (⟨⟨(96874303863063 : Int), 999999999999⟩, ⟨(12109287982883 : Int), 124999999999⟩⟩, ⟨⟨(77400744649073 : Int), 999999999999⟩, ⟨(113041524342497 : Int), 999999999999⟩⟩), (⟨⟨(53953652038631 : Int), 499999999999⟩, ⟨(107907304077263 : Int), 999999999999⟩⟩, ⟨⟨(87250895943711 : Int), 999999999999⟩, ⟨(25040170689087 : Int), 199999999999⟩⟩),
    (⟨⟨(209013402441 : Int), 99999999999⟩, ⟨(2090134024411 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(272067330821 : Int), 124999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(685690524079 : Int), 49999999999⟩, ⟨(13713810481581 : Int), 999999999999⟩⟩, ⟨⟨(3258199981251 : Int), 249999999999⟩, ⟨(897660418211 : Int), 62499999999⟩⟩),
    (⟨⟨(209013402441 : Int), 99999999999⟩, ⟨(2090134024411 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(272067330821 : Int), 124999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2727794393037 : Int), 249999999999⟩, ⟨(10911177572149 : Int), 999999999999⟩⟩, ⟨⟨(4524360599623 : Int), 499999999999⟩, ⟨(2499825887379 : Int), 199999999999⟩⟩),
    (⟨⟨(209013402441 : Int), 99999999999⟩, ⟨(2090134024411 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(272067330821 : Int), 124999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(4328826453697 : Int), 499999999999⟩, ⟨(1731530581479 : Int), 199999999999⟩⟩, ⟨⟨(3725969989 : Int), 624999999⟩, ⟨(1069438196863 : Int), 99999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨81, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2425
namespace L2426
def p : Pmain where
  lo := CT755Cell14.leafLo ⟨82, by decide⟩
  hi := CT755Cell14.leafHi ⟨82, by decide⟩
  cq := ![⟨(54608253 : Int), 12499999⟩, ⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(4608253 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(46026346077861 : Int), 499999999999⟩, ⟨(92052692155723 : Int), 999999999999⟩⟩, ⟨⟨(71597068210147 : Int), 999999999999⟩, ⟨(54362799987547 : Int), 499999999999⟩⟩), (⟨⟨(24326216433109 : Int), 249999999999⟩, ⟨(97304865732437 : Int), 999999999999⟩⟩, ⟨⟨(77507828237039 : Int), 999999999999⟩, ⟨(113705806150753 : Int), 999999999999⟩⟩), (⟨⟨(10838690257459 : Int), 99999999999⟩, ⟨(108386902574591 : Int), 999999999999⟩⟩, ⟨⟨(17475393406011 : Int), 199999999999⟩, ⟨(6296964930039 : Int), 49999999999⟩⟩),
    (⟨⟨(209013402441 : Int), 99999999999⟩, ⟨(2090134024411 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(272067330821 : Int), 124999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(6729512682827 : Int), 499999999999⟩, ⟨(2691805073131 : Int), 199999999999⟩⟩, ⟨⟨(12716154803043 : Int), 999999999999⟩, ⟨(442593270771 : Int), 31249999999⟩⟩),
    (⟨⟨(209013402441 : Int), 99999999999⟩, ⟨(2090134024411 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(272067330821 : Int), 124999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2727794393037 : Int), 249999999999⟩, ⟨(10911177572149 : Int), 999999999999⟩⟩, ⟨⟨(4524360599623 : Int), 499999999999⟩, ⟨(2499825887379 : Int), 199999999999⟩⟩),
    (⟨⟨(209013402441 : Int), 99999999999⟩, ⟨(2090134024411 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(272067330821 : Int), 124999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(4328826453697 : Int), 499999999999⟩, ⟨(1731530581479 : Int), 199999999999⟩⟩, ⟨⟨(3725969989 : Int), 624999999⟩, ⟨(1069438196863 : Int), 99999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨82, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2426
namespace L2428
def p : Pmain where
  lo := CT755Cell14.leafLo ⟨84, by decide⟩
  hi := CT755Cell14.leafHi ⟨84, by decide⟩
  cq := ![⟨(63824759 : Int), 12499999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(4608253 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(48422970513961 : Int), 499999999999⟩, ⟨(96845941027923 : Int), 999999999999⟩⟩, ⟨⟨(19112966452847 : Int), 249999999999⟩, ⟨(113637074940907 : Int), 999999999999⟩⟩), (⟨⟨(88810178709683 : Int), 999999999999⟩, ⟨(22202544677421 : Int), 249999999999⟩⟩, ⟨⟨(3512992455799 : Int), 49999999999⟩, ⟨(104105952217401 : Int), 999999999999⟩⟩), (⟨⟨(20045910891861 : Int), 199999999999⟩, ⟨(50114777229653 : Int), 499999999999⟩⟩, ⟨⟨(80512704550517 : Int), 999999999999⟩, ⟨(11666032564751 : Int), 99999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(12543587309089 : Int), 999999999999⟩, ⟨(1254358730909 : Int), 99999999999⟩⟩, ⟨⟨(465124921197 : Int), 39999999999⟩, ⟨(13396638382909 : Int), 999999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(11117397266219 : Int), 999999999999⟩, ⟨(555869863311 : Int), 49999999999⟩⟩, ⟨⟨(4675738750919 : Int), 499999999999⟩, ⟨(3159736069699 : Int), 249999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(1816331187741 : Int), 199999999999⟩, ⟨(4540827969353 : Int), 499999999999⟩⟩, ⟨⟨(1323184288909 : Int), 199999999999⟩, ⟨(11008293810471 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨84, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2428
namespace L2429
def p : Pmain where
  lo := CT755Cell14.leafLo ⟨85, by decide⟩
  hi := CT755Cell14.leafHi ⟨85, by decide⟩
  cq := ![⟨(63824759 : Int), 12499999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(4608253 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(48455162960707 : Int), 499999999999⟩, ⟨(19382065184283 : Int), 199999999999⟩⟩, ⟨⟨(19029830228947 : Int), 249999999999⟩, ⟨(56984803947431 : Int), 499999999999⟩⟩), (⟨⟨(88869221286341 : Int), 999999999999⟩, ⟨(44434610643171 : Int), 499999999999⟩⟩, ⟨⟨(13988404308581 : Int), 199999999999⟩, ⟨(104420259559979 : Int), 999999999999⟩⟩), (⟨⟨(3134255901213 : Int), 31249999999⟩, ⟨(100296188838817 : Int), 999999999999⟩⟩, ⟨⟨(80167494182961 : Int), 999999999999⟩, ⟨(29253016796999 : Int), 249999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(6105694792111 : Int), 499999999999⟩, ⟨(12211389584223 : Int), 999999999999⟩⟩, ⟨⟨(11208229534757 : Int), 999999999999⟩, ⟨(3284543935727 : Int), 249999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(11117397266219 : Int), 999999999999⟩, ⟨(555869863311 : Int), 49999999999⟩⟩, ⟨⟨(4675738750919 : Int), 499999999999⟩, ⟨(3159736069699 : Int), 249999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(1816331187741 : Int), 199999999999⟩, ⟨(4540827969353 : Int), 499999999999⟩⟩, ⟨⟨(1323184288909 : Int), 199999999999⟩, ⟨(11008293810471 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨85, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2429
namespace L2430
def p : Pmain where
  lo := CT755Cell14.leafLo ⟨86, by decide⟩
  hi := CT755Cell14.leafHi ⟨86, by decide⟩
  cq := ![⟨(63824759 : Int), 12499999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(4608253 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(102659007718439 : Int), 999999999999⟩, ⟨(2566475192961 : Int), 24999999999⟩⟩, ⟨⟨(10284594851233 : Int), 124999999999⟩, ⟨(119617217369461 : Int), 999999999999⟩⟩), (⟨⟨(47070453985287 : Int), 499999999999⟩, ⟨(3765636318823 : Int), 39999999999⟩⟩, ⟨⟨(75641822837237 : Int), 999999999999⟩, ⟨(54779867982929 : Int), 499999999999⟩⟩), (⟨⟨(55903876938509 : Int), 499999999999⟩, ⟨(111807753877019 : Int), 999999999999⟩⟩, ⟨⟨(45805722041393 : Int), 499999999999⟩, ⟨(64438519084307 : Int), 499999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(258504568893 : Int), 19999999999⟩, ⟨(12925228444651 : Int), 999999999999⟩⟩, ⟨⟨(11908873327921 : Int), 999999999999⟩, ⟨(13867292336729 : Int), 999999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(11117397266219 : Int), 999999999999⟩, ⟨(555869863311 : Int), 49999999999⟩⟩, ⟨⟨(4675738750919 : Int), 499999999999⟩, ⟨(3159736069699 : Int), 249999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(5016537680019 : Int), 499999999999⟩, ⟨(10033075360039 : Int), 999999999999⟩⟩, ⟨⟨(2014342949331 : Int), 249999999999⟩, ⟨(2335842135763 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨86, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2430
namespace L2431
def p : Pmain where
  lo := CT755Cell14.leafLo ⟨87, by decide⟩
  hi := CT755Cell14.leafHi ⟨87, by decide⟩
  cq := ![⟨(63824759 : Int), 12499999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(4608253 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(25836558892653 : Int), 249999999999⟩, ⟨(103346235570613 : Int), 999999999999⟩⟩, ⟨⟨(83078890211751 : Int), 999999999999⟩, ⟨(120244695577049 : Int), 999999999999⟩⟩), (⟨⟨(50523947983459 : Int), 499999999999⟩, ⟨(101047895966919 : Int), 999999999999⟩⟩, ⟨⟨(16417174684299 : Int), 199999999999⟩, ⟨(116975484368789 : Int), 999999999999⟩⟩), (⟨⟨(13369619620019 : Int), 124999999999⟩, ⟨(106956956960153 : Int), 999999999999⟩⟩, ⟨⟨(87484723219293 : Int), 999999999999⟩, ⟨(61696848557271 : Int), 499999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(13098983809967 : Int), 999999999999⟩, ⟨(818686488123 : Int), 62499999999⟩⟩, ⟨⟨(12086050894367 : Int), 999999999999⟩, ⟨(14039021600039 : Int), 999999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(5988291139603 : Int), 499999999999⟩, ⟨(11976582279207 : Int), 999999999999⟩⟩, ⟨⟨(655232434583 : Int), 62499999999⟩, ⟨(13302957681991 : Int), 999999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(1816331187741 : Int), 199999999999⟩, ⟨(4540827969353 : Int), 499999999999⟩⟩, ⟨⟨(1323184288909 : Int), 199999999999⟩, ⟨(11008293810471 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨87, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2431
namespace L2432
def p : Pmain where
  lo := CT755Cell14.leafLo ⟨88, by decide⟩
  hi := CT755Cell14.leafHi ⟨88, by decide⟩
  cq := ![⟨(63824759 : Int), 12499999⟩, ⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(4608253 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(27298907925469 : Int), 249999999999⟩, ⟨(109195631701877 : Int), 999999999999⟩⟩, ⟨⟨(4479893633057 : Int), 49999999999⟩, ⟨(125775964238569 : Int), 999999999999⟩⟩), (⟨⟨(106767206094449 : Int), 999999999999⟩, ⟨(2135344121889 : Int), 19999999999⟩⟩, ⟨⟨(3540412215481 : Int), 39999999999⟩, ⟨(122329058014541 : Int), 999999999999⟩⟩), (⟨⟨(59463453744137 : Int), 499999999999⟩, ⟨(4757076299531 : Int), 39999999999⟩⟩, ⟨⟨(19934847283741 : Int), 199999999999⟩, ⟨(135470532750843 : Int), 999999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(6796330003701 : Int), 499999999999⟩, ⟨(13592660007403 : Int), 999999999999⟩⟩, ⟨⟨(12714825301459 : Int), 999999999999⟩, ⟨(14417143604303 : Int), 999999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(5988291139603 : Int), 499999999999⟩, ⟨(11976582279207 : Int), 999999999999⟩⟩, ⟨⟨(655232434583 : Int), 62499999999⟩, ⟨(13302957681991 : Int), 999999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(5016537680019 : Int), 499999999999⟩, ⟨(10033075360039 : Int), 999999999999⟩⟩, ⟨⟨(2014342949331 : Int), 249999999999⟩, ⟨(2335842135763 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨88, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2432
namespace L2434
def p : Pmain where
  lo := CT755Cell14.leafLo ⟨90, by decide⟩
  hi := CT755Cell14.leafHi ⟨90, by decide⟩
  cq := ![⟨(63824759 : Int), 12499999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(4608253 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(101803210607811 : Int), 999999999999⟩, ⟨(25450802651953 : Int), 249999999999⟩⟩, ⟨⟨(5041747821587 : Int), 62499999999⟩, ⟨(1863274978987 : Int), 15624999999⟩⟩), (⟨⟨(46678060181647 : Int), 499999999999⟩, ⟨(18671224072659 : Int), 199999999999⟩⟩, ⟨⟨(3707658096417 : Int), 49999999999⟩, ⟨(5461693646343 : Int), 49999999999⟩⟩), (⟨⟨(110875690000303 : Int), 999999999999⟩, ⟨(6929730625019 : Int), 62499999999⟩⟩, ⟨⟨(89882416832393 : Int), 999999999999⟩, ⟨(4015106777171 : Int), 31249999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(258504568893 : Int), 19999999999⟩, ⟨(12925228444651 : Int), 999999999999⟩⟩, ⟨⟨(11908873327921 : Int), 999999999999⟩, ⟨(13867292336729 : Int), 999999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(11117397266219 : Int), 999999999999⟩, ⟨(555869863311 : Int), 49999999999⟩⟩, ⟨⟨(4675738750919 : Int), 499999999999⟩, ⟨(3159736069699 : Int), 249999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(1065576200907 : Int), 124999999999⟩, ⟨(8524609607257 : Int), 999999999999⟩⟩, ⟨⟨(2926847766359 : Int), 499999999999⟩, ⟨(5269539508403 : Int), 499999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨90, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2434
namespace L2436
def p : Pmain where
  lo := CT755Cell14.leafLo ⟨92, by decide⟩
  hi := CT755Cell14.leafHi ⟨92, by decide⟩
  cq := ![⟨(63824759 : Int), 12499999⟩, ⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(4608253 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(27062995936129 : Int), 249999999999⟩, ⟨(108251983744517 : Int), 999999999999⟩⟩, ⟨⟨(87932371713541 : Int), 999999999999⟩, ⟨(125319120544623 : Int), 999999999999⟩⟩), (⟨⟨(105844544131019 : Int), 999999999999⟩, ⟨(5292227206551 : Int), 49999999999⟩⟩, ⟨⟨(1737496075681 : Int), 19999999999⟩, ⟨(3047427553701 : Int), 24999999999⟩⟩), (⟨⟨(117899163689577 : Int), 999999999999⟩, ⟨(58949581844789 : Int), 499999999999⟩⟩, ⟨⟨(4894106539597 : Int), 49999999999⟩, ⟨(67489840103961 : Int), 499999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(6796330003701 : Int), 499999999999⟩, ⟨(13592660007403 : Int), 999999999999⟩⟩, ⟨⟨(12714825301459 : Int), 999999999999⟩, ⟨(14417143604303 : Int), 999999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(5988291139603 : Int), 499999999999⟩, ⟨(11976582279207 : Int), 999999999999⟩⟩, ⟨⟨(655232434583 : Int), 62499999999⟩, ⟨(13302957681991 : Int), 999999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(1065576200907 : Int), 124999999999⟩, ⟨(8524609607257 : Int), 999999999999⟩⟩, ⟨⟨(2926847766359 : Int), 499999999999⟩, ⟨(5269539508403 : Int), 499999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨92, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2436
namespace L2439
def p : Pmain where
  lo := CT755Cell14.leafLo ⟨95, by decide⟩
  hi := CT755Cell14.leafHi ⟨95, by decide⟩
  cq := ![⟨(54608253 : Int), 12499999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(12348983 : Int), 1279999⟩]
  wq := ![⟨(4608253 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(43347862372523 : Int), 499999999999⟩, ⟨(86695724745047 : Int), 999999999999⟩⟩, ⟨⟨(66588624870137 : Int), 999999999999⟩, ⟨(25736953510519 : Int), 249999999999⟩⟩), (⟨⟨(8594971724957 : Int), 99999999999⟩, ⟨(85949717249571 : Int), 999999999999⟩⟩, ⟨⟨(33512875278507 : Int), 499999999999⟩, ⟨(101401462281523 : Int), 999999999999⟩⟩), (⟨⟨(25519843177641 : Int), 249999999999⟩, ⟨(20415874542113 : Int), 199999999999⟩⟩, ⟨⟨(81331368978119 : Int), 999999999999⟩, ⟨(119271141044721 : Int), 999999999999⟩⟩),
    (⟨⟨(209013402441 : Int), 99999999999⟩, ⟨(2090134024411 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(272067330821 : Int), 124999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(12434826588659 : Int), 999999999999⟩, ⟨(621741329433 : Int), 49999999999⟩⟩, ⟨⟨(717960102623 : Int), 62499999999⟩, ⟨(13315042136121 : Int), 999999999999⟩⟩),
    (⟨⟨(209013402441 : Int), 99999999999⟩, ⟨(2090134024411 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(272067330821 : Int), 124999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2147334601007 : Int), 199999999999⟩, ⟨(2684168251259 : Int), 249999999999⟩⟩, ⟨⟨(9212377207387 : Int), 999999999999⟩, ⟨(3017494828319 : Int), 249999999999⟩⟩),
    (⟨⟨(209013402441 : Int), 99999999999⟩, ⟨(2090134024411 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(272067330821 : Int), 124999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(4328826453697 : Int), 499999999999⟩, ⟨(1731530581479 : Int), 199999999999⟩⟩, ⟨⟨(3725969989 : Int), 624999999⟩, ⟨(1069438196863 : Int), 99999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨95, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2439
namespace L2442
def p : Pmain where
  lo := CT755Cell14.leafLo ⟨98, by decide⟩
  hi := CT755Cell14.leafHi ⟨98, by decide⟩
  cq := ![⟨(54608253 : Int), 12499999⟩, ⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(4608253 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(92845885491297 : Int), 999999999999⟩, ⟨(46422942745649 : Int), 499999999999⟩⟩, ⟨⟨(72673202435469 : Int), 999999999999⟩, ⟨(109358687597737 : Int), 999999999999⟩⟩), (⟨⟨(98143315637707 : Int), 999999999999⟩, ⟨(24535828909427 : Int), 249999999999⟩⟩, ⟨⟨(19661486569749 : Int), 249999999999⟩, ⟨(2287272256869 : Int), 19999999999⟩⟩), (⟨⟨(21864168683243 : Int), 199999999999⟩, ⟨(13665105427027 : Int), 124999999999⟩⟩, ⟨⟨(88693190668181 : Int), 999999999999⟩, ⟨(126631795136779 : Int), 999999999999⟩⟩),
    (⟨⟨(209013402441 : Int), 99999999999⟩, ⟨(2090134024411 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(272067330821 : Int), 124999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2595836160691 : Int), 199999999999⟩, ⟨(101399850027 : Int), 7812499999⟩⟩, ⟨⟨(1190285744677 : Int), 99999999999⟩, ⟨(1397283984233 : Int), 99999999999⟩⟩),
    (⟨⟨(209013402441 : Int), 99999999999⟩, ⟨(2090134024411 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(272067330821 : Int), 124999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(1181011613021 : Int), 99999999999⟩, ⟨(11810116130211 : Int), 999999999999⟩⟩, ⟨⟨(5161891942041 : Int), 499999999999⟩, ⟨(13129248734519 : Int), 999999999999⟩⟩),
    (⟨⟨(209013402441 : Int), 99999999999⟩, ⟨(2090134024411 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(272067330821 : Int), 124999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(4328826453697 : Int), 499999999999⟩, ⟨(1731530581479 : Int), 199999999999⟩⟩, ⟨⟨(3725969989 : Int), 624999999⟩, ⟨(1069438196863 : Int), 99999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨98, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2442
namespace L2444
def p : Pmain where
  lo := CT755Cell14.leafLo ⟨100, by decide⟩
  hi := CT755Cell14.leafHi ⟨100, by decide⟩
  cq := ![⟨(63824759 : Int), 12499999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(4608253 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(48626898272189 : Int), 499999999999⟩, ⟨(97253796544379 : Int), 999999999999⟩⟩, ⟨⟨(15466409655207 : Int), 199999999999⟩, ⟨(113738103527463 : Int), 999999999999⟩⟩), (⟨⟨(2229604813487 : Int), 24999999999⟩, ⟨(89184192539481 : Int), 999999999999⟩⟩, ⟨⟨(71039674661811 : Int), 999999999999⟩, ⟨(104216145686657 : Int), 999999999999⟩⟩), (⟨⟨(12581457459209 : Int), 124999999999⟩, ⟨(100651659673673 : Int), 999999999999⟩⟩, ⟨⟨(2544394360587 : Int), 31249999999⟩, ⟨(116756995096869 : Int), 999999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(5909041521937 : Int), 499999999999⟩, ⟨(94544664351 : Int), 7999999999⟩⟩, ⟨⟨(85718860157 : Int), 7999999999⟩, ⟨(801673060109 : Int), 62499999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2995333980663 : Int), 249999999999⟩, ⟨(11981335922653 : Int), 999999999999⟩⟩, ⟨⟨(10567976690423 : Int), 999999999999⟩, ⟨(3311180771771 : Int), 249999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(1816331187741 : Int), 199999999999⟩, ⟨(4540827969353 : Int), 499999999999⟩⟩, ⟨⟨(1323184288909 : Int), 199999999999⟩, ⟨(11008293810471 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨100, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2444
namespace L2446
def p : Pmain where
  lo := CT755Cell14.leafLo ⟨102, by decide⟩
  hi := CT755Cell14.leafHi ⟨102, by decide⟩
  cq := ![⟨(63824759 : Int), 12499999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(4608253 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(25844724259327 : Int), 249999999999⟩, ⟨(103378897037309 : Int), 999999999999⟩⟩, ⟨⟨(41985423093297 : Int), 499999999999⟩, ⟨(29919986731289 : Int), 249999999999⟩⟩), (⟨⟨(23700266173381 : Int), 249999999999⟩, ⟨(3792042587741 : Int), 39999999999⟩⟩, ⟨⟨(602864368209 : Int), 7812499999⟩, ⟨(5481740950491 : Int), 49999999999⟩⟩), (⟨⟨(112591798156927 : Int), 999999999999⟩, ⟨(879623423101 : Int), 7812499999⟩⟩, ⟨⟨(93433548116247 : Int), 999999999999⟩, ⟨(6446704218209 : Int), 49999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(3060490892677 : Int), 249999999999⟩, ⟨(12241963570709 : Int), 999999999999⟩⟩, ⟨⟨(10991026714867 : Int), 999999999999⟩, ⟨(13376422387403 : Int), 999999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2995333980663 : Int), 249999999999⟩, ⟨(11981335922653 : Int), 999999999999⟩⟩, ⟨⟨(10567976690423 : Int), 999999999999⟩, ⟨(3311180771771 : Int), 249999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(5016537680019 : Int), 499999999999⟩, ⟨(10033075360039 : Int), 999999999999⟩⟩, ⟨⟨(2014342949331 : Int), 249999999999⟩, ⟨(2335842135763 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨102, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2446
namespace L2447
def p : Pmain where
  lo := CT755Cell14.leafLo ⟨103, by decide⟩
  hi := CT755Cell14.leafHi ⟨103, by decide⟩
  cq := ![⟨(63824759 : Int), 12499999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(4608253 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3236577938241 : Int), 31249999999⟩, ⟨(103570494023713 : Int), 999999999999⟩⟩, ⟨⟨(83478406124099 : Int), 999999999999⟩, ⟨(120353854012291 : Int), 999999999999⟩⟩), (⟨⟨(25316791771771 : Int), 249999999999⟩, ⟨(20253433417417 : Int), 199999999999⟩⟩, ⟨⟨(41224340814979 : Int), 499999999999⟩, ⟨(117099501097011 : Int), 999999999999⟩⟩), (⟨⟨(1674828915283 : Int), 15624999999⟩, ⟨(107189050578113 : Int), 999999999999⟩⟩, ⟨⟨(87852181371031 : Int), 999999999999⟩, ⟨(30883834116761 : Int), 249999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(12403489433247 : Int), 999999999999⟩, ⟨(387609044789 : Int), 31249999999⟩⟩, ⟨⟨(11158542112409 : Int), 999999999999⟩, ⟨(1691800253091 : Int), 124999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(12730366675531 : Int), 999999999999⟩, ⟨(3182591668883 : Int), 249999999999⟩⟩, ⟨⟨(11516878276551 : Int), 999999999999⟩, ⟨(6918923076427 : Int), 499999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(1816331187741 : Int), 199999999999⟩, ⟨(4540827969353 : Int), 499999999999⟩⟩, ⟨⟨(1323184288909 : Int), 199999999999⟩, ⟨(11008293810471 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨103, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2447
namespace L2448
def p : Pmain where
  lo := CT755Cell14.leafLo ⟨104, by decide⟩
  hi := CT755Cell14.leafHi ⟨104, by decide⟩
  cq := ![⟨(63824759 : Int), 12499999⟩, ⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(4608253 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(54895664414667 : Int), 499999999999⟩, ⟨(21958265765867 : Int), 199999999999⟩⟩, ⟨⟨(11295539717227 : Int), 124999999999⟩, ⟨(126263858059229 : Int), 999999999999⟩⟩), (⟨⟨(107349655382813 : Int), 999999999999⟩, ⟨(53674827691407 : Int), 499999999999⟩⟩, ⟨⟨(44616667875027 : Int), 499999999999⟩, ⟨(2456445302671 : Int), 19999999999⟩⟩), (⟨⟨(29893922960099 : Int), 249999999999⟩, ⟨(119575691840397 : Int), 999999999999⟩⟩, ⟨⟨(100470790260491 : Int), 999999999999⟩, ⟨(136023205603497 : Int), 999999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2595836160691 : Int), 199999999999⟩, ⟨(101399850027 : Int), 7812499999⟩⟩, ⟨⟨(1190285744677 : Int), 99999999999⟩, ⟨(1397283984233 : Int), 99999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(12730366675531 : Int), 999999999999⟩, ⟨(3182591668883 : Int), 249999999999⟩⟩, ⟨⟨(11516878276551 : Int), 999999999999⟩, ⟨(6918923076427 : Int), 499999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(5016537680019 : Int), 499999999999⟩, ⟨(10033075360039 : Int), 999999999999⟩⟩, ⟨⟨(2014342949331 : Int), 249999999999⟩, ⟨(2335842135763 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨104, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2448
namespace L2450
def p : Pmain where
  lo := CT755Cell14.leafLo ⟨106, by decide⟩
  hi := CT755Cell14.leafHi ⟨106, by decide⟩
  cq := ![⟨(63824759 : Int), 12499999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(4608253 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(25620539919399 : Int), 249999999999⟩, ⟨(102482159677597 : Int), 999999999999⟩⟩, ⟨⟨(82265817198729 : Int), 999999999999⟩, ⟨(59660542708297 : Int), 499999999999⟩⟩), (⟨⟨(46989366920899 : Int), 499999999999⟩, ⟨(93978733841799 : Int), 999999999999⟩⟩, ⟨⟨(15117922676791 : Int), 199999999999⟩, ⟨(10931703973983 : Int), 99999999999⟩⟩), (⟨⟨(111615145525703 : Int), 999999999999⟩, ⟨(13951893190713 : Int), 124999999999⟩⟩, ⟨⟨(45799126143743 : Int), 499999999999⟩, ⟨(128552096829753 : Int), 999999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(3060490892677 : Int), 249999999999⟩, ⟨(12241963570709 : Int), 999999999999⟩⟩, ⟨⟨(10991026714867 : Int), 999999999999⟩, ⟨(13376422387403 : Int), 999999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2995333980663 : Int), 249999999999⟩, ⟨(11981335922653 : Int), 999999999999⟩⟩, ⟨⟨(10567976690423 : Int), 999999999999⟩, ⟨(3311180771771 : Int), 249999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(1065576200907 : Int), 124999999999⟩, ⟨(8524609607257 : Int), 999999999999⟩⟩, ⟨⟨(2926847766359 : Int), 499999999999⟩, ⟨(5269539508403 : Int), 499999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨106, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2450
namespace L2452
def p : Pmain where
  lo := CT755Cell14.leafLo ⟨108, by decide⟩
  hi := CT755Cell14.leafHi ⟨108, by decide⟩
  cq := ![⟨(63824759 : Int), 12499999⟩, ⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(4608253 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(108808624488927 : Int), 999999999999⟩, ⟨(3400269515279 : Int), 31249999999⟩⟩, ⟨⟨(22138234982049 : Int), 249999999999⟩, ⟨(125845184081149 : Int), 999999999999⟩⟩), (⟨⟨(53194402809903 : Int), 499999999999⟩, ⟨(106388805619807 : Int), 999999999999⟩⟩, ⟨⟨(43728096967009 : Int), 499999999999⟩, ⟨(122427815732347 : Int), 999999999999⟩⟩), (⟨⟨(59252705519623 : Int), 499999999999⟩, ⟨(118505411039247 : Int), 999999999999⟩⟩, ⟨⟨(49258944107459 : Int), 499999999999⟩, ⟨(135577618332949 : Int), 999999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2595836160691 : Int), 199999999999⟩, ⟨(101399850027 : Int), 7812499999⟩⟩, ⟨⟨(1190285744677 : Int), 99999999999⟩, ⟨(1397283984233 : Int), 99999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(12730366675531 : Int), 999999999999⟩, ⟨(3182591668883 : Int), 249999999999⟩⟩, ⟨⟨(11516878276551 : Int), 999999999999⟩, ⟨(6918923076427 : Int), 499999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(1065576200907 : Int), 124999999999⟩, ⟨(8524609607257 : Int), 999999999999⟩⟩, ⟨⟨(2926847766359 : Int), 499999999999⟩, ⟨(5269539508403 : Int), 499999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨108, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2452
end

end P2LmainB40
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
