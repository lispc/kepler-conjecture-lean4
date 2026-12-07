/-
P2LmainB26 — lane `t11-222-srccompact-w1` (2026-12-07).

Branch `main` leaf batch 26: 25 leaves (global indices 1796–1849), cells [10].
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Templates
import Kepler.Text.TaylorCert.PackedToNLI6LeafKitK
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT10

namespace Kepler.Text.TaylorSecond.NLI6.T11Pilot755
namespace P2LmainB26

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

namespace L1796
def p : Pmain where
  lo := CT755Cell10.leafLo ⟨54, by decide⟩
  hi := CT755Cell10.leafHi ⟨54, by decide⟩
  cq := ![⟨(139452933 : Int), 24999999⟩, ⟨(44407 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15810391343 : Int), 1279999999⟩, ⟨(145098877 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 1279999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(97322637621061 : Int), 999999999999⟩, ⟨(48661318810531 : Int), 499999999999⟩⟩, ⟨⟨(79462165794953 : Int), 999999999999⟩, ⟨(112379516791169 : Int), 999999999999⟩⟩), (⟨⟨(17367038275861 : Int), 199999999999⟩, ⟨(43417595689653 : Int), 499999999999⟩⟩, ⟨⟨(35840025334181 : Int), 499999999999⟩, ⟨(99712944294823 : Int), 999999999999⟩⟩), (⟨⟨(91042095847471 : Int), 999999999999⟩, ⟨(5690130990467 : Int), 62499999999⟩⟩, ⟨⟨(1835620255807 : Int), 24999999999⟩, ⟨(52882236325051 : Int), 499999999999⟩⟩),
    (⟨⟨(1180901913793 : Int), 499999999999⟩, ⟨(2361803827587 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩), (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(8624293140811 : Int), 999999999999⟩, ⟨(2156073285203 : Int), 249999999999⟩⟩, ⟨⟨(3484181708797 : Int), 499999999999⟩, ⟨(1251241730977 : Int), 124999999999⟩⟩),
    (⟨⟨(1180901913793 : Int), 499999999999⟩, ⟨(2361803827587 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩), (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(208418982787 : Int), 19999999999⟩, ⟨(10420949139351 : Int), 999999999999⟩⟩, ⟨⟨(4579463620921 : Int), 499999999999⟩, ⟨(5772919835501 : Int), 499999999999⟩⟩),
    (⟨⟨(1180901913793 : Int), 499999999999⟩, ⟨(2361803827587 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(4610072983609 : Int), 499999999999⟩, ⟨(9220145967219 : Int), 999999999999⟩⟩, ⟨⟨(1905341739859 : Int), 249999999999⟩, ⟨(2645006486089 : Int), 249999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨54, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1796
namespace L1799
def p : Pmain where
  lo := CT755Cell10.leafLo ⟨57, by decide⟩
  hi := CT755Cell10.leafHi ⟨57, by decide⟩
  cq := ![⟨(152324311 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15810391343 : Int), 1279999999⟩, ⟨(145098877 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 1279999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(13222349499603 : Int), 124999999999⟩, ⟨(4231151839873 : Int), 39999999999⟩⟩, ⟨⟨(8447905744773 : Int), 99999999999⟩, ⟨(987654877951 : Int), 7999999999⟩⟩), (⟨⟨(44399177288559 : Int), 499999999999⟩, ⟨(88798354577119 : Int), 999999999999⟩⟩, ⟨⟨(69092489678693 : Int), 999999999999⟩, ⟨(52432154784081 : Int), 499999999999⟩⟩), (⟨⟨(94679555644197 : Int), 999999999999⟩, ⟨(47339777822099 : Int), 499999999999⟩⟩, ⟨⟨(37159490985983 : Int), 499999999999⟩, ⟨(111378298750771 : Int), 999999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(4136942725633 : Int), 499999999999⟩, ⟨(8273885451267 : Int), 999999999999⟩⟩, ⟨⟨(2986349993297 : Int), 499999999999⟩, ⟨(2515467349613 : Int), 249999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(1360264972841 : Int), 124999999999⟩, ⟨(10882119782729 : Int), 999999999999⟩⟩, ⟨⟨(295458999799 : Int), 31249999999⟩, ⟨(303572414009 : Int), 24999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(5022788467917 : Int), 499999999999⟩, ⟨(2009115387167 : Int), 199999999999⟩⟩, ⟨⟨(4358448549777 : Int), 499999999999⟩, ⟨(11217973832351 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨57, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1799
namespace L1800
def p : Pmain where
  lo := CT755Cell10.leafLo ⟨58, by decide⟩
  hi := CT755Cell10.leafHi ⟨58, by decide⟩
  cq := ![⟨(152324311 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(16215398029 : Int), 1279999999⟩, ⟨(145098877 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 1279999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(105212462904409 : Int), 999999999999⟩, ⟨(10521246290441 : Int), 99999999999⟩⟩, ⟨⟨(83407670862763 : Int), 999999999999⟩, ⟨(61608613728261 : Int), 499999999999⟩⟩), (⟨⟨(44161466855787 : Int), 499999999999⟩, ⟨(3532917348463 : Int), 39999999999⟩⟩, ⟨⟨(68172833742921 : Int), 999999999999⟩, ⟨(10466301150979 : Int), 99999999999⟩⟩), (⟨⟨(11771580899257 : Int), 124999999999⟩, ⟨(94172647194057 : Int), 999999999999⟩⟩, ⟨⟨(73355855508037 : Int), 999999999999⟩, ⟨(111157066449941 : Int), 999999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(4136942725633 : Int), 499999999999⟩, ⟨(8273885451267 : Int), 999999999999⟩⟩, ⟨⟨(2986349993297 : Int), 499999999999⟩, ⟨(2515467349613 : Int), 249999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(1360264972841 : Int), 124999999999⟩, ⟨(10882119782729 : Int), 999999999999⟩⟩, ⟨⟨(295458999799 : Int), 31249999999⟩, ⟨(303572414009 : Int), 24999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(4680158188643 : Int), 499999999999⟩, ⟨(9360316377287 : Int), 999999999999⟩⟩, ⟨⟨(1965809407613 : Int), 249999999999⟩, ⟨(10648968932851 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨58, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1800
namespace L1803
def p : Pmain where
  lo := CT755Cell10.leafLo ⟨61, by decide⟩
  hi := CT755Cell10.leafHi ⟨61, by decide⟩
  cq := ![⟨(139452933 : Int), 24999999⟩, ⟨(44407 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15810391343 : Int), 1279999999⟩, ⟨(152418879 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 1279999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(24001118073441 : Int), 249999999999⟩, ⟨(19200894458753 : Int), 199999999999⟩⟩, ⟨⟨(77190937229141 : Int), 999999999999⟩, ⟨(111692777790219 : Int), 999999999999⟩⟩), (⟨⟨(21414767747453 : Int), 249999999999⟩, ⟨(85659070989813 : Int), 999999999999⟩⟩, ⟨⟨(4353883830893 : Int), 62499999999⟩, ⟨(24776676224791 : Int), 249999999999⟩⟩), (⟨⟨(44904497977063 : Int), 499999999999⟩, ⟨(89808995954127 : Int), 999999999999⟩⟩, ⟨⟨(71254943547291 : Int), 999999999999⟩, ⟨(26284554077263 : Int), 249999999999⟩⟩),
    (⟨⟨(1180901913793 : Int), 499999999999⟩, ⟨(2361803827587 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩), (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(8624293140811 : Int), 999999999999⟩, ⟨(2156073285203 : Int), 249999999999⟩⟩, ⟨⟨(3484181708797 : Int), 499999999999⟩, ⟨(1251241730977 : Int), 124999999999⟩⟩),
    (⟨⟨(1180901913793 : Int), 499999999999⟩, ⟨(2361803827587 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩), (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(9332567551423 : Int), 999999999999⟩, ⟨(145821367991 : Int), 15624999999⟩⟩, ⟨⟨(970899610439 : Int), 124999999999⟩, ⟨(10670721005469 : Int), 999999999999⟩⟩),
    (⟨⟨(1180901913793 : Int), 499999999999⟩, ⟨(2361803827587 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(4610072983609 : Int), 499999999999⟩, ⟨(9220145967219 : Int), 999999999999⟩⟩, ⟨⟨(1905341739859 : Int), 249999999999⟩, ⟨(2645006486089 : Int), 249999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨61, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1803
namespace L1806
def p : Pmain where
  lo := CT755Cell10.leafLo ⟨64, by decide⟩
  hi := CT755Cell10.leafHi ⟨64, by decide⟩
  cq := ![⟨(152324311 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15810391343 : Int), 1279999999⟩, ⟨(152418879 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 1279999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(52379463553589 : Int), 499999999999⟩, ⟨(104758927107179 : Int), 999999999999⟩⟩, ⟨⟨(41181786424943 : Int), 499999999999⟩, ⟨(123146690920609 : Int), 999999999999⟩⟩), (⟨⟨(17588440607059 : Int), 199999999999⟩, ⟨(2748193844853 : Int), 31249999999⟩⟩, ⟨⟨(2102991782443 : Int), 31249999999⟩, ⟨(52294707968137 : Int), 499999999999⟩⟩), (⟨⟨(11720837544521 : Int), 124999999999⟩, ⟨(93766700356169 : Int), 999999999999⟩⟩, ⟨⟨(18092341596341 : Int), 249999999999⟩, ⟨(111117338882589 : Int), 999999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(4136942725633 : Int), 499999999999⟩, ⟨(8273885451267 : Int), 999999999999⟩⟩, ⟨⟨(2986349993297 : Int), 499999999999⟩, ⟨(2515467349613 : Int), 249999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(9889840014079 : Int), 999999999999⟩, ⟨(7726437511 : Int), 781249999⟩⟩, ⟨⟨(8158559077049 : Int), 999999999999⟩, ⟨(2272054442961 : Int), 199999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(5022788467917 : Int), 499999999999⟩, ⟨(2009115387167 : Int), 199999999999⟩⟩, ⟨⟨(4358448549777 : Int), 499999999999⟩, ⟨(11217973832351 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨64, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1806
namespace L1808
def p : Pmain where
  lo := CT755Cell10.leafLo ⟨66, by decide⟩
  hi := CT755Cell10.leafHi ⟨66, by decide⟩
  cq := ![⟨(152324311 : Int), 24999999⟩, ⟨(44407 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(16215398029 : Int), 1279999999⟩, ⟨(152418879 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 1279999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(835477658813 : Int), 7812499999⟩, ⟨(21388228065613 : Int), 199999999999⟩⟩, ⟨⟨(8872879403417 : Int), 99999999999⟩, ⟨(122474552861301 : Int), 999999999999⟩⟩), (⟨⟨(45648438428543 : Int), 499999999999⟩, ⟨(91296876857087 : Int), 999999999999⟩⟩, ⟨⟨(38147523883211 : Int), 499999999999⟩, ⟨(104159997763227 : Int), 999999999999⟩⟩), (⟨⟨(95719936599097 : Int), 999999999999⟩, ⟨(47859968299549 : Int), 499999999999⟩⟩, ⟨⟨(78202599819083 : Int), 999999999999⟩, ⟨(22098837893977 : Int), 199999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(8624293140811 : Int), 999999999999⟩, ⟨(2156073285203 : Int), 249999999999⟩⟩, ⟨⟨(3484181708797 : Int), 499999999999⟩, ⟨(1251241730977 : Int), 124999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(10157404321047 : Int), 999999999999⟩, ⟨(1269675540131 : Int), 124999999999⟩⟩, ⟨⟨(8849116309729 : Int), 999999999999⟩, ⟨(5657713001279 : Int), 499999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(4680158188643 : Int), 499999999999⟩, ⟨(9360316377287 : Int), 999999999999⟩⟩, ⟨⟨(1965809407613 : Int), 249999999999⟩, ⟨(10648968932851 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨66, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1808
namespace L1811
def p : Pmain where
  lo := CT755Cell10.leafLo ⟨69, by decide⟩
  hi := CT755Cell10.leafHi ⟨69, by decide⟩
  cq := ![⟨(152324311 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15810391343 : Int), 1279999999⟩, ⟨(145098877 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 1279999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(26288269537773 : Int), 249999999999⟩, ⟨(105153078151093 : Int), 999999999999⟩⟩, ⟨⟨(41897304188791 : Int), 499999999999⟩, ⟨(30713192702961 : Int), 249999999999⟩⟩), (⟨⟨(47059746805323 : Int), 499999999999⟩, ⟨(94119493610647 : Int), 999999999999⟩⟩, ⟨⟨(14738040106389 : Int), 199999999999⟩, ⟨(27711361050807 : Int), 249999999999⟩⟩), (⟨⟨(88273081864313 : Int), 999999999999⟩, ⟨(44136540932157 : Int), 499999999999⟩⟩, ⟨⟨(34262701034639 : Int), 499999999999⟩, ⟨(52174091355029 : Int), 499999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(4136942725633 : Int), 499999999999⟩, ⟨(8273885451267 : Int), 999999999999⟩⟩, ⟨⟨(2986349993297 : Int), 499999999999⟩, ⟨(2515467349613 : Int), 249999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(11755832256239 : Int), 999999999999⟩, ⟨(146947903203 : Int), 12499999999⟩⟩, ⟨⟨(10555545541523 : Int), 999999999999⟩, ⟨(12844440135503 : Int), 999999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(4472025148069 : Int), 499999999999⟩, ⟨(8944050296139 : Int), 999999999999⟩⟩, ⟨⟨(1817039581223 : Int), 249999999999⟩, ⟨(10352098626077 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨69, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1811
namespace L1816
def p : Pmain where
  lo := CT755Cell10.leafLo ⟨74, by decide⟩
  hi := CT755Cell10.leafHi ⟨74, by decide⟩
  cq := ![⟨(152324311 : Int), 24999999⟩, ⟨(50283 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15810391343 : Int), 1279999999⟩, ⟨(152418879 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 1279999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(106891839293317 : Int), 999999999999⟩, ⟨(53445919646659 : Int), 499999999999⟩⟩, ⟨⟨(3546306692307 : Int), 39999999999⟩, ⟨(12243997975571 : Int), 99999999999⟩⟩), (⟨⟨(97104763219513 : Int), 999999999999⟩, ⟨(48552381609757 : Int), 499999999999⟩⟩, ⟨⟨(81398543206499 : Int), 999999999999⟩, ⟨(55301327388443 : Int), 499999999999⟩⟩), (⟨⟨(89732723439709 : Int), 999999999999⟩, ⟨(8973272343971 : Int), 99999999999⟩⟩, ⟨⟨(72755037894217 : Int), 999999999999⟩, ⟨(25993542194199 : Int), 249999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(280298390113 : Int), 124999999999⟩, ⟨(448477424181 : Int), 199999999999⟩⟩, ⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩),
    (⟨⟨(280298390113 : Int), 124999999999⟩, ⟨(448477424181 : Int), 199999999999⟩⟩, ⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(344091056021 : Int), 39999999999⟩, ⟨(4301138200263 : Int), 499999999999⟩⟩, ⟨⟨(1729041523373 : Int), 249999999999⟩, ⟨(10008244856583 : Int), 999999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(280298390113 : Int), 124999999999⟩, ⟨(448477424181 : Int), 199999999999⟩⟩, ⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(5543063275163 : Int), 499999999999⟩, ⟨(11086126550327 : Int), 999999999999⟩⟩, ⟨⟨(9984062861179 : Int), 999999999999⟩, ⟨(12088130234397 : Int), 999999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(4472025148069 : Int), 499999999999⟩, ⟨(8944050296139 : Int), 999999999999⟩⟩, ⟨⟨(1817039581223 : Int), 249999999999⟩, ⟨(10352098626077 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨74, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1816
namespace L1819
def p : Pmain where
  lo := CT755Cell10.leafLo ⟨77, by decide⟩
  hi := CT755Cell10.leafHi ⟨77, by decide⟩
  cq := ![⟨(139452933 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(145098877 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(104039877793989 : Int), 999999999999⟩, ⟨(10403987779399 : Int), 99999999999⟩⟩, ⟨⟨(10401438143651 : Int), 124999999999⟩, ⟨(121344294276987 : Int), 999999999999⟩⟩), (⟨⟨(48662925489957 : Int), 499999999999⟩, ⟨(19465170195983 : Int), 199999999999⟩⟩, ⟨⟨(19187355055183 : Int), 249999999999⟩, ⟨(11425484249567 : Int), 99999999999⟩⟩), (⟨⟨(48662925489957 : Int), 499999999999⟩, ⟨(19465170195983 : Int), 199999999999⟩⟩, ⟨⟨(19205721526659 : Int), 249999999999⟩, ⟨(114205458311657 : Int), 999999999999⟩⟩),
    (⟨⟨(1180901913793 : Int), 499999999999⟩, ⟨(2361803827587 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(4772482741 : Int), 499999999⟩, ⟨(9544965482001 : Int), 999999999999⟩⟩, ⟨⟨(1948054706963 : Int), 249999999999⟩, ⟨(275560857439 : Int), 24999999999⟩⟩),
    (⟨⟨(1180901913793 : Int), 499999999999⟩, ⟨(2361803827587 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2783078495453 : Int), 249999999999⟩, ⟨(11132313981813 : Int), 999999999999⟩⟩, ⟨⟨(4875477009833 : Int), 499999999999⟩, ⟨(12360247767973 : Int), 999999999999⟩⟩),
    (⟨⟨(1180901913793 : Int), 499999999999⟩, ⟨(2361803827587 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(8843536724717 : Int), 999999999999⟩, ⟨(4421768362359 : Int), 499999999999⟩⟩, ⟨⟨(6584194237293 : Int), 999999999999⟩, ⟨(2658296797863 : Int), 249999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨77, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1819
namespace L1821
def p : Pmain where
  lo := CT755Cell10.leafLo ⟨79, by decide⟩
  hi := CT755Cell10.leafHi ⟨79, by decide⟩
  cq := ![⟨(152324311 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(145098877 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(22989058224999 : Int), 199999999999⟩, ⟨(28736322781249 : Int), 249999999999⟩⟩, ⟨⟨(93623494301867 : Int), 999999999999⟩, ⟨(132888980800999 : Int), 999999999999⟩⟩), (⟨⟨(25721055398083 : Int), 249999999999⟩, ⟨(102884221592333 : Int), 999999999999⟩⟩, ⟨⟨(41215546601743 : Int), 499999999999⟩, ⟨(119897627076597 : Int), 999999999999⟩⟩), (⟨⟨(25721055398083 : Int), 249999999999⟩, ⟨(102884221592333 : Int), 999999999999⟩⟩, ⟨⟨(82477991115947 : Int), 999999999999⟩, ⟨(14983171334241 : Int), 124999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2283065257009 : Int), 249999999999⟩, ⟨(9132261028037 : Int), 999999999999⟩⟩, ⟨⟨(6602755127079 : Int), 999999999999⟩, ⟨(138744373591 : Int), 12499999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(11755832256239 : Int), 999999999999⟩, ⟨(146947903203 : Int), 12499999999⟩⟩, ⟨⟨(10555545541523 : Int), 999999999999⟩, ⟨(12844440135503 : Int), 999999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(4857074365007 : Int), 499999999999⟩, ⟨(1942829746003 : Int), 199999999999⟩⟩, ⟨⟨(314468631521 : Int), 39999999999⟩, ⟨(704125110859 : Int), 62499999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨79, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1821
namespace L1822
def p : Pmain where
  lo := CT755Cell10.leafLo ⟨80, by decide⟩
  hi := CT755Cell10.leafHi ⟨80, by decide⟩
  cq := ![⟨(139452933 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(152418879 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(103108091269259 : Int), 999999999999⟩, ⟨(5155404563463 : Int), 49999999999⟩⟩, ⟨⟨(1624828602309 : Int), 19999999999⟩, ⟨(121088343795661 : Int), 999999999999⟩⟩), (⟨⟨(96454195626467 : Int), 999999999999⟩, ⟨(24113548906617 : Int), 249999999999⟩⟩, ⟨⟨(18722361143823 : Int), 249999999999⟩, ⟨(114010503021003 : Int), 999999999999⟩⟩), (⟨⟨(96454195626467 : Int), 999999999999⟩, ⟨(24113548906617 : Int), 249999999999⟩⟩, ⟨⟨(14986250516199 : Int), 199999999999⟩, ⟨(890492420729 : Int), 7812499999⟩⟩),
    (⟨⟨(1180901913793 : Int), 499999999999⟩, ⟨(2361803827587 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(4772482741 : Int), 499999999⟩, ⟨(9544965482001 : Int), 999999999999⟩⟩, ⟨⟨(1948054706963 : Int), 249999999999⟩, ⟨(275560857439 : Int), 24999999999⟩⟩),
    (⟨⟨(1180901913793 : Int), 499999999999⟩, ⟨(2361803827587 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(5075416895011 : Int), 499999999999⟩, ⟨(10150833790023 : Int), 999999999999⟩⟩, ⟨⟨(8483788832603 : Int), 999999999999⟩, ⟨(5790167966241 : Int), 499999999999⟩⟩),
    (⟨⟨(1180901913793 : Int), 499999999999⟩, ⟨(2361803827587 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(8843536724717 : Int), 999999999999⟩, ⟨(4421768362359 : Int), 499999999999⟩⟩, ⟨⟨(6584194237293 : Int), 999999999999⟩, ⟨(2658296797863 : Int), 249999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨80, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1822
namespace L1823
def p : Pmain where
  lo := CT755Cell10.leafLo ⟨81, by decide⟩
  hi := CT755Cell10.leafHi ⟨81, by decide⟩
  cq := ![⟨(139452933 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15810391343 : Int), 1279999999⟩, ⟨(152418879 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 1279999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(51200264586779 : Int), 499999999999⟩, ⟨(102400529173559 : Int), 999999999999⟩⟩, ⟨⟨(1261862395979 : Int), 15624999999⟩, ⟨(2404137220767 : Int), 19999999999⟩⟩), (⟨⟨(47896147390447 : Int), 499999999999⟩, ⟨(19158458956179 : Int), 199999999999⟩⟩, ⟨⟨(37251614553557 : Int), 499999999999⟩, ⟨(113144139624607 : Int), 999999999999⟩⟩), (⟨⟨(47896147390447 : Int), 499999999999⟩, ⟨(19158458956179 : Int), 199999999999⟩⟩, ⟨⟨(7449342292503 : Int), 99999999999⟩, ⟨(28287649049201 : Int), 249999999999⟩⟩),
    (⟨⟨(1180901913793 : Int), 499999999999⟩, ⟨(2361803827587 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(1085293497747 : Int), 124999999999⟩, ⟨(8682347981977 : Int), 999999999999⟩⟩, ⟨⟨(660531496573 : Int), 99999999999⟩, ⟨(10350659262277 : Int), 999999999999⟩⟩),
    (⟨⟨(1180901913793 : Int), 499999999999⟩, ⟨(2361803827587 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(5075416895011 : Int), 499999999999⟩, ⟨(10150833790023 : Int), 999999999999⟩⟩, ⟨⟨(8483788832603 : Int), 999999999999⟩, ⟨(5790167966241 : Int), 499999999999⟩⟩),
    (⟨⟨(1180901913793 : Int), 499999999999⟩, ⟨(2361803827587 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(4610072983609 : Int), 499999999999⟩, ⟨(9220145967219 : Int), 999999999999⟩⟩, ⟨⟨(1905341739859 : Int), 249999999999⟩, ⟨(2645006486089 : Int), 249999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨81, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1823
namespace L1825
def p : Pmain where
  lo := CT755Cell10.leafLo ⟨83, by decide⟩
  hi := CT755Cell10.leafHi ⟨83, by decide⟩
  cq := ![⟨(152324311 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(152418879 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(1787043698837 : Int), 15624999999⟩, ⟨(114370796725569 : Int), 999999999999⟩⟩, ⟨⟨(18417644514111 : Int), 199999999999⟩, ⟨(664851817157 : Int), 4999999999⟩⟩), (⟨⟨(51185004095597 : Int), 499999999999⟩, ⟨(20474001638239 : Int), 199999999999⟩⟩, ⟨⟨(40519659332837 : Int), 499999999999⟩, ⟨(119966103480667 : Int), 999999999999⟩⟩), (⟨⟨(51185004095597 : Int), 499999999999⟩, ⟨(20474001638239 : Int), 199999999999⟩⟩, ⟨⟨(16218030177097 : Int), 199999999999⟩, ⟨(59965874844573 : Int), 499999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2283065257009 : Int), 249999999999⟩, ⟨(9132261028037 : Int), 999999999999⟩⟩, ⟨⟨(6602755127079 : Int), 999999999999⟩, ⟨(138744373591 : Int), 12499999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(10873307793523 : Int), 999999999999⟩, ⟨(2718326948381 : Int), 249999999999⟩⟩, ⟨⟨(1181351404421 : Int), 124999999999⟩, ⟨(6065060010809 : Int), 499999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(4857074365007 : Int), 499999999999⟩, ⟨(1942829746003 : Int), 199999999999⟩⟩, ⟨⟨(314468631521 : Int), 39999999999⟩, ⟨(704125110859 : Int), 62499999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨83, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1825
namespace L1829
def p : Pmain where
  lo := CT755Cell10.leafLo ⟨87, by decide⟩
  hi := CT755Cell10.leafHi ⟨87, by decide⟩
  cq := ![⟨(152324311 : Int), 24999999⟩, ⟨(44407 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(3324080943 : Int), 255999999⟩, ⟨(145098877 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 1279999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(107225989754261 : Int), 999999999999⟩, ⟨(53612994877131 : Int), 499999999999⟩⟩, ⟨⟨(22350732336721 : Int), 249999999999⟩, ⟨(1224824149899 : Int), 9999999999⟩⟩), (⟨⟨(22885014019027 : Int), 249999999999⟩, ⟨(91540056076109 : Int), 999999999999⟩⟩, ⟨⟨(76866140579773 : Int), 999999999999⟩, ⟨(52083491062919 : Int), 499999999999⟩⟩), (⟨⟨(95974897121607 : Int), 999999999999⟩, ⟨(11996862140201 : Int), 124999999999⟩⟩, ⟨⟨(39421173726747 : Int), 499999999999⟩, ⟨(55240940440557 : Int), 499999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(8624293140811 : Int), 999999999999⟩, ⟨(2156073285203 : Int), 249999999999⟩⟩, ⟨⟨(3484181708797 : Int), 499999999999⟩, ⟨(1251241730977 : Int), 124999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(694915270109 : Int), 62499999999⟩, ⟨(2223728864349 : Int), 199999999999⟩⟩, ⟨⟨(2007707480889 : Int), 199999999999⟩, ⟨(1512842264407 : Int), 124999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(8574176323579 : Int), 999999999999⟩, ⟨(428708816179 : Int), 49999999999⟩⟩, ⟨⟨(6846589461733 : Int), 999999999999⟩, ⟨(10007857512883 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨87, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1829
namespace L1834
def p : Pmain where
  lo := CT755Cell10.leafLo ⟨92, by decide⟩
  hi := CT755Cell10.leafHi ⟨92, by decide⟩
  cq := ![⟨(152324311 : Int), 24999999⟩, ⟨(44407 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(3324080943 : Int), 255999999⟩, ⟨(152418879 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 1279999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(13279069471657 : Int), 124999999999⟩, ⟨(106232555773257 : Int), 999999999999⟩⟩, ⟨⟨(87531792939019 : Int), 999999999999⟩, ⟨(1221019944027 : Int), 9999999999⟩⟩), (⟨⟨(90691950103503 : Int), 999999999999⟩, ⟨(5668246881469 : Int), 62499999999⟩⟩, ⟨⟨(7527273887683 : Int), 99999999999⟩, ⟨(2076927963039 : Int), 19999999999⟩⟩), (⟨⟨(47542851479711 : Int), 499999999999⟩, ⟨(95085702959423 : Int), 999999999999⟩⟩, ⟨⟨(77130304723087 : Int), 999999999999⟩, ⟨(881217263849 : Int), 7999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(8624293140811 : Int), 999999999999⟩, ⟨(2156073285203 : Int), 249999999999⟩⟩, ⟨⟨(3484181708797 : Int), 499999999999⟩, ⟨(1251241730977 : Int), 124999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(10157404321047 : Int), 999999999999⟩, ⟨(1269675540131 : Int), 124999999999⟩⟩, ⟨⟨(8849116309729 : Int), 999999999999⟩, ⟨(5657713001279 : Int), 499999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(8574176323579 : Int), 999999999999⟩, ⟨(428708816179 : Int), 49999999999⟩⟩, ⟨⟨(6846589461733 : Int), 999999999999⟩, ⟨(10007857512883 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨92, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1834
namespace L1839
def p : Pmain where
  lo := CT755Cell10.leafLo ⟨97, by decide⟩
  hi := CT755Cell10.leafHi ⟨97, by decide⟩
  cq := ![⟨(152324311 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(145098877 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(28418935160087 : Int), 249999999999⟩, ⟨(113675740640349 : Int), 999999999999⟩⟩, ⟨⟨(11407930786253 : Int), 124999999999⟩, ⟨(132345500080401 : Int), 999999999999⟩⟩), (⟨⟨(50873941747627 : Int), 499999999999⟩, ⟨(20349576699051 : Int), 199999999999⟩⟩, ⟨⟨(80289036994053 : Int), 999999999999⟩, ⟨(1492634736909 : Int), 12499999999⟩⟩), (⟨⟨(50873941747627 : Int), 499999999999⟩, ⟨(20349576699051 : Int), 199999999999⟩⟩, ⟨⟨(40176251815921 : Int), 499999999999⟩, ⟨(119368080958113 : Int), 999999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2283065257009 : Int), 249999999999⟩, ⟨(9132261028037 : Int), 999999999999⟩⟩, ⟨⟨(6602755127079 : Int), 999999999999⟩, ⟨(138744373591 : Int), 12499999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(11755832256239 : Int), 999999999999⟩, ⟨(146947903203 : Int), 12499999999⟩⟩, ⟨⟨(10555545541523 : Int), 999999999999⟩, ⟨(12844440135503 : Int), 999999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(8134287887623 : Int), 999999999999⟩, ⟨(1016785985953 : Int), 124999999999⟩⟩, ⟨⟨(55763973869 : Int), 9999999999⟩, ⟨(10061663434087 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨97, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1839
namespace L1841
def p : Pmain where
  lo := CT755Cell10.leafLo ⟨99, by decide⟩
  hi := CT755Cell10.leafHi ⟨99, by decide⟩
  cq := ![⟨(152324311 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(152418879 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(4542250052979 : Int), 39999999999⟩, ⟨(28389062831119 : Int), 249999999999⟩⟩, ⟨⟨(91700221684293 : Int), 999999999999⟩, ⟨(65918726043489 : Int), 499999999999⟩⟩), (⟨⟨(101640932047901 : Int), 999999999999⟩, ⟨(50820466023951 : Int), 499999999999⟩⟩, ⟨⟨(80640705258063 : Int), 999999999999⟩, ⟨(29747725533449 : Int), 249999999999⟩⟩), (⟨⟨(101640932047901 : Int), 999999999999⟩, ⟨(50820466023951 : Int), 499999999999⟩⟩, ⟨⟨(40356004186617 : Int), 499999999999⟩, ⟨(59471274241207 : Int), 499999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(4772482741 : Int), 499999999⟩, ⟨(9544965482001 : Int), 999999999999⟩⟩, ⟨⟨(1948054706963 : Int), 249999999999⟩, ⟨(275560857439 : Int), 24999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(10873307793523 : Int), 999999999999⟩, ⟨(2718326948381 : Int), 249999999999⟩⟩, ⟨⟨(1181351404421 : Int), 124999999999⟩, ⟨(6065060010809 : Int), 499999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(8134287887623 : Int), 999999999999⟩, ⟨(1016785985953 : Int), 124999999999⟩⟩, ⟨⟨(55763973869 : Int), 9999999999⟩, ⟨(10061663434087 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨99, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1841
namespace L1842
def p : Pmain where
  lo := CT755Cell10.leafLo ⟨100, by decide⟩
  hi := CT755Cell10.leafHi ⟨100, by decide⟩
  cq := ![⟨(152324311 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(152418879 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(14052625050149 : Int), 124999999999⟩, ⟨(112421000401193 : Int), 999999999999⟩⟩, ⟨⟨(11214894607039 : Int), 124999999999⟩, ⟨(32813331470801 : Int), 249999999999⟩⟩), (⟨⟨(100624801622629 : Int), 999999999999⟩, ⟨(10062480162263 : Int), 99999999999⟩⟩, ⟨⟨(39427519161231 : Int), 499999999999⟩, ⟨(23691841916027 : Int), 199999999999⟩⟩), (⟨⟨(100624801622629 : Int), 999999999999⟩, ⟨(10062480162263 : Int), 99999999999⟩⟩, ⟨⟨(78934298160473 : Int), 999999999999⟩, ⟨(23681282040549 : Int), 199999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(1085293497747 : Int), 124999999999⟩, ⟨(8682347981977 : Int), 999999999999⟩⟩, ⟨⟨(660531496573 : Int), 99999999999⟩, ⟨(10350659262277 : Int), 999999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(10873307793523 : Int), 999999999999⟩, ⟨(2718326948381 : Int), 249999999999⟩⟩, ⟨⟨(1181351404421 : Int), 124999999999⟩, ⟨(6065060010809 : Int), 499999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(8134287887623 : Int), 999999999999⟩, ⟨(1016785985953 : Int), 124999999999⟩⟩, ⟨⟨(55763973869 : Int), 9999999999⟩, ⟨(10061663434087 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨100, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1842
namespace L1843
def p : Pmain where
  lo := CT755Cell10.leafLo ⟨101, by decide⟩
  hi := CT755Cell10.leafHi ⟨101, by decide⟩
  cq := ![⟨(139452933 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(145098877 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(20945622478423 : Int), 199999999999⟩, ⟨(26182028098029 : Int), 249999999999⟩⟩, ⟨⟨(5256459890787 : Int), 62499999999⟩, ⟨(30478045562613 : Int), 249999999999⟩⟩), (⟨⟨(18376819740551 : Int), 199999999999⟩, ⟨(22971024675689 : Int), 249999999999⟩⟩, ⟨⟨(72183551536917 : Int), 999999999999⟩, ⟨(108050497807057 : Int), 999999999999⟩⟩), (⟨⟨(25924681181471 : Int), 249999999999⟩, ⟨(20739744945177 : Int), 199999999999⟩⟩, ⟨⟨(82698406711087 : Int), 999999999999⟩, ⟨(24222158902127 : Int), 199999999999⟩⟩),
    (⟨⟨(1180901913793 : Int), 499999999999⟩, ⟨(2361803827587 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2103994604017 : Int), 199999999999⟩, ⟨(5259986510043 : Int), 499999999999⟩⟩, ⟨⟨(2164503952521 : Int), 249999999999⟩, ⟨(6049347628443 : Int), 499999999999⟩⟩),
    (⟨⟨(1180901913793 : Int), 499999999999⟩, ⟨(2361803827587 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(1015579453629 : Int), 99999999999⟩, ⟨(10155794536291 : Int), 999999999999⟩⟩, ⟨⟨(530171671943 : Int), 62499999999⟩, ⟨(1158979434173 : Int), 99999999999⟩⟩),
    (⟨⟨(1180901913793 : Int), 499999999999⟩, ⟨(2361803827587 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(9894707680269 : Int), 999999999999⟩, ⟨(989470768027 : Int), 99999999999⟩⟩, ⟨⟨(8100010325901 : Int), 999999999999⟩, ⟨(11410535170459 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨101, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1843
namespace L1844
def p : Pmain where
  lo := CT755Cell10.leafLo ⟨102, by decide⟩
  hi := CT755Cell10.leafHi ⟨102, by decide⟩
  cq := ![⟨(152324311 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(145098877 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(7254491110467 : Int), 62499999999⟩, ⟨(116071857767473 : Int), 999999999999⟩⟩, ⟨⟨(48174142634429 : Int), 499999999999⟩, ⟨(33224953213789 : Int), 249999999999⟩⟩), (⟨⟨(97439093396093 : Int), 999999999999⟩, ⟨(48719546698047 : Int), 499999999999⟩⟩, ⟨⟨(9875025408981 : Int), 124999999999⟩, ⟨(112905809091969 : Int), 999999999999⟩⟩), (⟨⟨(21993598166117 : Int), 199999999999⟩, ⟨(54983995415293 : Int), 499999999999⟩⟩, ⟨⟨(45199156137037 : Int), 499999999999⟩, ⟨(12654668368879 : Int), 99999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2103994604017 : Int), 199999999999⟩, ⟨(5259986510043 : Int), 499999999999⟩⟩, ⟨⟨(2164503952521 : Int), 249999999999⟩, ⟨(6049347628443 : Int), 499999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(1360264972841 : Int), 124999999999⟩, ⟨(10882119782729 : Int), 999999999999⟩⟩, ⟨⟨(295458999799 : Int), 31249999999⟩, ⟨(303572414009 : Int), 24999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2653975275993 : Int), 249999999999⟩, ⟨(10615901103973 : Int), 999999999999⟩⟩, ⟨⟨(9088728044993 : Int), 999999999999⟩, ⟨(11949465888599 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨102, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1844
namespace L1845
def p : Pmain where
  lo := CT755Cell10.leafLo ⟨103, by decide⟩
  hi := CT755Cell10.leafHi ⟨103, by decide⟩
  cq := ![⟨(139452933 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(152418879 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(103777504524359 : Int), 999999999999⟩, ⟨(2594437613109 : Int), 24999999999⟩⟩, ⟨⟨(20824556268157 : Int), 249999999999⟩, ⟨(4833375067649 : Int), 39999999999⟩⟩), (⟨⟨(45525037408961 : Int), 499999999999⟩, ⟨(91050074817923 : Int), 999999999999⟩⟩, ⟨⟨(71455602456353 : Int), 999999999999⟩, ⟨(21423659002419 : Int), 199999999999⟩⟩), (⟨⟨(102757460519463 : Int), 999999999999⟩, ⟨(12844682564933 : Int), 124999999999⟩⟩, ⟨⟨(81850594071439 : Int), 999999999999⟩, ⟨(60038886638101 : Int), 499999999999⟩⟩),
    (⟨⟨(1180901913793 : Int), 499999999999⟩, ⟨(2361803827587 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(10820489088409 : Int), 999999999999⟩, ⟨(1082048908841 : Int), 99999999999⟩⟩, ⟨⟨(4730049977589 : Int), 499999999999⟩, ⟨(2405597448143 : Int), 199999999999⟩⟩),
    (⟨⟨(1180901913793 : Int), 499999999999⟩, ⟨(2361803827587 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(1804852793609 : Int), 199999999999⟩, ⟨(4512131984023 : Int), 499999999999⟩⟩, ⟨⟨(6924609894593 : Int), 999999999999⟩, ⟨(5360141279333 : Int), 499999999999⟩⟩),
    (⟨⟨(1180901913793 : Int), 499999999999⟩, ⟨(2361803827587 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(9894707680269 : Int), 999999999999⟩, ⟨(989470768027 : Int), 99999999999⟩⟩, ⟨⟨(8100010325901 : Int), 999999999999⟩, ⟨(11410535170459 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨103, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1845
namespace L1846
def p : Pmain where
  lo := CT755Cell10.leafLo ⟨104, by decide⟩
  hi := CT755Cell10.leafHi ⟨104, by decide⟩
  cq := ![⟨(139452933 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(152418879 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(12882461600581 : Int), 124999999999⟩, ⟨(103059692804649 : Int), 999999999999⟩⟩, ⟨⟨(81810537105117 : Int), 999999999999⟩, ⟨(30155468596663 : Int), 249999999999⟩⟩), (⟨⟨(90420296610357 : Int), 999999999999⟩, ⟨(45210148305179 : Int), 499999999999⟩⟩, ⟨⟨(14030231270021 : Int), 199999999999⟩, ⟨(2672835028223 : Int), 24999999999⟩⟩), (⟨⟨(20409340854859 : Int), 199999999999⟩, ⟨(12755838034287 : Int), 124999999999⟩⟩, ⟨⟨(20095799112629 : Int), 249999999999⟩, ⟨(7491036684267 : Int), 62499999999⟩⟩),
    (⟨⟨(1180901913793 : Int), 499999999999⟩, ⟨(2361803827587 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(10195578950633 : Int), 999999999999⟩, ⟨(5097789475317 : Int), 499999999999⟩⟩, ⟨⟨(4329984073181 : Int), 499999999999⟩, ⟨(5764213128893 : Int), 499999999999⟩⟩),
    (⟨⟨(1180901913793 : Int), 499999999999⟩, ⟨(2361803827587 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(1804852793609 : Int), 199999999999⟩, ⟨(4512131984023 : Int), 499999999999⟩⟩, ⟨⟨(6924609894593 : Int), 999999999999⟩, ⟨(5360141279333 : Int), 499999999999⟩⟩),
    (⟨⟨(1180901913793 : Int), 499999999999⟩, ⟨(2361803827587 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(9894707680269 : Int), 999999999999⟩, ⟨(989470768027 : Int), 99999999999⟩⟩, ⟨⟨(8100010325901 : Int), 999999999999⟩, ⟨(11410535170459 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨104, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1846
namespace L1847
def p : Pmain where
  lo := CT755Cell10.leafLo ⟨105, by decide⟩
  hi := CT755Cell10.leafHi ⟨105, by decide⟩
  cq := ![⟨(152324311 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(152418879 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(115185951796279 : Int), 999999999999⟩, ⟨(2879648794907 : Int), 24999999999⟩⟩, ⟨⟨(47249619517563 : Int), 499999999999⟩, ⟨(132685721930477 : Int), 999999999999⟩⟩), (⟨⟨(96695399995061 : Int), 999999999999⟩, ⟨(48347699997531 : Int), 499999999999⟩⟩, ⟨⟨(9679816666409 : Int), 124999999999⟩, ⟨(11270880318729 : Int), 99999999999⟩⟩), (⟨⟨(109128671967333 : Int), 999999999999⟩, ⟨(54564335983667 : Int), 499999999999⟩⟩, ⟨⟨(88621399922177 : Int), 999999999999⟩, ⟨(63175116870769 : Int), 499999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2103994604017 : Int), 199999999999⟩, ⟨(5259986510043 : Int), 499999999999⟩⟩, ⟨⟨(2164503952521 : Int), 249999999999⟩, ⟨(6049347628443 : Int), 499999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(9889840014079 : Int), 999999999999⟩, ⟨(7726437511 : Int), 781249999⟩⟩, ⟨⟨(8158559077049 : Int), 999999999999⟩, ⟨(2272054442961 : Int), 199999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2653975275993 : Int), 249999999999⟩, ⟨(10615901103973 : Int), 999999999999⟩⟩, ⟨⟨(9088728044993 : Int), 999999999999⟩, ⟨(11949465888599 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨105, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1847
namespace L1848
def p : Pmain where
  lo := CT755Cell10.leafLo ⟨106, by decide⟩
  hi := CT755Cell10.leafHi ⟨106, by decide⟩
  cq := ![⟨(72944311 : Int), 12499999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(145098877 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(58849304782807 : Int), 499999999999⟩, ⟨(23539721913123 : Int), 199999999999⟩⟩, ⟨⟨(90405630139643 : Int), 999999999999⟩, ⟨(27951921169331 : Int), 199999999999⟩⟩), (⟨⟨(25240127249163 : Int), 249999999999⟩, ⟨(100960508996653 : Int), 999999999999⟩⟩, ⟨⟨(7890516614729 : Int), 99999999999⟩, ⟨(29748974256471 : Int), 249999999999⟩⟩), (⟨⟨(119907147535951 : Int), 999999999999⟩, ⟨(7494196720997 : Int), 62499999999⟩⟩, ⟨⟨(95685065812979 : Int), 999999999999⟩, ⟨(17499917964443 : Int), 124999999999⟩⟩),
    (⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2825776517349 : Int), 249999999999⟩, ⟨(11303106069397 : Int), 999999999999⟩⟩, ⟨⟨(4870176218133 : Int), 499999999999⟩, ⟨(25349236521 : Int), 1999999999⟩⟩),
    (⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(10537809193997 : Int), 999999999999⟩, ⟨(5268904596999 : Int), 499999999999⟩⟩, ⟨⟨(1696039389367 : Int), 199999999999⟩, ⟨(12254676860737 : Int), 999999999999⟩⟩),
    (⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2759291897013 : Int), 249999999999⟩, ⟨(11037167588053 : Int), 999999999999⟩⟩, ⟨⟨(4611362838751 : Int), 499999999999⟩, ⟨(157410424831 : Int), 12499999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨106, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1848
namespace L1849
def p : Pmain where
  lo := CT755Cell10.leafLo ⟨107, by decide⟩
  hi := CT755Cell10.leafHi ⟨107, by decide⟩
  cq := ![⟨(139452933 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(152418879 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(27648778863107 : Int), 249999999999⟩, ⟨(110595115452429 : Int), 999999999999⟩⟩, ⟨⟨(90787365817923 : Int), 999999999999⟩, ⟨(127358601325999 : Int), 999999999999⟩⟩), (⟨⟨(24257890914299 : Int), 249999999999⟩, ⟨(97031563657197 : Int), 999999999999⟩⟩, ⟨⟨(78003775580333 : Int), 999999999999⟩, ⟨(112896677040267 : Int), 999999999999⟩⟩), (⟨⟨(115240881159517 : Int), 999999999999⟩, ⟨(57620440579759 : Int), 499999999999⟩⟩, ⟨⟨(47187672258789 : Int), 499999999999⟩, ⟨(132869167710317 : Int), 999999999999⟩⟩),
    (⟨⟨(1180901913793 : Int), 499999999999⟩, ⟨(2361803827587 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2825776517349 : Int), 249999999999⟩, ⟨(11303106069397 : Int), 999999999999⟩⟩, ⟨⟨(4870176218133 : Int), 499999999999⟩, ⟨(25349236521 : Int), 1999999999⟩⟩),
    (⟨⟨(1180901913793 : Int), 499999999999⟩, ⟨(2361803827587 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(1804852793609 : Int), 199999999999⟩, ⟨(4512131984023 : Int), 499999999999⟩⟩, ⟨⟨(6924609894593 : Int), 999999999999⟩, ⟨(5360141279333 : Int), 499999999999⟩⟩),
    (⟨⟨(1180901913793 : Int), 499999999999⟩, ⟨(2361803827587 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(10716349577843 : Int), 999999999999⟩, ⟨(2679087394461 : Int), 249999999999⟩⟩, ⟨⟨(4612660043971 : Int), 499999999999⟩, ⟨(3005970785621 : Int), 249999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨107, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1849
end

end P2LmainB26
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
