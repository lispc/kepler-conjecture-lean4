/-
P2LmainB170 — lane `t11-222-srccompact-w1` (2026-12-07).

Branch `main` leaf batch 170: 25 leaves (global indices 7765–7829), cells [45].
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Templates
import Kepler.Text.TaylorCert.PackedToNLI6LeafKitK
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT45

namespace Kepler.Text.TaylorSecond.NLI6.T11Pilot755
namespace P2LmainB170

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

namespace L7765
def p : Pmain where
  lo := CT755Cell45.leafLo ⟨43, by decide⟩
  hi := CT755Cell45.leafHi ⟨43, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(2745385308207 : Int), 31249999999⟩, ⟨(702818638901 : Int), 7999999999⟩⟩, ⟨⟨(69496142548509 : Int), 999999999999⟩, ⟨(12873391826421 : Int), 124999999999⟩⟩), (⟨⟨(2745385308207 : Int), 31249999999⟩, ⟨(702818638901 : Int), 7999999999⟩⟩, ⟨⟨(8679772362933 : Int), 124999999999⟩, ⟨(51513112493697 : Int), 499999999999⟩⟩), (⟨⟨(82395214938309 : Int), 999999999999⟩, ⟨(8239521493831 : Int), 99999999999⟩⟩, ⟨⟨(32279728065377 : Int), 499999999999⟩, ⟨(24251313770549 : Int), 249999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2875011300471 : Int), 249999999999⟩, ⟨(2300009040377 : Int), 199999999999⟩⟩, ⟨⟨(10326255568153 : Int), 999999999999⟩, ⟨(12564653804701 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(265035124021 : Int), 24999999999⟩, ⟨(10601404960841 : Int), 999999999999⟩⟩, ⟨⟨(8749054260591 : Int), 999999999999⟩, ⟨(487004926189 : Int), 39999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(10785861646827 : Int), 999999999999⟩, ⟨(2696465411707 : Int), 249999999999⟩⟩, ⟨⟨(9049673208847 : Int), 999999999999⟩, ⟨(1534870911419 : Int), 124999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨43, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L7765
namespace L7766
def p : Pmain where
  lo := CT755Cell45.leafLo ⟨44, by decide⟩
  hi := CT755Cell45.leafHi ⟨44, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(94378160330427 : Int), 999999999999⟩, ⟨(23594540082607 : Int), 249999999999⟩⟩, ⟨⟨(3857637051519 : Int), 49999999999⟩, ⟨(54456241254357 : Int), 499999999999⟩⟩), (⟨⟨(94378160330427 : Int), 999999999999⟩, ⟨(23594540082607 : Int), 249999999999⟩⟩, ⟨⟨(38572334227517 : Int), 499999999999⟩, ⟨(21783640121591 : Int), 199999999999⟩⟩), (⟨⟨(94378160330427 : Int), 999999999999⟩, ⟨(23594540082607 : Int), 249999999999⟩⟩, ⟨⟨(9639336005639 : Int), 124999999999⟩, ⟨(3404357155041 : Int), 31249999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(3118935691373 : Int), 249999999999⟩, ⟨(12475742765493 : Int), 999999999999⟩⟩, ⟨⟨(11301162768311 : Int), 999999999999⟩, ⟨(1693609473809 : Int), 124999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(265035124021 : Int), 24999999999⟩, ⟨(10601404960841 : Int), 999999999999⟩⟩, ⟨⟨(8749054260591 : Int), 999999999999⟩, ⟨(487004926189 : Int), 39999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2920528375061 : Int), 249999999999⟩, ⟨(2336422700049 : Int), 199999999999⟩⟩, ⟨⟨(3994814729 : Int), 390624999⟩, ⟨(6487635027391 : Int), 499999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨44, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L7766
namespace L7772
def p : Pmain where
  lo := CT755Cell45.leafLo ⟨50, by decide⟩
  hi := CT755Cell45.leafHi ⟨50, by decide⟩
  cq := ![⟨(44407 : Int), 9999⟩, ⟨(44407 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(72739282649961 : Int), 999999999999⟩, ⟨(36369641324981 : Int), 499999999999⟩⟩, ⟨⟨(12097830492089 : Int), 199999999999⟩, ⟨(83204981314097 : Int), 999999999999⟩⟩), (⟨⟨(72739282649961 : Int), 999999999999⟩, ⟨(36369641324981 : Int), 499999999999⟩⟩, ⟨⟨(30238743941059 : Int), 499999999999⟩, ⟨(20803365022771 : Int), 249999999999⟩⟩), (⟨⟨(7152604346981 : Int), 99999999999⟩, ⟨(71526043469811 : Int), 999999999999⟩⟩, ⟨⟨(11543790560059 : Int), 199999999999⟩, ⟨(83069081351173 : Int), 999999999999⟩⟩),
    (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩),
    (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(1033655515151 : Int), 99999999999⟩, ⟨(10336555151511 : Int), 999999999999⟩⟩, ⟨⟨(1145091506911 : Int), 124999999999⟩, ⟨(11391651900039 : Int), 999999999999⟩⟩),
    (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(9328440609167 : Int), 999999999999⟩, ⟨(583027538073 : Int), 62499999999⟩⟩, ⟨⟨(8257969515917 : Int), 999999999999⟩, ⟨(10288126548197 : Int), 999999999999⟩⟩),
    (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(1216252168559 : Int), 124999999999⟩, ⟨(9730017348473 : Int), 999999999999⟩⟩, ⟨⟨(167921900197 : Int), 19999999999⟩, ⟨(10901929360839 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨50, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L7772
namespace L7777
def p : Pmain where
  lo := CT755Cell45.leafLo ⟨55, by decide⟩
  hi := CT755Cell45.leafHi ⟨55, by decide⟩
  cq := ![⟨(44407 : Int), 9999⟩, ⟨(44407 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(71939946187973 : Int), 999999999999⟩, ⟨(35969973093987 : Int), 499999999999⟩⟩, ⟨⟨(7389137850139 : Int), 124999999999⟩, ⟨(82803096513851 : Int), 999999999999⟩⟩), (⟨⟨(71939946187973 : Int), 999999999999⟩, ⟨(35969973093987 : Int), 499999999999⟩⟩, ⟨⟨(7389137850139 : Int), 124999999999⟩, ⟨(82803096513851 : Int), 999999999999⟩⟩), (⟨⟨(35370019683989 : Int), 499999999999⟩, ⟨(70740039367979 : Int), 999999999999⟩⟩, ⟨⟨(56362098580197 : Int), 999999999999⟩, ⟨(5165850979329 : Int), 62499999999⟩⟩),
    (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩),
    (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(1216252168559 : Int), 124999999999⟩, ⟨(9730017348473 : Int), 999999999999⟩⟩, ⟨⟨(167921900197 : Int), 19999999999⟩, ⟨(10901929360839 : Int), 999999999999⟩⟩),
    (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(9328440609167 : Int), 999999999999⟩, ⟨(583027538073 : Int), 62499999999⟩⟩, ⟨⟨(8257969515917 : Int), 999999999999⟩, ⟨(10288126548197 : Int), 999999999999⟩⟩),
    (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(1216252168559 : Int), 124999999999⟩, ⟨(9730017348473 : Int), 999999999999⟩⟩, ⟨⟨(167921900197 : Int), 19999999999⟩, ⟨(10901929360839 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨55, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L7777
namespace L7781
def p : Pmain where
  lo := CT755Cell45.leafLo ⟨59, by decide⟩
  hi := CT755Cell45.leafHi ⟨59, by decide⟩
  cq := ![⟨(44407 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(38880641802987 : Int), 499999999999⟩, ⟨(3110451344239 : Int), 39999999999⟩⟩, ⟨⟨(16007674022749 : Int), 249999999999⟩, ⟨(11175939847363 : Int), 124999999999⟩⟩), (⟨⟨(76464281043773 : Int), 999999999999⟩, ⟨(38232140521887 : Int), 499999999999⟩⟩, ⟨⟨(60992283202427 : Int), 999999999999⟩, ⟨(89294534775861 : Int), 999999999999⟩⟩), (⟨⟨(40764292234661 : Int), 499999999999⟩, ⟨(81528584469323 : Int), 999999999999⟩⟩, ⟨⟨(32767964651289 : Int), 499999999999⟩, ⟨(94862332575109 : Int), 999999999999⟩⟩),
    (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(11042964787311 : Int), 999999999999⟩, ⟨(690185299207 : Int), 62499999999⟩⟩, ⟨⟨(1948277965367 : Int), 199999999999⟩, ⟨(12206533776189 : Int), 999999999999⟩⟩),
    (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(1803049650567 : Int), 199999999999⟩, ⟨(2253812063209 : Int), 249999999999⟩⟩, ⟨⟨(116762154431 : Int), 15624999999⟩, ⟨(10329907687057 : Int), 999999999999⟩⟩),
    (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(10760976712089 : Int), 999999999999⟩, ⟨(1076097671209 : Int), 99999999999⟩⟩, ⟨⟨(1935326757747 : Int), 199999999999⟩, ⟨(11745637407777 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨59, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L7781
namespace L7785
def p : Pmain where
  lo := CT755Cell45.leafLo ⟨63, by decide⟩
  hi := CT755Cell45.leafHi ⟨63, by decide⟩
  cq := ![⟨(44407 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(77234742479441 : Int), 999999999999⟩, ⟨(38617371239721 : Int), 499999999999⟩⟩, ⟨⟨(31455992950559 : Int), 499999999999⟩, ⟨(89288817450501 : Int), 999999999999⟩⟩), (⟨⟨(37973261123211 : Int), 499999999999⟩, ⟨(75946522246423 : Int), 999999999999⟩⟩, ⟨⟨(59885604068539 : Int), 999999999999⟩, ⟨(4457988029369 : Int), 49999999999⟩⟩), (⟨⟨(80976534005127 : Int), 999999999999⟩, ⟨(10122066750641 : Int), 124999999999⟩⟩, ⟨⟨(64355942820527 : Int), 999999999999⟩, ⟨(5920274599921 : Int), 62499999999⟩⟩),
    (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(42031550283 : Int), 3999999999⟩, ⟨(10507887570751 : Int), 999999999999⟩⟩, ⟨⟨(565721316783 : Int), 62499999999⟩, ⟨(11785627123061 : Int), 999999999999⟩⟩),
    (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(1803049650567 : Int), 199999999999⟩, ⟨(2253812063209 : Int), 249999999999⟩⟩, ⟨⟨(116762154431 : Int), 15624999999⟩, ⟨(10329907687057 : Int), 999999999999⟩⟩),
    (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(10760976712089 : Int), 999999999999⟩, ⟨(1076097671209 : Int), 99999999999⟩⟩, ⟨⟨(1935326757747 : Int), 199999999999⟩, ⟨(11745637407777 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨63, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L7785
namespace L7788
def p : Pmain where
  lo := CT755Cell45.leafLo ⟨66, by decide⟩
  hi := CT755Cell45.leafHi ⟨66, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(35757468972719 : Int), 499999999999⟩, ⟨(71514937945439 : Int), 999999999999⟩⟩, ⟨⟨(57386419357769 : Int), 999999999999⟩, ⟨(4164003954121 : Int), 49999999999⟩⟩), (⟨⟨(77590255713177 : Int), 999999999999⟩, ⟨(38795127856589 : Int), 499999999999⟩⟩, ⟨⟨(15206256791421 : Int), 249999999999⟩, ⟨(91328044069533 : Int), 999999999999⟩⟩), (⟨⟨(36385294542573 : Int), 499999999999⟩, ⟨(72770589085147 : Int), 999999999999⟩⟩, ⟨⟨(56561725389539 : Int), 999999999999⟩, ⟨(42988046281951 : Int), 499999999999⟩⟩),
    (⟨⟨(254549233941 : Int), 124999999999⟩, ⟨(2036393871529 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(11042964787311 : Int), 999999999999⟩, ⟨(690185299207 : Int), 62499999999⟩⟩, ⟨⟨(1948277965367 : Int), 199999999999⟩, ⟨(12206533776189 : Int), 999999999999⟩⟩),
    (⟨⟨(254549233941 : Int), 124999999999⟩, ⟨(2036393871529 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(1198449059663 : Int), 124999999999⟩, ⟨(1917518495461 : Int), 199999999999⟩⟩, ⟨⟨(2057845037801 : Int), 249999999999⟩, ⟨(10774425266719 : Int), 999999999999⟩⟩),
    (⟨⟨(254549233941 : Int), 124999999999⟩, ⟨(2036393871529 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(4563854661073 : Int), 499999999999⟩, ⟨(9127709322147 : Int), 999999999999⟩⟩, ⟨⟨(1909695236311 : Int), 249999999999⟩, ⟨(10405728259463 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨66, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L7788
namespace L7789
def p : Pmain where
  lo := CT755Cell45.leafLo ⟨67, by decide⟩
  hi := CT755Cell45.leafHi ⟨67, by decide⟩
  cq := ![⟨(44407 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(3122528763529 : Int), 39999999999⟩, ⟨(39031609544113 : Int), 499999999999⟩⟩, ⟨⟨(64393737014223 : Int), 999999999999⟩, ⟨(44836310570161 : Int), 499999999999⟩⟩), (⟨⟨(81845147819713 : Int), 999999999999⟩, ⟨(40922573909857 : Int), 499999999999⟩⟩, ⟨⟨(527346462121 : Int), 7999999999⟩, ⟨(47571086661553 : Int), 499999999999⟩⟩), (⟨⟨(15352236091651 : Int), 199999999999⟩, ⟨(4797573778641 : Int), 62499999999⟩⟩, ⟨⟨(1916694290007 : Int), 31249999999⟩, ⟨(89569366645701 : Int), 999999999999⟩⟩),
    (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(11042964787311 : Int), 999999999999⟩, ⟨(690185299207 : Int), 62499999999⟩⟩, ⟨⟨(1948277965367 : Int), 199999999999⟩, ⟨(12206533776189 : Int), 999999999999⟩⟩),
    (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(10159689578639 : Int), 999999999999⟩, ⟨(126996119733 : Int), 12499999999⟩⟩, ⟨⟨(8935225736941 : Int), 999999999999⟩, ⟨(2250336203313 : Int), 199999999999⟩⟩),
    (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(1216252168559 : Int), 124999999999⟩, ⟨(9730017348473 : Int), 999999999999⟩⟩, ⟨⟨(167921900197 : Int), 19999999999⟩, ⟨(10901929360839 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨67, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L7789
namespace L7792
def p : Pmain where
  lo := CT755Cell45.leafLo ⟨70, by decide⟩
  hi := CT755Cell45.leafHi ⟨70, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(9469 : Int), 1999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(69200472273137 : Int), 999999999999⟩, ⟨(34600236136569 : Int), 499999999999⟩⟩, ⟨⟨(884723652107 : Int), 15624999999⟩, ⟨(79820575749383 : Int), 999999999999⟩⟩), (⟨⟨(36970416376627 : Int), 499999999999⟩, ⟨(14788166550651 : Int), 199999999999⟩⟩, ⟨⟨(15182947888641 : Int), 249999999999⟩, ⟨(85124279680139 : Int), 999999999999⟩⟩), (⟨⟨(2200483946501 : Int), 31249999999⟩, ⟨(70415486288033 : Int), 999999999999⟩⟩, ⟨⟨(27984274085221 : Int), 499999999999⟩, ⟨(41183136822167 : Int), 499999999999⟩⟩),
    (⟨⟨(254549233941 : Int), 124999999999⟩, ⟨(2036393871529 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩), (⟨⟨(2175890622251 : Int), 999999999999⟩, ⟨(543972655563 : Int), 249999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩),
    (⟨⟨(2175890622251 : Int), 999999999999⟩, ⟨(543972655563 : Int), 249999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(513178453887 : Int), 49999999999⟩, ⟨(10263569077741 : Int), 999999999999⟩⟩, ⟨⟨(9052474853841 : Int), 999999999999⟩, ⟨(5673059127307 : Int), 499999999999⟩⟩),
    (⟨⟨(254549233941 : Int), 124999999999⟩, ⟨(2036393871529 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩), (⟨⟨(2175890622251 : Int), 999999999999⟩, ⟨(543972655563 : Int), 249999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩), (⟨⟨(9304456471739 : Int), 999999999999⟩, ⟨(465222823587 : Int), 49999999999⟩⟩, ⟨⟨(2057973393683 : Int), 249999999999⟩, ⟨(10265561292169 : Int), 999999999999⟩⟩),
    (⟨⟨(254549233941 : Int), 124999999999⟩, ⟨(2036393871529 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(4563854661073 : Int), 499999999999⟩, ⟨(9127709322147 : Int), 999999999999⟩⟩, ⟨⟨(1909695236311 : Int), 249999999999⟩, ⟨(10405728259463 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨70, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L7792
namespace L7793
def p : Pmain where
  lo := CT755Cell45.leafLo ⟨71, by decide⟩
  hi := CT755Cell45.leafHi ⟨71, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(50283 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(72608195799379 : Int), 999999999999⟩, ⟨(3630409789969 : Int), 49999999999⟩⟩, ⟨⟨(3793280177209 : Int), 62499999999⟩, ⟨(41413532576211 : Int), 499999999999⟩⟩), (⟨⟨(79952942998417 : Int), 999999999999⟩, ⟨(39976471499209 : Int), 499999999999⟩⟩, ⟨⟨(67173637583423 : Int), 999999999999⟩, ⟨(22738525405723 : Int), 249999999999⟩⟩), (⟨⟨(36941521118019 : Int), 499999999999⟩, ⟨(73883042236039 : Int), 999999999999⟩⟩, ⟨⟨(12016441959899 : Int), 199999999999⟩, ⟨(42742063373549 : Int), 499999999999⟩⟩),
    (⟨⟨(254549233941 : Int), 124999999999⟩, ⟨(2036393871529 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩), (⟨⟨(280298390113 : Int), 124999999999⟩, ⟨(448477424181 : Int), 199999999999⟩⟩, ⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩),
    (⟨⟨(280298390113 : Int), 124999999999⟩, ⟨(448477424181 : Int), 199999999999⟩⟩, ⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(10738617942059 : Int), 999999999999⟩, ⟨(536930897103 : Int), 49999999999⟩⟩, ⟨⟨(9628584684387 : Int), 999999999999⟩, ⟨(5872099019657 : Int), 499999999999⟩⟩),
    (⟨⟨(254549233941 : Int), 124999999999⟩, ⟨(2036393871529 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩), (⟨⟨(280298390113 : Int), 124999999999⟩, ⟨(448477424181 : Int), 199999999999⟩⟩, ⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(153966368261 : Int), 15624999999⟩, ⟨(1970769513741 : Int), 199999999999⟩⟩, ⟨⟨(8887448126541 : Int), 999999999999⟩, ⟨(2146717397447 : Int), 199999999999⟩⟩),
    (⟨⟨(254549233941 : Int), 124999999999⟩, ⟨(2036393871529 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(4563854661073 : Int), 499999999999⟩, ⟨(9127709322147 : Int), 999999999999⟩⟩, ⟨⟨(1909695236311 : Int), 249999999999⟩, ⟨(10405728259463 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨71, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L7793
namespace L7794
def p : Pmain where
  lo := CT755Cell45.leafLo ⟨72, by decide⟩
  hi := CT755Cell45.leafHi ⟨72, by decide⟩
  cq := ![⟨(44407 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(77528401431989 : Int), 999999999999⟩, ⟨(7752840143199 : Int), 99999999999⟩⟩, ⟨⟨(63276164921871 : Int), 999999999999⟩, ⟨(5596257472207 : Int), 62499999999⟩⟩), (⟨⟨(16256883970557 : Int), 199999999999⟩, ⟨(40642209926393 : Int), 499999999999⟩⟩, ⟨⟨(32369996705193 : Int), 499999999999⟩, ⟨(23747430222593 : Int), 249999999999⟩⟩), (⟨⟨(76235283177793 : Int), 999999999999⟩, ⟨(38117641588897 : Int), 499999999999⟩⟩, ⟨⟨(12044662391963 : Int), 199999999999⟩, ⟨(89424770052751 : Int), 999999999999⟩⟩),
    (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(42031550283 : Int), 3999999999⟩, ⟨(10507887570751 : Int), 999999999999⟩⟩, ⟨⟨(565721316783 : Int), 62499999999⟩, ⟨(11785627123061 : Int), 999999999999⟩⟩),
    (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(10159689578639 : Int), 999999999999⟩, ⟨(126996119733 : Int), 12499999999⟩⟩, ⟨⟨(8935225736941 : Int), 999999999999⟩, ⟨(2250336203313 : Int), 199999999999⟩⟩),
    (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(1216252168559 : Int), 124999999999⟩, ⟨(9730017348473 : Int), 999999999999⟩⟩, ⟨⟨(167921900197 : Int), 19999999999⟩, ⟨(10901929360839 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨72, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L7794
namespace L7797
def p : Pmain where
  lo := CT755Cell45.leafLo ⟨75, by decide⟩
  hi := CT755Cell45.leafHi ⟨75, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(81570351118091 : Int), 999999999999⟩, ⟨(20392587779523 : Int), 249999999999⟩⟩, ⟨⟨(32176976103923 : Int), 499999999999⟩, ⟨(95739298087503 : Int), 999999999999⟩⟩), (⟨⟨(86972834512319 : Int), 999999999999⟩, ⟨(271790107851 : Int), 3124999999⟩⟩, ⟨⟨(34588748402489 : Int), 499999999999⟩, ⟨(101700648090423 : Int), 999999999999⟩⟩), (⟨⟨(86972834512319 : Int), 999999999999⟩, ⟨(271790107851 : Int), 3124999999⟩⟩, ⟨⟨(69174677321183 : Int), 999999999999⟩, ⟨(198637823957 : Int), 1953124999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(59524185613 : Int), 4999999999⟩, ⟨(11904837122601 : Int), 999999999999⟩⟩, ⟨⟨(337729393531 : Int), 31249999999⟩, ⟨(6454682082379 : Int), 499999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(617634503831 : Int), 62499999999⟩, ⟨(9882152061297 : Int), 999999999999⟩⟩, ⟨⟨(4115176604031 : Int), 499999999999⟩, ⟨(5647458383993 : Int), 499999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(42031550283 : Int), 3999999999⟩, ⟨(10507887570751 : Int), 999999999999⟩⟩, ⟨⟨(565721316783 : Int), 62499999999⟩, ⟨(11785627123061 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨75, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L7797
namespace L7800
def p : Pmain where
  lo := CT755Cell45.leafLo ⟨78, by decide⟩
  hi := CT755Cell45.leafHi ⟨78, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(10164669187183 : Int), 124999999999⟩, ⟨(16263470699493 : Int), 199999999999⟩⟩, ⟨⟨(63580642165677 : Int), 999999999999⟩, ⟨(95825497136531 : Int), 999999999999⟩⟩), (⟨⟨(8670308061413 : Int), 99999999999⟩, ⟨(86703080614131 : Int), 999999999999⟩⟩, ⟨⟨(68349536293239 : Int), 999999999999⟩, ⟨(20359950161491 : Int), 199999999999⟩⟩), (⟨⟨(8670308061413 : Int), 99999999999⟩, ⟨(86703080614131 : Int), 999999999999⟩⟩, ⟨⟨(68347199317419 : Int), 999999999999⟩, ⟨(4072052793651 : Int), 39999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(5720829361069 : Int), 499999999999⟩, ⟨(11441658722139 : Int), 999999999999⟩⟩, ⟨⟨(127854732753 : Int), 12499999999⟩, ⟨(12538077182279 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(617634503831 : Int), 62499999999⟩, ⟨(9882152061297 : Int), 999999999999⟩⟩, ⟨⟨(4115176604031 : Int), 499999999999⟩, ⟨(5647458383993 : Int), 499999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(42031550283 : Int), 3999999999⟩, ⟨(10507887570751 : Int), 999999999999⟩⟩, ⟨⟨(565721316783 : Int), 62499999999⟩, ⟨(11785627123061 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨78, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L7800
namespace L7803
def p : Pmain where
  lo := CT755Cell45.leafLo ⟨81, by decide⟩
  hi := CT755Cell45.leafHi ⟨81, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(4813831865829 : Int), 62499999999⟩, ⟨(15404261970653 : Int), 199999999999⟩⟩, ⟨⟨(6192323353377 : Int), 99999999999⟩, ⟨(17922139929983 : Int), 199999999999⟩⟩), (⟨⟨(73349092590793 : Int), 999999999999⟩, ⟨(36674546295397 : Int), 499999999999⟩⟩, ⟨⟨(14220215216413 : Int), 249999999999⟩, ⟨(86745296327629 : Int), 999999999999⟩⟩), (⟨⟨(73349092590793 : Int), 999999999999⟩, ⟨(36674546295397 : Int), 499999999999⟩⟩, ⟨⟨(56871578570577 : Int), 999999999999⟩, ⟨(43375691114599 : Int), 499999999999⟩⟩),
    (⟨⟨(2175890622251 : Int), 999999999999⟩, ⟨(543972655563 : Int), 249999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(5036488500823 : Int), 499999999999⟩, ⟨(10072977001647 : Int), 999999999999⟩⟩, ⟨⟨(84981756731 : Int), 9999999999⟩, ⟨(5716439923163 : Int), 499999999999⟩⟩),
    (⟨⟨(2175890622251 : Int), 999999999999⟩, ⟨(543972655563 : Int), 249999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(480543503429 : Int), 49999999999⟩, ⟨(9610870068581 : Int), 999999999999⟩⟩, ⟨⟨(2057845037801 : Int), 249999999999⟩, ⟨(2703955756811 : Int), 249999999999⟩⟩),
    (⟨⟨(2175890622251 : Int), 999999999999⟩, ⟨(543972655563 : Int), 249999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(513178453887 : Int), 49999999999⟩, ⟨(10263569077741 : Int), 999999999999⟩⟩, ⟨⟨(9052474853841 : Int), 999999999999⟩, ⟨(5673059127307 : Int), 499999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨81, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L7803
namespace L7804
def p : Pmain where
  lo := CT755Cell45.leafLo ⟨82, by decide⟩
  hi := CT755Cell45.leafHi ⟨82, by decide⟩
  cq := ![⟨(50283 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(324383149481 : Int), 3906249999⟩, ⟨(83042086267137 : Int), 999999999999⟩⟩, ⟨⟨(17084877399677 : Int), 249999999999⟩, ⟨(47753763231303 : Int), 499999999999⟩⟩), (⟨⟨(1534753252839 : Int), 19999999999⟩, ⟨(76737662641951 : Int), 999999999999⟩⟩, ⟨⟨(60942653572967 : Int), 999999999999⟩, ⟨(89796050642469 : Int), 999999999999⟩⟩), (⟨⟨(1534753252839 : Int), 19999999999⟩, ⟨(76737662641951 : Int), 999999999999⟩⟩, ⟨⟨(60928898759843 : Int), 999999999999⟩, ⟨(22451346050143 : Int), 249999999999⟩⟩),
    (⟨⟨(280298390113 : Int), 124999999999⟩, ⟨(448477424181 : Int), 199999999999⟩⟩, ⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(5036488500823 : Int), 499999999999⟩, ⟨(10072977001647 : Int), 999999999999⟩⟩, ⟨⟨(84981756731 : Int), 9999999999⟩, ⟨(5716439923163 : Int), 499999999999⟩⟩),
    (⟨⟨(280298390113 : Int), 124999999999⟩, ⟨(448477424181 : Int), 199999999999⟩⟩, ⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(10137672236269 : Int), 999999999999⟩, ⟨(1013767223627 : Int), 99999999999⟩⟩, ⟨⟨(4443486288093 : Int), 499999999999⟩, ⟨(5625089225297 : Int), 499999999999⟩⟩),
    (⟨⟨(280298390113 : Int), 124999999999⟩, ⟨(448477424181 : Int), 199999999999⟩⟩, ⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(10738617942059 : Int), 999999999999⟩, ⟨(536930897103 : Int), 49999999999⟩⟩, ⟨⟨(9628584684387 : Int), 999999999999⟩, ⟨(5872099019657 : Int), 499999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨82, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L7804
namespace L7807
def p : Pmain where
  lo := CT755Cell45.leafLo ⟨85, by decide⟩
  hi := CT755Cell45.leafHi ⟨85, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(36970416376627 : Int), 499999999999⟩, ⟨(14788166550651 : Int), 199999999999⟩⟩, ⟨⟨(15182947888641 : Int), 249999999999⟩, ⟨(85124279680139 : Int), 999999999999⟩⟩), (⟨⟨(69200472273137 : Int), 999999999999⟩, ⟨(34600236136569 : Int), 499999999999⟩⟩, ⟨⟨(884723652107 : Int), 15624999999⟩, ⟨(79820575749383 : Int), 999999999999⟩⟩), (⟨⟨(2200483946501 : Int), 31249999999⟩, ⟨(70415486288033 : Int), 999999999999⟩⟩, ⟨⟨(27984274085221 : Int), 499999999999⟩, ⟨(41183136822167 : Int), 499999999999⟩⟩),
    (⟨⟨(2175890622251 : Int), 999999999999⟩, ⟨(543972655563 : Int), 249999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩), (⟨⟨(254549233941 : Int), 124999999999⟩, ⟨(2036393871529 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩),
    (⟨⟨(254549233941 : Int), 124999999999⟩, ⟨(2036393871529 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(4563854661073 : Int), 499999999999⟩, ⟨(9127709322147 : Int), 999999999999⟩⟩, ⟨⟨(1909695236311 : Int), 249999999999⟩, ⟨(10405728259463 : Int), 999999999999⟩⟩),
    (⟨⟨(2175890622251 : Int), 999999999999⟩, ⟨(543972655563 : Int), 249999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩), (⟨⟨(254549233941 : Int), 124999999999⟩, ⟨(2036393871529 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩), (⟨⟨(9304456471739 : Int), 999999999999⟩, ⟨(465222823587 : Int), 49999999999⟩⟩, ⟨⟨(2057973393683 : Int), 249999999999⟩, ⟨(10265561292169 : Int), 999999999999⟩⟩),
    (⟨⟨(2175890622251 : Int), 999999999999⟩, ⟨(543972655563 : Int), 249999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(513178453887 : Int), 49999999999⟩, ⟨(10263569077741 : Int), 999999999999⟩⟩, ⟨⟨(9052474853841 : Int), 999999999999⟩, ⟨(5673059127307 : Int), 499999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨85, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L7807
namespace L7808
def p : Pmain where
  lo := CT755Cell45.leafLo ⟨86, by decide⟩
  hi := CT755Cell45.leafHi ⟨86, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(44407 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(78230393058163 : Int), 999999999999⟩, ⟨(19557598264541 : Int), 249999999999⟩⟩, ⟨⟨(16462978723799 : Int), 249999999999⟩, ⟨(88901710336221 : Int), 999999999999⟩⟩), (⟨⟨(37882111104221 : Int), 499999999999⟩, ⟨(75764222208443 : Int), 999999999999⟩⟩, ⟨⟨(15917536332267 : Int), 249999999999⟩, ⟨(86177417735019 : Int), 999999999999⟩⟩), (⟨⟨(37250264600597 : Int), 499999999999⟩, ⟨(14900105840239 : Int), 199999999999⟩⟩, ⟨⟨(1900303425763 : Int), 31249999999⟩, ⟨(86039740340789 : Int), 999999999999⟩⟩),
    (⟨⟨(2175890622251 : Int), 999999999999⟩, ⟨(543972655563 : Int), 249999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩), (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩),
    (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(1216252168559 : Int), 124999999999⟩, ⟨(9730017348473 : Int), 999999999999⟩⟩, ⟨⟨(167921900197 : Int), 19999999999⟩, ⟨(10901929360839 : Int), 999999999999⟩⟩),
    (⟨⟨(2175890622251 : Int), 999999999999⟩, ⟨(543972655563 : Int), 249999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩), (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(494954795501 : Int), 49999999999⟩, ⟨(9899095910021 : Int), 999999999999⟩⟩, ⟨⟨(1116962339913 : Int), 124999999999⟩, ⟨(2694177611877 : Int), 249999999999⟩⟩),
    (⟨⟨(2175890622251 : Int), 999999999999⟩, ⟨(543972655563 : Int), 249999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(513178453887 : Int), 49999999999⟩, ⟨(10263569077741 : Int), 999999999999⟩⟩, ⟨⟨(9052474853841 : Int), 999999999999⟩, ⟨(5673059127307 : Int), 499999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨86, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L7808
namespace L7809
def p : Pmain where
  lo := CT755Cell45.leafLo ⟨87, by decide⟩
  hi := CT755Cell45.leafHi ⟨87, by decide⟩
  cq := ![⟨(50283 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(16434527520619 : Int), 199999999999⟩, ⟨(10271579700387 : Int), 124999999999⟩⟩, ⟨⟨(33378459938219 : Int), 499999999999⟩, ⟨(23780504607123 : Int), 249999999999⟩⟩), (⟨⟨(2372944410719 : Int), 31249999999⟩, ⟨(75934221143009 : Int), 999999999999⟩⟩, ⟨⟨(7433104812127 : Int), 124999999999⟩, ⟨(89420047325611 : Int), 999999999999⟩⟩), (⟨⟨(2372944410719 : Int), 31249999999⟩, ⟨(75934221143009 : Int), 999999999999⟩⟩, ⟨⟨(59444378650367 : Int), 999999999999⟩, ⟨(89433649864369 : Int), 999999999999⟩⟩),
    (⟨⟨(280298390113 : Int), 124999999999⟩, ⟨(448477424181 : Int), 199999999999⟩⟩, ⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(9438245386489 : Int), 999999999999⟩, ⟨(943824538649 : Int), 99999999999⟩⟩, ⟨⟨(1909418580767 : Int), 249999999999⟩, ⟨(5473273309591 : Int), 499999999999⟩⟩),
    (⟨⟨(280298390113 : Int), 124999999999⟩, ⟨(448477424181 : Int), 199999999999⟩⟩, ⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(10137672236269 : Int), 999999999999⟩, ⟨(1013767223627 : Int), 99999999999⟩⟩, ⟨⟨(4443486288093 : Int), 499999999999⟩, ⟨(5625089225297 : Int), 499999999999⟩⟩),
    (⟨⟨(280298390113 : Int), 124999999999⟩, ⟨(448477424181 : Int), 199999999999⟩⟩, ⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(10738617942059 : Int), 999999999999⟩, ⟨(536930897103 : Int), 49999999999⟩⟩, ⟨⟨(9628584684387 : Int), 999999999999⟩, ⟨(5872099019657 : Int), 499999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨87, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L7809
namespace L7812
def p : Pmain where
  lo := CT755Cell45.leafLo ⟨90, by decide⟩
  hi := CT755Cell45.leafHi ⟨90, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(43603296650307 : Int), 499999999999⟩, ⟨(17441318660123 : Int), 199999999999⟩⟩, ⟨⟨(13896358912617 : Int), 199999999999⟩, ⟨(25473343977689 : Int), 249999999999⟩⟩), (⟨⟨(20447397383421 : Int), 249999999999⟩, ⟨(16357917906737 : Int), 199999999999⟩⟩, ⟨⟨(6463174615029 : Int), 99999999999⟩, ⟨(47963036032297 : Int), 499999999999⟩⟩), (⟨⟨(43603296650307 : Int), 499999999999⟩, ⟨(17441318660123 : Int), 199999999999⟩⟩, ⟨⟨(3473356202411 : Int), 49999999999⟩, ⟨(50951689144391 : Int), 499999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(11042964787311 : Int), 999999999999⟩, ⟨(690185299207 : Int), 62499999999⟩⟩, ⟨⟨(1948277965367 : Int), 199999999999⟩, ⟨(12206533776189 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(617634503831 : Int), 62499999999⟩, ⟨(9882152061297 : Int), 999999999999⟩⟩, ⟨⟨(4115176604031 : Int), 499999999999⟩, ⟨(5647458383993 : Int), 499999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(5720829361069 : Int), 499999999999⟩, ⟨(11441658722139 : Int), 999999999999⟩⟩, ⟨⟨(127854732753 : Int), 12499999999⟩, ⟨(12538077182279 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨90, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L7812
namespace L7815
def p : Pmain where
  lo := CT755Cell45.leafLo ⟨93, by decide⟩
  hi := CT755Cell45.leafHi ⟨93, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(8670308061413 : Int), 99999999999⟩, ⟨(86703080614131 : Int), 999999999999⟩⟩, ⟨⟨(68349536293239 : Int), 999999999999⟩, ⟨(20359950161491 : Int), 199999999999⟩⟩), (⟨⟨(10164669187183 : Int), 124999999999⟩, ⟨(16263470699493 : Int), 199999999999⟩⟩, ⟨⟨(63580642165677 : Int), 999999999999⟩, ⟨(95825497136531 : Int), 999999999999⟩⟩), (⟨⟨(8670308061413 : Int), 99999999999⟩, ⟨(86703080614131 : Int), 999999999999⟩⟩, ⟨⟨(68347199317419 : Int), 999999999999⟩, ⟨(4072052793651 : Int), 39999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(42031550283 : Int), 3999999999⟩, ⟨(10507887570751 : Int), 999999999999⟩⟩, ⟨⟨(565721316783 : Int), 62499999999⟩, ⟨(11785627123061 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(617634503831 : Int), 62499999999⟩, ⟨(9882152061297 : Int), 999999999999⟩⟩, ⟨⟨(4115176604031 : Int), 499999999999⟩, ⟨(5647458383993 : Int), 499999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(5720829361069 : Int), 499999999999⟩, ⟨(11441658722139 : Int), 999999999999⟩⟩, ⟨⟨(127854732753 : Int), 12499999999⟩, ⟨(12538077182279 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨93, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L7815
namespace L7818
def p : Pmain where
  lo := CT755Cell45.leafLo ⟨96, by decide⟩
  hi := CT755Cell45.leafHi ⟨96, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(87238603773813 : Int), 999999999999⟩, ⟨(43619301886907 : Int), 499999999999⟩⟩, ⟨⟨(34322727999537 : Int), 499999999999⟩, ⟨(51256583351527 : Int), 499999999999⟩⟩), (⟨⟨(87238603773813 : Int), 999999999999⟩, ⟨(43619301886907 : Int), 499999999999⟩⟩, ⟨⟨(68630306812629 : Int), 999999999999⟩, ⟨(25630827341813 : Int), 249999999999⟩⟩), (⟨⟨(40909805807663 : Int), 499999999999⟩, ⟨(81819611615327 : Int), 999999999999⟩⟩, ⟨⟨(12753640600247 : Int), 199999999999⟩, ⟨(48276583287757 : Int), 499999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(11042964787311 : Int), 999999999999⟩, ⟨(690185299207 : Int), 62499999999⟩⟩, ⟨⟨(1948277965367 : Int), 199999999999⟩, ⟨(12206533776189 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(265035124021 : Int), 24999999999⟩, ⟨(10601404960841 : Int), 999999999999⟩⟩, ⟨⟨(8749054260591 : Int), 999999999999⟩, ⟨(487004926189 : Int), 39999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(42031550283 : Int), 3999999999⟩, ⟨(10507887570751 : Int), 999999999999⟩⟩, ⟨⟨(565721316783 : Int), 62499999999⟩, ⟨(11785627123061 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨96, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L7818
namespace L7820
def p : Pmain where
  lo := CT755Cell45.leafLo ⟨98, by decide⟩
  hi := CT755Cell45.leafHi ⟨98, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(2717747842271 : Int), 31249999999⟩, ⟨(86967930952673 : Int), 999999999999⟩⟩, ⟨⟨(68692982963849 : Int), 999999999999⟩, ⟨(51010087531551 : Int), 499999999999⟩⟩), (⟨⟨(2717747842271 : Int), 31249999999⟩, ⟨(86967930952673 : Int), 999999999999⟩⟩, ⟨⟨(68692982963849 : Int), 999999999999⟩, ⟨(51010087531551 : Int), 499999999999⟩⟩), (⟨⟨(40782876076199 : Int), 499999999999⟩, ⟨(81565752152399 : Int), 999999999999⟩⟩, ⟨⟨(12776647563139 : Int), 199999999999⟩, ⟨(96046216867487 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(42031550283 : Int), 3999999999⟩, ⟨(10507887570751 : Int), 999999999999⟩⟩, ⟨⟨(565721316783 : Int), 62499999999⟩, ⟨(11785627123061 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(10902777626341 : Int), 999999999999⟩, ⟨(5451388813171 : Int), 499999999999⟩⟩, ⟨⟨(9550573069841 : Int), 999999999999⟩, ⟨(12104861584361 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(42031550283 : Int), 3999999999⟩, ⟨(10507887570751 : Int), 999999999999⟩⟩, ⟨⟨(565721316783 : Int), 62499999999⟩, ⟨(11785627123061 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨98, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L7820
namespace L7822
def p : Pmain where
  lo := CT755Cell45.leafLo ⟨100, by decide⟩
  hi := CT755Cell45.leafHi ⟨100, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(11783273020029 : Int), 124999999999⟩, ⟨(94266184160233 : Int), 999999999999⟩⟩, ⟨⟨(15224353591961 : Int), 199999999999⟩, ⟨(109442694570883 : Int), 999999999999⟩⟩), (⟨⟨(11783273020029 : Int), 124999999999⟩, ⟨(94266184160233 : Int), 999999999999⟩⟩, ⟨⟨(15224353591961 : Int), 199999999999⟩, ⟨(109442694570883 : Int), 999999999999⟩⟩), (⟨⟨(11783273020029 : Int), 124999999999⟩, ⟨(94266184160233 : Int), 999999999999⟩⟩, ⟨⟨(19017642027003 : Int), 249999999999⟩, ⟨(3421196510929 : Int), 31249999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2920528375061 : Int), 249999999999⟩, ⟨(2336422700049 : Int), 199999999999⟩⟩, ⟨⟨(3994814729 : Int), 390624999⟩, ⟨(6487635027391 : Int), 499999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(265035124021 : Int), 24999999999⟩, ⟨(10601404960841 : Int), 999999999999⟩⟩, ⟨⟨(8749054260591 : Int), 999999999999⟩, ⟨(487004926189 : Int), 39999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2920528375061 : Int), 249999999999⟩, ⟨(2336422700049 : Int), 199999999999⟩⟩, ⟨⟨(3994814729 : Int), 390624999⟩, ⟨(6487635027391 : Int), 499999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨100, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L7822
namespace L7826
def p : Pmain where
  lo := CT755Cell45.leafLo ⟨104, by decide⟩
  hi := CT755Cell45.leafHi ⟨104, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(40059314005083 : Int), 499999999999⟩, ⟨(80118628010167 : Int), 999999999999⟩⟩, ⟨⟨(12685903046739 : Int), 199999999999⟩, ⟨(1466977463141 : Int), 15624999999⟩⟩), (⟨⟨(40059314005083 : Int), 499999999999⟩, ⟨(80118628010167 : Int), 999999999999⟩⟩, ⟨⟨(63446788389683 : Int), 999999999999⟩, ⟨(46937442813541 : Int), 499999999999⟩⟩), (⟨⟨(90420428221413 : Int), 999999999999⟩, ⟨(45210214110707 : Int), 499999999999⟩⟩, ⟨⟨(18161478761551 : Int), 249999999999⟩, ⟨(52617199437511 : Int), 499999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(12543587309089 : Int), 999999999999⟩, ⟨(1254358730909 : Int), 99999999999⟩⟩, ⟨⟨(465124921197 : Int), 39999999999⟩, ⟨(13396638382909 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(1085908926119 : Int), 124999999999⟩, ⟨(8687271408953 : Int), 999999999999⟩⟩, ⟨⟨(1643581200781 : Int), 249999999999⟩, ⟨(10378613705531 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(5678660412973 : Int), 499999999999⟩, ⟨(11357320825947 : Int), 999999999999⟩⟩, ⟨⟨(10137284265781 : Int), 999999999999⟩, ⟨(6229224277583 : Int), 499999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨104, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L7826
namespace L7829
def p : Pmain where
  lo := CT755Cell45.leafLo ⟨107, by decide⟩
  hi := CT755Cell45.leafHi ⟨107, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(3206721459309 : Int), 39999999999⟩, ⟨(40084018241363 : Int), 499999999999⟩⟩, ⟨⟨(3156753785619 : Int), 49999999999⟩, ⟨(47084472923097 : Int), 499999999999⟩⟩), (⟨⟨(3206721459309 : Int), 39999999999⟩, ⟨(40084018241363 : Int), 499999999999⟩⟩, ⟨⟨(15786648031769 : Int), 249999999999⟩, ⟨(94161223705557 : Int), 999999999999⟩⟩), (⟨⟨(90476189726041 : Int), 999999999999⟩, ⟨(45238094863021 : Int), 499999999999⟩⟩, ⟨⟨(72312885056413 : Int), 999999999999⟩, ⟨(105559123099347 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(6105694792111 : Int), 499999999999⟩, ⟨(12211389584223 : Int), 999999999999⟩⟩, ⟨⟨(11208229534757 : Int), 999999999999⟩, ⟨(3284543935727 : Int), 249999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(1085908926119 : Int), 124999999999⟩, ⟨(8687271408953 : Int), 999999999999⟩⟩, ⟨⟨(1643581200781 : Int), 249999999999⟩, ⟨(10378613705531 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(5678660412973 : Int), 499999999999⟩, ⟨(11357320825947 : Int), 999999999999⟩⟩, ⟨⟨(10137284265781 : Int), 999999999999⟩, ⟨(6229224277583 : Int), 499999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨107, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L7829
end

end P2LmainB170
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
