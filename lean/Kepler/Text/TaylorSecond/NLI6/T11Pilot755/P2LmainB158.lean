/-
P2LmainB158 — lane `t11-222-srccompact-w1` (2026-12-07).

Branch `main` leaf batch 158: 25 leaves (global indices 7287–7333), cells [42].
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Templates
import Kepler.Text.TaylorCert.PackedToNLI6LeafKitK
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT42

namespace Kepler.Text.TaylorSecond.NLI6.T11Pilot755
namespace P2LmainB158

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

namespace L7287
def p : Pmain where
  lo := CT755Cell42.leafLo ⟨3, by decide⟩
  hi := CT755Cell42.leafHi ⟨3, by decide⟩
  cq := ![⟨(44407 : Int), 9999⟩, ⟨(44407 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(12348983 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(73864600647453 : Int), 999999999999⟩, ⟨(36932300323727 : Int), 499999999999⟩⟩, ⟨⟨(31184980454597 : Int), 499999999999⟩, ⟨(41898527521267 : Int), 499999999999⟩⟩), (⟨⟨(73864600647453 : Int), 999999999999⟩, ⟨(36932300323727 : Int), 499999999999⟩⟩, ⟨⟨(15590243167523 : Int), 249999999999⟩, ⟨(83803744219789 : Int), 999999999999⟩⟩), (⟨⟨(2269768499013 : Int), 31249999999⟩, ⟨(72632591968417 : Int), 999999999999⟩⟩, ⟨⟨(3726492129269 : Int), 62499999999⟩, ⟨(41820988968423 : Int), 499999999999⟩⟩),
    (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩),
    (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(1033655515151 : Int), 99999999999⟩, ⟨(10336555151511 : Int), 999999999999⟩⟩, ⟨⟨(1145091506911 : Int), 124999999999⟩, ⟨(11391651900039 : Int), 999999999999⟩⟩),
    (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(11086875203887 : Int), 999999999999⟩, ⟨(692929700243 : Int), 62499999999⟩⟩, ⟨⟨(80884217289 : Int), 7812499999⟩, ⟨(2943735629827 : Int), 249999999999⟩⟩),
    (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(1803049650567 : Int), 199999999999⟩, ⟨(2253812063209 : Int), 249999999999⟩⟩, ⟨⟨(116762154431 : Int), 15624999999⟩, ⟨(10329907687057 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨3, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L7287
namespace L7291
def p : Pmain where
  lo := CT755Cell42.leafLo ⟨7, by decide⟩
  hi := CT755Cell42.leafHi ⟨7, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(12348983 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(73057134181801 : Int), 999999999999⟩, ⟨(36528567090901 : Int), 499999999999⟩⟩, ⟨⟨(12013806698021 : Int), 199999999999⟩, ⟨(42030943735777 : Int), 499999999999⟩⟩), (⟨⟨(37169931513737 : Int), 499999999999⟩, ⟨(2973594521099 : Int), 39999999999⟩⟩, ⟨⟨(29665536137589 : Int), 499999999999⟩, ⟨(21697716372589 : Int), 249999999999⟩⟩), (⟨⟨(15852692837859 : Int), 199999999999⟩, ⟨(4953966511831 : Int), 62499999999⟩⟩, ⟨⟨(31888016252163 : Int), 499999999999⟩, ⟨(92184658097661 : Int), 999999999999⟩⟩),
    (⟨⟨(254549233941 : Int), 124999999999⟩, ⟨(2036393871529 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(11042964787311 : Int), 999999999999⟩, ⟨(690185299207 : Int), 62499999999⟩⟩, ⟨⟨(1948277965367 : Int), 199999999999⟩, ⟨(12206533776189 : Int), 999999999999⟩⟩),
    (⟨⟨(254549233941 : Int), 124999999999⟩, ⟨(2036393871529 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2071549805629 : Int), 199999999999⟩, ⟨(5178874514073 : Int), 499999999999⟩⟩, ⟨⟨(9213762206503 : Int), 999999999999⟩, ⟨(2277476813161 : Int), 199999999999⟩⟩),
    (⟨⟨(254549233941 : Int), 124999999999⟩, ⟨(2036393871529 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(1198449059663 : Int), 124999999999⟩, ⟨(1917518495461 : Int), 199999999999⟩⟩, ⟨⟨(2057845037801 : Int), 249999999999⟩, ⟨(10774425266719 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨7, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L7291
namespace L7292
def p : Pmain where
  lo := CT755Cell42.leafLo ⟨8, by decide⟩
  hi := CT755Cell42.leafHi ⟨8, by decide⟩
  cq := ![⟨(44407 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(12348983 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(79304318119603 : Int), 999999999999⟩, ⟨(19826079529901 : Int), 249999999999⟩⟩, ⟨⟨(66639917611937 : Int), 999999999999⟩, ⟨(18041586543877 : Int), 199999999999⟩⟩), (⟨⟨(38990789422979 : Int), 499999999999⟩, ⟨(77981578845959 : Int), 999999999999⟩⟩, ⟨⟨(1589472804779 : Int), 24999999999⟩, ⟨(90110905018237 : Int), 999999999999⟩⟩), (⟨⟨(8314637437517 : Int), 99999999999⟩, ⟨(83146374375171 : Int), 999999999999⟩⟩, ⟨⟨(34158204906023 : Int), 499999999999⟩, ⟨(47852657433691 : Int), 499999999999⟩⟩),
    (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(11042964787311 : Int), 999999999999⟩, ⟨(690185299207 : Int), 62499999999⟩⟩, ⟨⟨(1948277965367 : Int), 199999999999⟩, ⟨(12206533776189 : Int), 999999999999⟩⟩),
    (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(10853022871817 : Int), 999999999999⟩, ⟨(5426511435909 : Int), 499999999999⟩⟩, ⟨⟨(9803887515699 : Int), 999999999999⟩, ⟨(2361863675083 : Int), 199999999999⟩⟩),
    (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(10159689578639 : Int), 999999999999⟩, ⟨(126996119733 : Int), 12499999999⟩⟩, ⟨⟨(8935225736941 : Int), 999999999999⟩, ⟨(2250336203313 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨8, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L7292
namespace L7294
def p : Pmain where
  lo := CT755Cell42.leafLo ⟨10, by decide⟩
  hi := CT755Cell42.leafHi ⟨10, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(12348983 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(7224623704643 : Int), 99999999999⟩, ⟨(72246237046431 : Int), 999999999999⟩⟩, ⟨⟨(58763213632613 : Int), 999999999999⟩, ⟨(20895457428449 : Int), 249999999999⟩⟩), (⟨⟨(18378682063127 : Int), 249999999999⟩, ⟨(73514728252509 : Int), 999999999999⟩⟩, ⟨⟨(7248002118817 : Int), 124999999999⟩, ⟨(21573543285643 : Int), 249999999999⟩⟩), (⟨⟨(39191839969323 : Int), 499999999999⟩, ⟨(78383679938647 : Int), 999999999999⟩⟩, ⟨⟨(1247077015627 : Int), 19999999999⟩, ⟨(45825756551817 : Int), 499999999999⟩⟩),
    (⟨⟨(254549233941 : Int), 124999999999⟩, ⟨(2036393871529 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(11042964787311 : Int), 999999999999⟩, ⟨(690185299207 : Int), 62499999999⟩⟩, ⟨⟨(1948277965367 : Int), 199999999999⟩, ⟨(12206533776189 : Int), 999999999999⟩⟩),
    (⟨⟨(254549233941 : Int), 124999999999⟩, ⟨(2036393871529 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2071549805629 : Int), 199999999999⟩, ⟨(5178874514073 : Int), 499999999999⟩⟩, ⟨⟨(9213762206503 : Int), 999999999999⟩, ⟨(2277476813161 : Int), 199999999999⟩⟩),
    (⟨⟨(254549233941 : Int), 124999999999⟩, ⟨(2036393871529 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(8817953932637 : Int), 999999999999⟩, ⟨(4408976966319 : Int), 499999999999⟩⟩, ⟨⟨(7234399468177 : Int), 999999999999⟩, ⟨(10157563066557 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨10, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L7294
namespace L7295
def p : Pmain where
  lo := CT755Cell42.leafLo ⟨11, by decide⟩
  hi := CT755Cell42.leafHi ⟨11, by decide⟩
  cq := ![⟨(44407 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(12348983 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(4914233849903 : Int), 62499999999⟩, ⟨(78627741598449 : Int), 999999999999⟩⟩, ⟨⟨(16381334212177 : Int), 249999999999⟩, ⟨(89839154763433 : Int), 999999999999⟩⟩), (⟨⟨(77316287136997 : Int), 999999999999⟩, ⟨(38658143568499 : Int), 499999999999⟩⟩, ⟨⟨(1561652185913 : Int), 24999999999⟩, ⟨(44870938350101 : Int), 499999999999⟩⟩), (⟨⟨(82437019751673 : Int), 999999999999⟩, ⟨(41218509875837 : Int), 499999999999⟩⟩, ⟨⟨(67142577210863 : Int), 999999999999⟩, ⟨(23826978900711 : Int), 249999999999⟩⟩),
    (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(11042964787311 : Int), 999999999999⟩, ⟨(690185299207 : Int), 62499999999⟩⟩, ⟨⟨(1948277965367 : Int), 199999999999⟩, ⟨(12206533776189 : Int), 999999999999⟩⟩),
    (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(10853022871817 : Int), 999999999999⟩, ⟨(5426511435909 : Int), 499999999999⟩⟩, ⟨⟨(9803887515699 : Int), 999999999999⟩, ⟨(2361863675083 : Int), 199999999999⟩⟩),
    (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(9455821652707 : Int), 999999999999⟩, ⟨(2363955413177 : Int), 249999999999⟩⟩, ⟨⟨(2012645564863 : Int), 249999999999⟩, ⟨(10677698794189 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨11, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L7295
namespace L7299
def p : Pmain where
  lo := CT755Cell42.leafLo ⟨15, by decide⟩
  hi := CT755Cell42.leafHi ⟨15, by decide⟩
  cq := ![⟨(44407 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(12348983 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(78470607332387 : Int), 999999999999⟩, ⟨(19617651833097 : Int), 249999999999⟩⟩, ⟨⟨(32830204236783 : Int), 499999999999⟩, ⟨(89464983034213 : Int), 999999999999⟩⟩), (⟨⟨(10284034100239 : Int), 124999999999⟩, ⟨(82272272801913 : Int), 999999999999⟩⟩, ⟨⟨(33638327579791 : Int), 499999999999⟩, ⟨(23731973967787 : Int), 249999999999⟩⟩), (⟨⟨(19290443439511 : Int), 249999999999⟩, ⟨(15432354751609 : Int), 199999999999⟩⟩, ⟨⟨(62641552171481 : Int), 999999999999⟩, ⟨(89352753737771 : Int), 999999999999⟩⟩),
    (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(11042964787311 : Int), 999999999999⟩, ⟨(690185299207 : Int), 62499999999⟩⟩, ⟨⟨(1948277965367 : Int), 199999999999⟩, ⟨(12206533776189 : Int), 999999999999⟩⟩),
    (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(1464555550637 : Int), 124999999999⟩, ⟨(11716444405097 : Int), 999999999999⟩⟩, ⟨⟨(2710546546313 : Int), 249999999999⟩, ⟨(6264924934103 : Int), 499999999999⟩⟩),
    (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(1803049650567 : Int), 199999999999⟩, ⟨(2253812063209 : Int), 249999999999⟩⟩, ⟨⟨(116762154431 : Int), 15624999999⟩, ⟨(10329907687057 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨15, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L7299
namespace L7302
def p : Pmain where
  lo := CT755Cell42.leafLo ⟨18, by decide⟩
  hi := CT755Cell42.leafHi ⟨18, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(20508562125727 : Int), 249999999999⟩, ⟨(82034248502909 : Int), 999999999999⟩⟩, ⟨⟨(8075535891389 : Int), 124999999999⟩, ⟨(24090353280871 : Int), 249999999999⟩⟩), (⟨⟨(43733728135219 : Int), 499999999999⟩, ⟨(87467456270439 : Int), 999999999999⟩⟩, ⟨⟨(69391943387917 : Int), 999999999999⟩, ⟨(409602148543 : Int), 3999999999⟩⟩), (⟨⟨(43733728135219 : Int), 499999999999⟩, ⟨(87467456270439 : Int), 999999999999⟩⟩, ⟨⟨(69473730175213 : Int), 999999999999⟩, ⟨(51172533229223 : Int), 499999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(59524185613 : Int), 4999999999⟩, ⟨(11904837122601 : Int), 999999999999⟩⟩, ⟨⟨(337729393531 : Int), 31249999999⟩, ⟨(6454682082379 : Int), 499999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(1462781747261 : Int), 124999999999⟩, ⟨(11702253978089 : Int), 999999999999⟩⟩, ⟨⟨(10324618323719 : Int), 999999999999⟩, ⟨(12933976681783 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(952980943097 : Int), 99999999999⟩, ⟨(9529809430971 : Int), 999999999999⟩⟩, ⟨⟨(72308934353 : Int), 9999999999⟩, ⟨(11373157684151 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨18, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L7302
namespace L7305
def p : Pmain where
  lo := CT755Cell42.leafLo ⟨21, by decide⟩
  hi := CT755Cell42.leafHi ⟨21, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(12348983 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(19525209442227 : Int), 249999999999⟩, ⟨(78100837768909 : Int), 999999999999⟩⟩, ⟨⟨(64087039067793 : Int), 999999999999⟩, ⟨(89957396271423 : Int), 999999999999⟩⟩), (⟨⟨(74377150841033 : Int), 999999999999⟩, ⟨(37188575420517 : Int), 499999999999⟩⟩, ⟨⟨(471797947427 : Int), 7999999999⟩, ⟨(87097076713383 : Int), 999999999999⟩⟩), (⟨⟨(74377150841033 : Int), 999999999999⟩, ⟨(37188575420517 : Int), 499999999999⟩⟩, ⟨⟨(59008842502789 : Int), 999999999999⟩, ⟨(43536988989079 : Int), 499999999999⟩⟩),
    (⟨⟨(2175890622251 : Int), 999999999999⟩, ⟨(543972655563 : Int), 249999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(5036488500823 : Int), 499999999999⟩, ⟨(10072977001647 : Int), 999999999999⟩⟩, ⟨⟨(84981756731 : Int), 9999999999⟩, ⟨(5716439923163 : Int), 499999999999⟩⟩),
    (⟨⟨(2175890622251 : Int), 999999999999⟩, ⟨(543972655563 : Int), 249999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(11296136439611 : Int), 999999999999⟩, ⟨(2824034109903 : Int), 249999999999⟩⟩, ⟨⟨(1290884261629 : Int), 124999999999⟩, ⟨(6094196780579 : Int), 499999999999⟩⟩),
    (⟨⟨(2175890622251 : Int), 999999999999⟩, ⟨(543972655563 : Int), 249999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(480543503429 : Int), 49999999999⟩, ⟨(9610870068581 : Int), 999999999999⟩⟩, ⟨⟨(2057845037801 : Int), 249999999999⟩, ⟨(2703955756811 : Int), 249999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨21, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L7305
namespace L7306
def p : Pmain where
  lo := CT755Cell42.leafLo ⟨22, by decide⟩
  hi := CT755Cell42.leafHi ⟨22, by decide⟩
  cq := ![⟨(50283 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(12348983 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(83829372949251 : Int), 999999999999⟩, ⟨(20957343237313 : Int), 249999999999⟩⟩, ⟨⟨(70100053816961 : Int), 999999999999⟩, ⟨(9560706037207 : Int), 99999999999⟩⟩), (⟨⟨(77465179766463 : Int), 999999999999⟩, ⟨(1210393433851 : Int), 15624999999⟩⟩, ⟨⟨(7824174364731 : Int), 124999999999⟩, ⟨(89909816289209 : Int), 999999999999⟩⟩), (⟨⟨(77465179766463 : Int), 999999999999⟩, ⟨(1210393433851 : Int), 15624999999⟩⟩, ⟨⟨(62614682599949 : Int), 999999999999⟩, ⟨(11236874061689 : Int), 124999999999⟩⟩),
    (⟨⟨(280298390113 : Int), 124999999999⟩, ⟨(448477424181 : Int), 199999999999⟩⟩, ⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(5036488500823 : Int), 499999999999⟩, ⟨(10072977001647 : Int), 999999999999⟩⟩, ⟨⟨(84981756731 : Int), 9999999999⟩, ⟨(5716439923163 : Int), 499999999999⟩⟩),
    (⟨⟨(280298390113 : Int), 124999999999⟩, ⟨(448477424181 : Int), 199999999999⟩⟩, ⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(11693021164287 : Int), 999999999999⟩, ⟨(45675863923 : Int), 3906249999⟩⟩, ⟨⟨(134913259579 : Int), 12499999999⟩, ⟨(12528500596299 : Int), 999999999999⟩⟩),
    (⟨⟨(280298390113 : Int), 124999999999⟩, ⟨(448477424181 : Int), 199999999999⟩⟩, ⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(10137672236269 : Int), 999999999999⟩, ⟨(1013767223627 : Int), 99999999999⟩⟩, ⟨⟨(4443486288093 : Int), 499999999999⟩, ⟨(5625089225297 : Int), 499999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨22, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L7306
namespace L7308
def p : Pmain where
  lo := CT755Cell42.leafLo ⟨24, by decide⟩
  hi := CT755Cell42.leafHi ⟨24, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(12348983 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(19310434792989 : Int), 249999999999⟩, ⟨(77241739171957 : Int), 999999999999⟩⟩, ⟨⟨(62699980725387 : Int), 999999999999⟩, ⟨(22362475485807 : Int), 249999999999⟩⟩), (⟨⟨(73559012294019 : Int), 999999999999⟩, ⟨(3677950614701 : Int), 49999999999⟩⟩, ⟨⟨(28818305448403 : Int), 499999999999⟩, ⟨(43300917033227 : Int), 499999999999⟩⟩), (⟨⟨(73559012294019 : Int), 999999999999⟩, ⟨(3677950614701 : Int), 49999999999⟩⟩, ⟨⟨(28837428073189 : Int), 499999999999⟩, ⟨(17315273659793 : Int), 199999999999⟩⟩),
    (⟨⟨(2175890622251 : Int), 999999999999⟩, ⟨(543972655563 : Int), 249999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(5036488500823 : Int), 499999999999⟩, ⟨(10072977001647 : Int), 999999999999⟩⟩, ⟨⟨(84981756731 : Int), 9999999999⟩, ⟨(5716439923163 : Int), 499999999999⟩⟩),
    (⟨⟨(2175890622251 : Int), 999999999999⟩, ⟨(543972655563 : Int), 249999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(11296136439611 : Int), 999999999999⟩, ⟨(2824034109903 : Int), 249999999999⟩⟩, ⟨⟨(1290884261629 : Int), 124999999999⟩, ⟨(6094196780579 : Int), 499999999999⟩⟩),
    (⟨⟨(2175890622251 : Int), 999999999999⟩, ⟨(543972655563 : Int), 249999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(8841345768267 : Int), 999999999999⟩, ⟨(2210336442067 : Int), 249999999999⟩⟩, ⟨⟨(7234399468177 : Int), 999999999999⟩, ⟨(1274768694233 : Int), 124999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨24, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L7308
namespace L7309
def p : Pmain where
  lo := CT755Cell42.leafLo ⟨25, by decide⟩
  hi := CT755Cell42.leafHi ⟨25, by decide⟩
  cq := ![⟨(50283 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(12348983 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(83119582399941 : Int), 999999999999⟩, ⟨(41559791199971 : Int), 499999999999⟩⟩, ⟨⟨(1378413148279 : Int), 19999999999⟩, ⟨(95224329550333 : Int), 999999999999⟩⟩), (⟨⟨(76809275391129 : Int), 999999999999⟩, ⟨(7680927539113 : Int), 99999999999⟩⟩, ⟨⟨(15371925500107 : Int), 249999999999⟩, ⟨(3581863665731 : Int), 39999999999⟩⟩), (⟨⟨(76809275391129 : Int), 999999999999⟩, ⟨(7680927539113 : Int), 99999999999⟩⟩, ⟨⟨(61512518008967 : Int), 999999999999⟩, ⟨(44764773260951 : Int), 499999999999⟩⟩),
    (⟨⟨(280298390113 : Int), 124999999999⟩, ⟨(448477424181 : Int), 199999999999⟩⟩, ⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(5036488500823 : Int), 499999999999⟩, ⟨(10072977001647 : Int), 999999999999⟩⟩, ⟨⟨(84981756731 : Int), 9999999999⟩, ⟨(5716439923163 : Int), 499999999999⟩⟩),
    (⟨⟨(280298390113 : Int), 124999999999⟩, ⟨(448477424181 : Int), 199999999999⟩⟩, ⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(11693021164287 : Int), 999999999999⟩, ⟨(45675863923 : Int), 3906249999⟩⟩, ⟨⟨(134913259579 : Int), 12499999999⟩, ⟨(12528500596299 : Int), 999999999999⟩⟩),
    (⟨⟨(280298390113 : Int), 124999999999⟩, ⟨(448477424181 : Int), 199999999999⟩⟩, ⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(9433953555741 : Int), 999999999999⟩, ⟨(4716976777871 : Int), 499999999999⟩⟩, ⟨⟨(500076237831 : Int), 62499999999⟩, ⟨(2135223089151 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨25, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L7309
namespace L7311
def p : Pmain where
  lo := CT755Cell42.leafLo ⟨27, by decide⟩
  hi := CT755Cell42.leafHi ⟨27, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(88172271126683 : Int), 999999999999⟩, ⟨(22043067781671 : Int), 249999999999⟩⟩, ⟨⟨(70537423066767 : Int), 999999999999⟩, ⟨(102825924446973 : Int), 999999999999⟩⟩), (⟨⟨(82695282440913 : Int), 999999999999⟩, ⟨(41347641220457 : Int), 499999999999⟩⟩, ⟨⟨(65562487519277 : Int), 999999999999⟩, ⟨(48421533707251 : Int), 499999999999⟩⟩), (⟨⟨(88172271126683 : Int), 999999999999⟩, ⟨(22043067781671 : Int), 249999999999⟩⟩, ⟨⟨(70552325360003 : Int), 999999999999⟩, ⟨(803247656671 : Int), 7812499999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(11042964787311 : Int), 999999999999⟩, ⟨(690185299207 : Int), 62499999999⟩⟩, ⟨⟨(1948277965367 : Int), 199999999999⟩, ⟨(12206533776189 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(1462781747261 : Int), 124999999999⟩, ⟨(11702253978089 : Int), 999999999999⟩⟩, ⟨⟨(10324618323719 : Int), 999999999999⟩, ⟨(12933976681783 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(265035124021 : Int), 24999999999⟩, ⟨(10601404960841 : Int), 999999999999⟩⟩, ⟨⟨(8749054260591 : Int), 999999999999⟩, ⟨(487004926189 : Int), 39999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨27, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L7311
namespace L7313
def p : Pmain where
  lo := CT755Cell42.leafLo ⟨29, by decide⟩
  hi := CT755Cell42.leafHi ⟨29, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(5447692756227 : Int), 62499999999⟩, ⟨(87163084099633 : Int), 999999999999⟩⟩, ⟨⟨(2763415346003 : Int), 39999999999⟩, ⟨(102088276630773 : Int), 999999999999⟩⟩), (⟨⟨(5447692756227 : Int), 62499999999⟩, ⟨(87163084099633 : Int), 999999999999⟩⟩, ⟨⟨(17254400652753 : Int), 249999999999⟩, ⟨(102134112760369 : Int), 999999999999⟩⟩), (⟨⟨(40874391494827 : Int), 499999999999⟩, ⟨(16349756597931 : Int), 199999999999⟩⟩, ⟨⟨(8029635141211 : Int), 124999999999⟩, ⟨(6007587796031 : Int), 62499999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(11042964787311 : Int), 999999999999⟩, ⟨(690185299207 : Int), 62499999999⟩⟩, ⟨⟨(1948277965367 : Int), 199999999999⟩, ⟨(12206533776189 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(3118935691373 : Int), 249999999999⟩, ⟨(12475742765493 : Int), 999999999999⟩⟩, ⟨⟨(11301162768311 : Int), 999999999999⟩, ⟨(1693609473809 : Int), 124999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(952980943097 : Int), 99999999999⟩, ⟨(9529809430971 : Int), 999999999999⟩⟩, ⟨⟨(72308934353 : Int), 9999999999⟩, ⟨(11373157684151 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨29, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L7313
namespace L7315
def p : Pmain where
  lo := CT755Cell42.leafLo ⟨31, by decide⟩
  hi := CT755Cell42.leafHi ⟨31, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(94378160330427 : Int), 999999999999⟩, ⟨(23594540082607 : Int), 249999999999⟩⟩, ⟨⟨(38572334227517 : Int), 499999999999⟩, ⟨(21783640121591 : Int), 199999999999⟩⟩), (⟨⟨(94378160330427 : Int), 999999999999⟩, ⟨(23594540082607 : Int), 249999999999⟩⟩, ⟨⟨(9639336005639 : Int), 124999999999⟩, ⟨(3404357155041 : Int), 31249999999⟩⟩), (⟨⟨(94378160330427 : Int), 999999999999⟩, ⟨(23594540082607 : Int), 249999999999⟩⟩, ⟨⟨(3857637051519 : Int), 49999999999⟩, ⟨(54456241254357 : Int), 499999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2920528375061 : Int), 249999999999⟩, ⟨(2336422700049 : Int), 199999999999⟩⟩, ⟨⟨(3994814729 : Int), 390624999⟩, ⟨(6487635027391 : Int), 499999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(3118935691373 : Int), 249999999999⟩, ⟨(12475742765493 : Int), 999999999999⟩⟩, ⟨⟨(11301162768311 : Int), 999999999999⟩, ⟨(1693609473809 : Int), 124999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(265035124021 : Int), 24999999999⟩, ⟨(10601404960841 : Int), 999999999999⟩⟩, ⟨⟨(8749054260591 : Int), 999999999999⟩, ⟨(487004926189 : Int), 39999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨31, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L7315
namespace L7317
def p : Pmain where
  lo := CT755Cell42.leafLo ⟨33, by decide⟩
  hi := CT755Cell42.leafHi ⟨33, by decide⟩
  cq := ![⟨(44407 : Int), 9999⟩, ⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(870385845593 : Int), 12499999999⟩, ⟨(69630867647441 : Int), 999999999999⟩⟩, ⟨⟨(28499543557347 : Int), 499999999999⟩, ⟨(80299561186611 : Int), 999999999999⟩⟩), (⟨⟨(67288038878013 : Int), 999999999999⟩, ⟨(33644019439007 : Int), 499999999999⟩⟩, ⟨⟨(10990914878313 : Int), 199999999999⟩, ⟨(77687547943927 : Int), 999999999999⟩⟩), (⟨⟨(34234737302527 : Int), 499999999999⟩, ⟨(13693894921011 : Int), 199999999999⟩⟩, ⟨⟨(54343618819311 : Int), 999999999999⟩, ⟨(8014305334217 : Int), 99999999999⟩⟩),
    (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(254549233941 : Int), 124999999999⟩, ⟨(2036393871529 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩),
    (⟨⟨(254549233941 : Int), 124999999999⟩, ⟨(2036393871529 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(979350407521 : Int), 99999999999⟩, ⟨(9793504075211 : Int), 999999999999⟩⟩, ⟨⟨(26559907049 : Int), 3124999999⟩, ⟨(10935700668329 : Int), 999999999999⟩⟩),
    (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(254549233941 : Int), 124999999999⟩, ⟨(2036393871529 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩), (⟨⟨(10066590133727 : Int), 999999999999⟩, ⟨(314580941679 : Int), 31249999999⟩⟩, ⟨⟨(1832238679003 : Int), 199999999999⟩, ⟨(5448509186467 : Int), 499999999999⟩⟩),
    (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(1803049650567 : Int), 199999999999⟩, ⟨(2253812063209 : Int), 249999999999⟩⟩, ⟨⟨(116762154431 : Int), 15624999999⟩, ⟨(10329907687057 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨33, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L7317
namespace L7318
def p : Pmain where
  lo := CT755Cell42.leafLo ⟨34, by decide⟩
  hi := CT755Cell42.leafHi ⟨34, by decide⟩
  cq := ![⟨(44407 : Int), 9999⟩, ⟨(44407 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(36672663721079 : Int), 499999999999⟩, ⟨(73345327442159 : Int), 999999999999⟩⟩, ⟨⟨(30717545715027 : Int), 499999999999⟩, ⟨(83575137787357 : Int), 999999999999⟩⟩), (⟨⟨(36672663721079 : Int), 499999999999⟩, ⟨(73345327442159 : Int), 999999999999⟩⟩, ⟨⟨(12284634936339 : Int), 199999999999⟩, ⟨(10447987042381 : Int), 124999999999⟩⟩), (⟨⟨(2253811870893 : Int), 31249999999⟩, ⟨(72121979868577 : Int), 999999999999⟩⟩, ⟨⟨(58677721453143 : Int), 999999999999⟩, ⟨(41713561839629 : Int), 499999999999⟩⟩),
    (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩),
    (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(1033655515151 : Int), 99999999999⟩, ⟨(10336555151511 : Int), 999999999999⟩⟩, ⟨⟨(1145091506911 : Int), 124999999999⟩, ⟨(11391651900039 : Int), 999999999999⟩⟩),
    (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(10591499940989 : Int), 999999999999⟩, ⟨(1059149994099 : Int), 99999999999⟩⟩, ⟨⟨(9768195504359 : Int), 999999999999⟩, ⟨(11355267438003 : Int), 999999999999⟩⟩),
    (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(1803049650567 : Int), 199999999999⟩, ⟨(2253812063209 : Int), 249999999999⟩⟩, ⟨⟨(116762154431 : Int), 15624999999⟩, ⟨(10329907687057 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨34, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L7318
namespace L7320
def p : Pmain where
  lo := CT755Cell42.leafLo ⟨36, by decide⟩
  hi := CT755Cell42.leafHi ⟨36, by decide⟩
  cq := ![⟨(44407 : Int), 9999⟩, ⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(68751648459717 : Int), 999999999999⟩, ⟨(34375824229859 : Int), 499999999999⟩⟩, ⟨⟨(27798388167869 : Int), 499999999999⟩, ⟨(4985360127151 : Int), 62499999999⟩⟩), (⟨⟨(16609600565041 : Int), 249999999999⟩, ⟨(13287680452033 : Int), 199999999999⟩⟩, ⟨⟨(6699403593873 : Int), 124999999999⟩, ⟨(77173013708787 : Int), 999999999999⟩⟩), (⟨⟨(33802460082093 : Int), 499999999999⟩, ⟨(67604920164187 : Int), 999999999999⟩⟩, ⟨⟨(52935214493931 : Int), 999999999999⟩, ⟨(79616038128593 : Int), 999999999999⟩⟩),
    (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(254549233941 : Int), 124999999999⟩, ⟨(2036393871529 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩),
    (⟨⟨(254549233941 : Int), 124999999999⟩, ⟨(2036393871529 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(979350407521 : Int), 99999999999⟩, ⟨(9793504075211 : Int), 999999999999⟩⟩, ⟨⟨(26559907049 : Int), 3124999999⟩, ⟨(10935700668329 : Int), 999999999999⟩⟩),
    (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(254549233941 : Int), 124999999999⟩, ⟨(2036393871529 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩), (⟨⟨(9431876793747 : Int), 999999999999⟩, ⟨(2357969198437 : Int), 249999999999⟩⟩, ⟨⟨(8396598361629 : Int), 999999999999⟩, ⟨(10364252778583 : Int), 999999999999⟩⟩),
    (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(1803049650567 : Int), 199999999999⟩, ⟨(2253812063209 : Int), 249999999999⟩⟩, ⟨⟨(116762154431 : Int), 15624999999⟩, ⟨(10329907687057 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨36, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L7320
namespace L7321
def p : Pmain where
  lo := CT755Cell42.leafLo ⟨37, by decide⟩
  hi := CT755Cell42.leafHi ⟨37, by decide⟩
  cq := ![⟨(44407 : Int), 9999⟩, ⟨(44407 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(18165371299327 : Int), 249999999999⟩, ⟨(72661485197309 : Int), 999999999999⟩⟩, ⟨⟨(60312137843197 : Int), 999999999999⟩, ⟨(20799382338997 : Int), 249999999999⟩⟩), (⟨⟨(18165371299327 : Int), 249999999999⟩, ⟨(72661485197309 : Int), 999999999999⟩⟩, ⟨⟨(30148577663751 : Int), 499999999999⟩, ⟨(20802097132213 : Int), 249999999999⟩⟩), (⟨⟨(4465596476437 : Int), 62499999999⟩, ⟨(71449543622993 : Int), 999999999999⟩⟩, ⟨⟨(7193411285183 : Int), 124999999999⟩, ⟨(83056510576407 : Int), 999999999999⟩⟩),
    (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩),
    (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(1033655515151 : Int), 99999999999⟩, ⟨(10336555151511 : Int), 999999999999⟩⟩, ⟨⟨(1145091506911 : Int), 124999999999⟩, ⟨(11391651900039 : Int), 999999999999⟩⟩),
    (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(5005335614889 : Int), 499999999999⟩, ⟨(10010671229779 : Int), 999999999999⟩⟩, ⟨⟨(1815704302357 : Int), 199999999999⟩, ⟨(5431563405261 : Int), 499999999999⟩⟩),
    (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(1803049650567 : Int), 199999999999⟩, ⟨(2253812063209 : Int), 249999999999⟩⟩, ⟨⟨(116762154431 : Int), 15624999999⟩, ⟨(10329907687057 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨37, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L7321
namespace L7324
def p : Pmain where
  lo := CT755Cell42.leafLo ⟨40, by decide⟩
  hi := CT755Cell42.leafHi ⟨40, by decide⟩
  cq := ![⟨(44407 : Int), 9999⟩, ⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(68676620115997 : Int), 999999999999⟩, ⟨(34338310057999 : Int), 499999999999⟩⟩, ⟨⟨(55401837112037 : Int), 999999999999⟩, ⟨(79772130131553 : Int), 999999999999⟩⟩), (⟨⟨(66365898350911 : Int), 999999999999⟩, ⟨(1036967161733 : Int), 15624999999⟩⟩, ⟨⟨(26708015757909 : Int), 499999999999⟩, ⟨(9646560676729 : Int), 124999999999⟩⟩), (⟨⟨(67531143239547 : Int), 999999999999⟩, ⟨(16882785809887 : Int), 249999999999⟩⟩, ⟨⟨(6596377481849 : Int), 124999999999⟩, ⟨(79599812047301 : Int), 999999999999⟩⟩),
    (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(254549233941 : Int), 124999999999⟩, ⟨(2036393871529 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩),
    (⟨⟨(254549233941 : Int), 124999999999⟩, ⟨(2036393871529 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(4563854661073 : Int), 499999999999⟩, ⟨(9127709322147 : Int), 999999999999⟩⟩, ⟨⟨(1909695236311 : Int), 249999999999⟩, ⟨(10405728259463 : Int), 999999999999⟩⟩),
    (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(254549233941 : Int), 124999999999⟩, ⟨(2036393871529 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩), (⟨⟨(10066590133727 : Int), 999999999999⟩, ⟨(314580941679 : Int), 31249999999⟩⟩, ⟨⟨(1832238679003 : Int), 199999999999⟩, ⟨(5448509186467 : Int), 499999999999⟩⟩),
    (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(1803049650567 : Int), 199999999999⟩, ⟨(2253812063209 : Int), 249999999999⟩⟩, ⟨⟨(116762154431 : Int), 15624999999⟩, ⟨(10329907687057 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨40, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L7324
namespace L7325
def p : Pmain where
  lo := CT755Cell42.leafLo ⟨41, by decide⟩
  hi := CT755Cell42.leafHi ⟨41, by decide⟩
  cq := ![⟨(44407 : Int), 9999⟩, ⟨(44407 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(36297317343571 : Int), 499999999999⟩, ⟨(72594634687143 : Int), 999999999999⟩⟩, ⟨⟨(7517829841919 : Int), 124999999999⟩, ⟨(41601757705259 : Int), 499999999999⟩⟩), (⟨⟨(36297317343571 : Int), 499999999999⟩, ⟨(72594634687143 : Int), 999999999999⟩⟩, ⟨⟨(60139346423739 : Int), 999999999999⟩, ⟨(16641179023669 : Int), 199999999999⟩⟩), (⟨⟨(8922976016437 : Int), 124999999999⟩, ⟨(71383808131497 : Int), 999999999999⟩⟩, ⟨⟨(7176181935969 : Int), 124999999999⟩, ⟨(83038849626597 : Int), 999999999999⟩⟩),
    (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩),
    (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(1216252168559 : Int), 124999999999⟩, ⟨(9730017348473 : Int), 999999999999⟩⟩, ⟨⟨(167921900197 : Int), 19999999999⟩, ⟨(10901929360839 : Int), 999999999999⟩⟩),
    (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(10591499940989 : Int), 999999999999⟩, ⟨(1059149994099 : Int), 99999999999⟩⟩, ⟨⟨(9768195504359 : Int), 999999999999⟩, ⟨(11355267438003 : Int), 999999999999⟩⟩),
    (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(1803049650567 : Int), 199999999999⟩, ⟨(2253812063209 : Int), 249999999999⟩⟩, ⟨⟨(116762154431 : Int), 15624999999⟩, ⟨(10329907687057 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨41, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L7325
namespace L7328
def p : Pmain where
  lo := CT755Cell42.leafLo ⟨44, by decide⟩
  hi := CT755Cell42.leafHi ⟨44, by decide⟩
  cq := ![⟨(44407 : Int), 9999⟩, ⟨(41469 : Int), 9999⟩, ⟨(44407 : Int), 9999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(69852673236241 : Int), 999999999999⟩, ⟨(34926336618121 : Int), 499999999999⟩⟩, ⟨⟨(59475040797969 : Int), 999999999999⟩, ⟨(7887655823233 : Int), 99999999999⟩⟩), (⟨⟨(843779768811 : Int), 12499999999⟩, ⟨(67502381504881 : Int), 999999999999⟩⟩, ⟨⟨(57363785982253 : Int), 999999999999⟩, ⟨(190763909641 : Int), 2499999999⟩⟩), (⟨⟨(69852673236241 : Int), 999999999999⟩, ⟨(34926336618121 : Int), 499999999999⟩⟩, ⟨⟨(59475040797969 : Int), 999999999999⟩, ⟨(7887655823233 : Int), 99999999999⟩⟩),
    (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(254549233941 : Int), 124999999999⟩, ⟨(2036393871529 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩), (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩),
    (⟨⟨(254549233941 : Int), 124999999999⟩, ⟨(2036393871529 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩), (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(9431876793747 : Int), 999999999999⟩, ⟨(2357969198437 : Int), 249999999999⟩⟩, ⟨⟨(8396598361629 : Int), 999999999999⟩, ⟨(10364252778583 : Int), 999999999999⟩⟩),
    (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(254549233941 : Int), 124999999999⟩, ⟨(2036393871529 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩), (⟨⟨(9431876793747 : Int), 999999999999⟩, ⟨(2357969198437 : Int), 249999999999⟩⟩, ⟨⟨(8396598361629 : Int), 999999999999⟩, ⟨(10364252778583 : Int), 999999999999⟩⟩),
    (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(9328440609167 : Int), 999999999999⟩, ⟨(583027538073 : Int), 62499999999⟩⟩, ⟨⟨(8257969515917 : Int), 999999999999⟩, ⟨(10288126548197 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨44, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L7328
namespace L7329
def p : Pmain where
  lo := CT755Cell42.leafLo ⟨45, by decide⟩
  hi := CT755Cell42.leafHi ⟨45, by decide⟩
  cq := ![⟨(44407 : Int), 9999⟩, ⟨(44407 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(35932034415979 : Int), 499999999999⟩, ⟨(71864068831959 : Int), 999999999999⟩⟩, ⟨⟨(14733403579383 : Int), 249999999999⟩, ⟨(41399631283507 : Int), 499999999999⟩⟩), (⟨⟨(35932034415979 : Int), 499999999999⟩, ⟨(71864068831959 : Int), 999999999999⟩⟩, ⟨⟨(58928360981539 : Int), 999999999999⟩, ⟨(82803001456459 : Int), 999999999999⟩⟩), (⟨⟨(70665427591961 : Int), 999999999999⟩, ⟨(35332713795981 : Int), 499999999999⟩⟩, ⟨⟨(14048550786791 : Int), 249999999999⟩, ⟨(8264028585481 : Int), 99999999999⟩⟩),
    (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩),
    (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(1216252168559 : Int), 124999999999⟩, ⟨(9730017348473 : Int), 999999999999⟩⟩, ⟨⟨(167921900197 : Int), 19999999999⟩, ⟨(10901929360839 : Int), 999999999999⟩⟩),
    (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(5005335614889 : Int), 499999999999⟩, ⟨(10010671229779 : Int), 999999999999⟩⟩, ⟨⟨(1815704302357 : Int), 199999999999⟩, ⟨(5431563405261 : Int), 499999999999⟩⟩),
    (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(1803049650567 : Int), 199999999999⟩, ⟨(2253812063209 : Int), 249999999999⟩⟩, ⟨⟨(116762154431 : Int), 15624999999⟩, ⟨(10329907687057 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨45, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L7329
namespace L7331
def p : Pmain where
  lo := CT755Cell42.leafLo ⟨47, by decide⟩
  hi := CT755Cell42.leafHi ⟨47, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(3618801096709 : Int), 49999999999⟩, ⟨(72376021934181 : Int), 999999999999⟩⟩, ⟨⟨(14710155112133 : Int), 249999999999⟩, ⟨(83751767069511 : Int), 999999999999⟩⟩), (⟨⟨(73646791888543 : Int), 999999999999⟩, ⟨(2301462246517 : Int), 31249999999⟩⟩, ⟨⟨(58061601882609 : Int), 999999999999⟩, ⟨(43233523733829 : Int), 499999999999⟩⟩), (⟨⟨(39262245138631 : Int), 499999999999⟩, ⟨(78524490277263 : Int), 999999999999⟩⟩, ⟨⟨(6242096012927 : Int), 99999999999⟩, ⟨(4592334614101 : Int), 49999999999⟩⟩),
    (⟨⟨(254549233941 : Int), 124999999999⟩, ⟨(2036393871529 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(11042964787311 : Int), 999999999999⟩, ⟨(690185299207 : Int), 62499999999⟩⟩, ⟨⟨(1948277965367 : Int), 199999999999⟩, ⟨(12206533776189 : Int), 999999999999⟩⟩),
    (⟨⟨(254549233941 : Int), 124999999999⟩, ⟨(2036393871529 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(979350407521 : Int), 99999999999⟩, ⟨(9793504075211 : Int), 999999999999⟩⟩, ⟨⟨(26559907049 : Int), 3124999999⟩, ⟨(10935700668329 : Int), 999999999999⟩⟩),
    (⟨⟨(254549233941 : Int), 124999999999⟩, ⟨(2036393871529 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(1198449059663 : Int), 124999999999⟩, ⟨(1917518495461 : Int), 199999999999⟩⟩, ⟨⟨(2057845037801 : Int), 249999999999⟩, ⟨(10774425266719 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨47, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L7331
namespace L7332
def p : Pmain where
  lo := CT755Cell42.leafLo ⟨48, by decide⟩
  hi := CT755Cell42.leafHi ⟨48, by decide⟩
  cq := ![⟨(44407 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(78770702768881 : Int), 999999999999⟩, ⟨(39385351384441 : Int), 499999999999⟩⟩, ⟨⟨(65622837718089 : Int), 999999999999⟩, ⟨(45009139069839 : Int), 499999999999⟩⟩), (⟨⟨(38728431908707 : Int), 499999999999⟩, ⟨(15491372763483 : Int), 199999999999⟩⟩, ⟨⟨(6256100422691 : Int), 99999999999⟩, ⟨(44959015377841 : Int), 499999999999⟩⟩), (⟨⟨(1651738139237 : Int), 19999999999⟩, ⟨(82586906961851 : Int), 999999999999⟩⟩, ⟨⟨(67223957380207 : Int), 999999999999⟩, ⟨(23877465785227 : Int), 249999999999⟩⟩),
    (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(11042964787311 : Int), 999999999999⟩, ⟨(690185299207 : Int), 62499999999⟩⟩, ⟨⟨(1948277965367 : Int), 199999999999⟩, ⟨(12206533776189 : Int), 999999999999⟩⟩),
    (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(1033655515151 : Int), 99999999999⟩, ⟨(10336555151511 : Int), 999999999999⟩⟩, ⟨⟨(1145091506911 : Int), 124999999999⟩, ⟨(11391651900039 : Int), 999999999999⟩⟩),
    (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(10159689578639 : Int), 999999999999⟩, ⟨(126996119733 : Int), 12499999999⟩⟩, ⟨⟨(8935225736941 : Int), 999999999999⟩, ⟨(2250336203313 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨48, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L7332
namespace L7333
def p : Pmain where
  lo := CT755Cell42.leafLo ⟨49, by decide⟩
  hi := CT755Cell42.leafHi ⟨49, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(35757468972719 : Int), 499999999999⟩, ⟨(71514937945439 : Int), 999999999999⟩⟩, ⟨⟨(57386419357769 : Int), 999999999999⟩, ⟨(4164003954121 : Int), 49999999999⟩⟩), (⟨⟨(36385294542573 : Int), 499999999999⟩, ⟨(72770589085147 : Int), 999999999999⟩⟩, ⟨⟨(56561725389539 : Int), 999999999999⟩, ⟨(42988046281951 : Int), 499999999999⟩⟩), (⟨⟨(77590255713177 : Int), 999999999999⟩, ⟨(38795127856589 : Int), 499999999999⟩⟩, ⟨⟨(15206256791421 : Int), 249999999999⟩, ⟨(91328044069533 : Int), 999999999999⟩⟩),
    (⟨⟨(254549233941 : Int), 124999999999⟩, ⟨(2036393871529 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(11042964787311 : Int), 999999999999⟩, ⟨(690185299207 : Int), 62499999999⟩⟩, ⟨⟨(1948277965367 : Int), 199999999999⟩, ⟨(12206533776189 : Int), 999999999999⟩⟩),
    (⟨⟨(254549233941 : Int), 124999999999⟩, ⟨(2036393871529 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(4563854661073 : Int), 499999999999⟩, ⟨(9127709322147 : Int), 999999999999⟩⟩, ⟨⟨(1909695236311 : Int), 249999999999⟩, ⟨(10405728259463 : Int), 999999999999⟩⟩),
    (⟨⟨(254549233941 : Int), 124999999999⟩, ⟨(2036393871529 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(1198449059663 : Int), 124999999999⟩, ⟨(1917518495461 : Int), 199999999999⟩⟩, ⟨⟨(2057845037801 : Int), 249999999999⟩, ⟨(10774425266719 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨49, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L7333
end

end P2LmainB158
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
